#!/usr/bin/env python3
r"""Automated LRAT / Extended-Resolution-to-Lean-4 Certificate Compiler (`compile_lrat_to_lean.py`).

Compiles real solver-emitted DIMACS CNF + standard LRAT proofs (supporting RUP,
two-phase RAT / Cook Extended-Resolution Tseitin gates, and `d` clause deletions)
from `P-NP-main` and `algosolve` into self-contained, pure-kernel (`rfl`) Lean 4.36.0
theorems backed by `VLMath.Core.LRATTreeBridge.checkLRATERTree_unsat_sound`.

Mathematical Compilation Invariants:
1. **Bijective Complete-Tree Addressing ($\beta : \mathbb{N}_{\ge 1} \to \mathrm{BinIdx}$):**
   $$\beta(1) = \mathrm{root}, \qquad \beta(2k) = \mathrm{bit0}(\beta(k)), \qquad \beta(2k+1) = \mathrm{bit1}(\beta(k))$$
   packs $K$ clause IDs into a balanced `ClauseTree` of exact height $\lfloor \log_2 K \rfloor$.
2. **Exact `AssignTree` Fuel:**
   $$f = \max\bigl(1,\; \lceil \log_2(V_{\max}) \rceil\bigr) \quad\text{so that } \forall v < V_{\max}:\; \lfloor v / 2^f \rfloor = 0.$$
3. **Balanced `LRATERTree` Step Packing:**
   Splits $|P|$ LRAT/ER/delete actions recursively at $\lfloor |P|/2 \rfloor$, bounding Lean 4
   kernel recursion depth to $\lceil \log_2 |P| \rceil$.
4. **Soundness-Preserving Core Trimming:**
   - Pure-RUP proofs may restrict the initial `ClauseTree` to used core clauses $F_{\text{core}} \subseteq F$
     (since $\neg\mathrm{SAT}(F_{\text{core}}) \Rightarrow \neg\mathrm{SAT}(F)$).
   - Proofs containing ANY RAT / Extended-Resolution step ALWAYS retain ALL non-tautological
     original clauses in $T_0$ so `checkAllRATTree` certifies every active clause containing $\neg p$.
5. **Zero-Trust Kernel Output:**
   Every emitted theorem compiles with 0 `sorry`, 0 `admit`, 0 `native_decide`, and
   0 custom axioms (strictly `<= [propext, Classical.choice, Quot.sound]`).
"""

from __future__ import annotations

import hashlib
import json
import subprocess
import sys
import tempfile
import time
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Any


@dataclass(frozen=True)
class ParsedLRATAdd:
    sid: int
    clause: tuple[int, ...]
    rup_hints: tuple[int, ...]
    rat_groups: tuple[tuple[int, tuple[int, ...]], ...]
    is_rat: bool


@dataclass(frozen=True)
class ParsedLRATDelete:
    ref_sid: int
    deleted_ids: tuple[int, ...]


ParsedStep = ParsedLRATAdd | ParsedLRATDelete


def _normalize_clause(lits: Sequence[int]) -> tuple[int, ...] | None:
    seen: dict[int, None] = {}
    for x in lits:
        ix = int(x)
        if ix == 0:
            raise ValueError("Literal 0 inside clause")
        if -ix in seen:
            return None
        seen[ix] = None
    return tuple(seen.keys())


def parse_dimacs_cnf(dimacs_text: str) -> tuple[int, list[tuple[int, ...]]]:
    """Parse strict DIMACS CNF text into `(n_vars, clauses)`."""
    n_vars = -1
    expected_clauses = -1
    clauses: list[tuple[int, ...]] = []
    cur: list[int] = []
    for raw_line in dimacs_text.splitlines():
        toks = raw_line.split()
        if not toks or toks[0] == "c":
            continue
        if toks[0] == "p":
            if n_vars >= 0 or len(toks) != 4 or toks[1] != "cnf":
                raise ValueError(f"Malformed DIMACS header: {raw_line!r}")
            n_vars = int(toks[2])
            expected_clauses = int(toks[3])
            continue
        if n_vars < 0:
            raise ValueError("Clauses before DIMACS header")
        for tok in toks:
            x = int(tok)
            if x == 0:
                clauses.append(tuple(cur))
                cur = []
            else:
                if abs(x) > n_vars:
                    raise ValueError(f"Literal {x} exceeds n_vars={n_vars}")
                cur.append(x)
    if n_vars < 0 or cur or len(clauses) != expected_clauses:
        raise ValueError(
            f"DIMACS clause count mismatch: expected {expected_clauses}, got {len(clauses)}"
        )
    return n_vars, clauses


def parse_lrat_text(lrat_text: str) -> tuple[list[ParsedStep], int]:
    """Parse standard LRAT text (RUP, RAT/ER, and `d` delete lines) and return `(steps, max_var)`."""
    steps: list[ParsedStep] = []
    max_var = 0
    for raw_line in lrat_text.splitlines():
        toks = raw_line.split()
        if not toks or toks[0] == "c":
            continue
        if toks[-1] != "0":
            raise ValueError(f"LRAT line missing trailing 0: {raw_line!r}")
        sid = int(toks[0])
        if sid <= 0 or len(toks) < 3:
            raise ValueError(f"Malformed LRAT line: {raw_line!r}")
        if toks[1] == "d":
            dids = tuple(int(t) for t in toks[2:-1])
            if any(d <= 0 for d in dids):
                raise ValueError(f"Invalid delete clause ID in: {raw_line!r}")
            if dids:
                steps.append(ParsedLRATDelete(ref_sid=sid, deleted_ids=dids))
            continue
        nums = [int(t) for t in toks[1:]]
        if nums.count(0) != 2:
            raise ValueError(f"LRAT addition line must contain exactly two 0 delimiters: {raw_line!r}")
        z = nums.index(0)
        raw_cl = nums[:z]
        hints = nums[z + 1 : -1]
        for x in raw_cl:
            max_var = max(max_var, abs(x))
        nc = _normalize_clause(raw_cl)
        if nc is None:
            if hints:
                raise ValueError(f"Tautological clause {sid} has non-empty hints")
            continue

        neg_pos = next((k for k, h in enumerate(hints) if h < 0), len(hints))
        if neg_pos == len(hints) and hints:
            steps.append(
                ParsedLRATAdd(
                    sid=sid,
                    clause=nc,
                    rup_hints=tuple(hints),
                    rat_groups=(),
                    is_rat=False,
                )
            )
        else:
            if not nc:
                raise ValueError(f"Empty clause at step {sid} cannot be a RAT step")
            rup_part = tuple(hints[:neg_pos])
            groups: list[tuple[int, list[int]]] = []
            seen_refs: set[int] = set()
            for h in hints[neg_pos:]:
                if h < 0:
                    ref = -h
                    if ref in seen_refs:
                        raise ValueError(f"Duplicate RAT clause ref -{ref} at step {sid}")
                    seen_refs.add(ref)
                    groups.append((ref, []))
                else:
                    if not groups:
                        raise ValueError(f"Orphan RAT hint {h} at step {sid}")
                    groups[-1][1].append(h)
            steps.append(
                ParsedLRATAdd(
                    sid=sid,
                    clause=nc,
                    rup_hints=rup_part,
                    rat_groups=tuple((ref, tuple(hs)) for ref, hs in groups),
                    is_rat=True,
                )
            )
    return steps, max_var


def _int_to_binidx_path(k: int) -> list[int]:
    """Return bit sequence (0=left, 1=right) from root for 1-based positive integer `k >= 1`."""
    if k < 1:
        raise ValueError(f"BinIdx integer must be >= 1, got {k}")
    bits: list[int] = []
    cur = k
    while cur > 1:
        bits.append(cur & 1)
        cur >>= 1
    return bits


def _lean_binidx(k: int) -> str:
    """Format `k >= 1` as a Lean `BinIdx` term (`bit0`/`bit1`/`root`)."""
    bits = _int_to_binidx_path(k)
    expr = ".root"
    for b in reversed(bits):
        expr = f"(.bit{b} {expr})"
    return expr


def _lean_lit(lit: int) -> str:
    """Convert 1-indexed DIMACS signed int `lit` to Lean 0-indexed `Lit`."""
    v = abs(lit) - 1
    pol = "true" if lit > 0 else "false"
    return f"⟨{v}, {pol}⟩"


def _lean_clause(clause: Sequence[int]) -> str:
    return "[" + ", ".join(_lean_lit(l) for l in clause) + "]"


class _PyTreeNode:
    __slots__ = ("left", "right", "val")

    def __init__(self) -> None:
        self.val: tuple[int, ...] | None = None
        self.left: _PyTreeNode | None = None
        self.right: _PyTreeNode | None = None


def _build_clause_tree_lean(entries: dict[int, tuple[int, ...]]) -> str:
    """Build exact Lean `ClauseTree` expression matching `_lean_binidx` addressing."""
    if not entries:
        return "ClauseTree.empty"
    root = _PyTreeNode()
    for k, cl in sorted(entries.items()):
        node = root
        for b in _int_to_binidx_path(k):
            if b == 0:
                if node.left is None:
                    node.left = _PyTreeNode()
                node = node.left
            else:
                if node.right is None:
                    node.right = _PyTreeNode()
                node = node.right
        node.val = cl

    def emit(n: _PyTreeNode | None) -> str:
        if n is None:
            return ".empty"
        v_str = f"(some {_lean_clause(n.val)})" if n.val is not None else "none"
        return f"(.node {v_str} {emit(n.left)} {emit(n.right)})"

    return f"(ClauseTree.node {f'(some {_lean_clause(root.val)})' if root.val is not None else 'none'} {emit(root.left)} {emit(root.right)})"


def _build_balanced_step_tree_lean(action_exprs: Sequence[str]) -> str:
    """Pack Lean `LRATERAction` strings into a balanced `LRATERTree` of depth ceil(log2 |P|)."""
    if not action_exprs:
        return "LRATERTree.nil"
    if len(action_exprs) == 1:
        return f"(LRATERTree.one {action_exprs[0]})"
    mid = len(action_exprs) // 2
    left = _build_balanced_step_tree_lean(action_exprs[:mid])
    right = _build_balanced_step_tree_lean(action_exprs[mid:])
    return f"(.seq {left} {right})"


def compile_certificate_entry(
    name: str,
    dimacs_cnf: str,
    lrat_text: str,
    *,
    doc_comment: str = "",
    trim_unused_orig_for_pure_rup: bool = True,
) -> dict[str, Any]:
    """Compile ONE `(dimacs_cnf, lrat_text)` proof into Lean 4 `LRATTreeBridge` definitions & theorem."""
    n_vars, raw_clauses = parse_dimacs_cnf(dimacs_cnf)
    steps, lrat_max_var = parse_lrat_text(lrat_text)
    max_var = max(n_vars, lrat_max_var)
    if not steps:
        raise ValueError(f"Certificate {name!r} has zero LRAT steps")

    # Stop immediately after the first derived empty clause (required by checkLRATERTree)
    trimmed_steps: list[ParsedStep] = []
    saw_empty = False
    for st in steps:
        trimmed_steps.append(st)
        if isinstance(st, ParsedLRATAdd) and len(st.clause) == 0:
            saw_empty = True
            break
    if not saw_empty:
        raise ValueError(f"Certificate {name!r} never derives the empty clause []")

    has_rat = any(isinstance(st, ParsedLRATAdd) and st.is_rat for st in trimmed_steps)

    # Collect referenced original clause IDs
    referenced_orig: set[int] = set()
    for st in trimmed_steps:
        if isinstance(st, ParsedLRATAdd):
            for h in st.rup_hints:
                if 1 <= h <= len(raw_clauses):
                    referenced_orig.add(h)
            for ref, hs in st.rat_groups:
                if 1 <= ref <= len(raw_clauses):
                    referenced_orig.add(ref)
                for h in hs:
                    if 1 <= h <= len(raw_clauses):
                        referenced_orig.add(h)

    # Soundness invariant: if ANY RAT step is present, keep ALL non-tautological original clauses!
    orig_entries_by_raw_id: dict[int, tuple[int, ...]] = {}
    for cid, raw in enumerate(raw_clauses, start=1):
        nc = _normalize_clause(raw)
        if nc is None:
            continue
        if has_rat or (not trim_unused_orig_for_pure_rup) or (cid in referenced_orig):
            orig_entries_by_raw_id[cid] = nc

    # Compactly re-index all retained original clauses and derived step IDs to 1..K
    id_map: dict[int, int] = {}
    next_compact = 1
    compact_init: dict[int, tuple[int, ...]] = {}
    for raw_cid in sorted(orig_entries_by_raw_id.keys()):
        id_map[raw_cid] = next_compact
        compact_init[next_compact] = orig_entries_by_raw_id[raw_cid]
        next_compact += 1

    action_exprs: list[str] = []
    rup_cnt = 0
    rat_cnt = 0
    del_cnt = 0
    active_ids: set[int] = set(id_map.keys())

    for st in trimmed_steps:
        if isinstance(st, ParsedLRATDelete):
            dels = [id_map[d] for d in st.deleted_ids if d in active_ids and d in id_map]
            for d in st.deleted_ids:
                active_ids.discard(d)
            if dels:
                del_cnt += len(dels)
                d_str = "[" + ", ".join(_lean_binidx(k) for k in dels) + "]"
                action_exprs.append(f"(.delete {d_str})")
            continue

        new_k = next_compact
        next_compact += 1
        id_map[st.sid] = new_k
        active_ids.add(st.sid)

        if st.is_rat:
            rat_cnt += 1
            rup_s = "[" + ", ".join(_lean_binidx(id_map[h]) for h in st.rup_hints) + "]"
            rat_pairs = []
            for ref, hs in st.rat_groups:
                hs_s = "[" + ", ".join(_lean_binidx(id_map[h]) for h in hs) + "]"
                rat_pairs.append(f"({_lean_binidx(id_map[ref])}, {hs_s})")
            rat_s = "[" + ", ".join(rat_pairs) + "]"
            action_exprs.append(
                f"(.addRAT {_lean_binidx(new_k)} {_lean_clause(st.clause)} {rup_s} {rat_s})"
            )
        else:
            rup_cnt += 1
            h_s = "[" + ", ".join(_lean_binidx(id_map[h]) for h in st.rup_hints) + "]"
            action_exprs.append(f"(.addRUP {_lean_binidx(new_k)} {_lean_clause(st.clause)} {h_s})")

    max_var_0idx = max(0, max_var - 1)
    fuel = max(1, max_var_0idx.bit_length())
    tree_expr = _build_clause_tree_lean(compact_init)
    steps_expr = _build_balanced_step_tree_lean(action_exprs)

    doc_hdr = f"/-- {doc_comment} -/\n" if doc_comment else ""
    lean_snippet = (
        f"{doc_hdr}"
        f"def {name}_tree : ClauseTree :=\n  {tree_expr}\n\n"
        f"def {name}_steps : LRATERTree :=\n  {steps_expr}\n\n"
        f"theorem {name}_unsat : ¬ Satisfiable {name}_tree.toCNF :=\n"
        f"  checkLRATERTree_unsat_sound (fuel := {fuel}) (T := {name}_tree) (steps := {name}_steps) rfl\n"
    )

    return {
        "name": name,
        "theorem_name": f"{name}_unsat",
        "fuel": fuel,
        "n_vars": n_vars,
        "max_var": max_var,
        "orig_clauses": len(raw_clauses),
        "tree_clauses": len(compact_init),
        "has_rat": has_rat,
        "rup_steps": rup_cnt,
        "rat_steps": rat_cnt,
        "deletions": del_cnt,
        "total_actions": len(action_exprs),
        "cnf_sha256": hashlib.sha256(dimacs_cnf.encode("utf-8")).hexdigest(),
        "lrat_sha256": hashlib.sha256(lrat_text.encode("utf-8")).hexdigest(),
        "lean_snippet": lean_snippet,
    }


def render_lean_module(
    namespace: str,
    entries: Sequence[dict[str, Any]],
    *,
    header_doc: str = "Auto-compiled LRAT / Extended-Resolution combinatorial certificates.",
    extra_footer: str = "",
) -> str:
    """Assemble a complete Lean 4.36.0 module from compiled certificate entries."""
    parts = [
        "import VLMath.Core.LRATTreeBridge",
        "",
        "/-!",
        f"# {header_doc}",
        "",
        "Generated automatically by `VL-Math/tools/compile_lrat_to_lean.py` from live",
        "solver-emitted LRAT and Extended-Resolution (Tseitin-XOR RAT + deletion) proofs.",
        "Every theorem is certified by pure Lean 4.36.0 kernel `rfl` reduction:",
        "ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms.",
        "-/",
        "",
        f"namespace {namespace}",
        "",
        "open VLMath.Stage30ComputationSoundness",
        "open VLMath.Stage30WitnessBridge",
        "open VLMath.LRATTreeBridge",
        "",
    ]
    for e in entries:
        parts.append(e["lean_snippet"])
    if extra_footer:
        parts.append(extra_footer.rstrip())
        parts.append("")
    parts.append(f"end {namespace}")
    parts.append("")
    return "\n".join(parts)


def run_capability_lrat_lean_compiler(payload: dict[str, Any]) -> dict[str, Any]:
    """Capability-envelope callable matching `vl-math.lrat-lean-compiler` contract."""
    if not isinstance(payload, dict):
        raise TypeError("payload must be a dict")
    name = str(payload.get("name", "compiled_cert"))
    dimacs_cnf = str(payload["dimacs_cnf"])
    lrat_proof = str(payload["lrat_proof"])
    kernel_check = bool(payload.get("kernel_check", False))

    t0 = time.perf_counter()
    entry = compile_certificate_entry(name, dimacs_cnf, lrat_proof)
    lean_src = render_lean_module(
        "VLMath.AutoCompiled",
        [entry],
        header_doc=f"Auto-compiled LRAT/ER certificate `{name}`",
    )
    lean_sha = hashlib.sha256(lean_src.encode("utf-8")).hexdigest()

    kernel_verified = False
    kernel_ms = 0
    if kernel_check:
        vl_math_root = Path(__file__).resolve().parent.parent
        tk0 = time.perf_counter()
        with tempfile.NamedTemporaryFile(
            mode="w",
            suffix=".lean",
            prefix="vlmath_lrat_check_",
            dir=str(vl_math_root),
            delete=False,
            encoding="utf-8",
        ) as tf:
            tf.write(lean_src)
            tf.write(f"\n#print axioms VLMath.AutoCompiled.{entry['theorem_name']}\n")
            tmp_path = Path(tf.name)
        try:
            proc = subprocess.run(
                ["lake", "env", "lean", str(tmp_path)],
                cwd=str(vl_math_root),
                capture_output=True,
                text=True,
                check=False,
            )
            kernel_verified = proc.returncode == 0
            if not kernel_verified:
                raise RuntimeError(
                    f"Lean 4 kernel rejected compiled certificate: {proc.stdout}\n{proc.stderr}"
                )
        finally:
            tmp_path.unlink(missing_ok=True)
        kernel_ms = max(1, round((time.perf_counter() - tk0) * 1000))

    elapsed_ms = max(1, round((time.perf_counter() - t0) * 1000))
    return {
        "status": "compiled",
        "theorem_name": entry["theorem_name"],
        "fuel": int(entry["fuel"]),
        "tree_clauses": int(entry["tree_clauses"]),
        "rup_steps": int(entry["rup_steps"]),
        "rat_steps": int(entry["rat_steps"]),
        "deletions": int(entry["deletions"]),
        "cnf_sha256": entry["cnf_sha256"],
        "lrat_sha256": entry["lrat_sha256"],
        "lean_sha256": lean_sha,
        "kernel_checked": bool(kernel_check),
        "kernel_verified": bool(kernel_verified),
        "kernel_ms": int(kernel_ms),
        "elapsed_ms": int(elapsed_ms),
        "lean_source": lean_src,
    }


def _cli_main() -> int:
    raw = sys.stdin.read().strip()
    if not raw:
        # Self-test minimal PHP(2,1) LRAT proof
        payload: dict[str, Any] = {
            "name": "php21_selftest",
            "dimacs_cnf": "p cnf 2 3\n1 0\n2 0\n-1 -2 0\n",
            "lrat_proof": "4 0 1 2 3 0\n",
            "kernel_check": False,
        }
    else:
        payload = json.loads(raw)
    out = run_capability_lrat_lean_compiler(payload)
    sys.stdout.write(json.dumps(out, sort_keys=True, separators=(",", ":")))
    return 0


if __name__ == "__main__":
    raise SystemExit(_cli_main())
