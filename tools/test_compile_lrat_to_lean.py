#!/usr/bin/env python3
"""Unit and live Lean 4.36.0 kernel tests for `tools/compile_lrat_to_lean.py`."""

from __future__ import annotations

import sys
from pathlib import Path

import pytest

TOOLS_DIR = Path(__file__).resolve().parent
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from compile_lrat_to_lean import (
    compile_certificate_entry,
    parse_dimacs_cnf,
    parse_lrat_text,
    run_capability_lrat_lean_compiler,
)


def test_compile_rup_and_delete_certificate() -> None:
    dimacs = "p cnf 2 3\n1 0\n2 0\n-1 -2 0\n"
    lrat = "4 0 1 2 3 0\n"
    nv, cls = parse_dimacs_cnf(dimacs)
    assert nv == 2 and len(cls) == 3
    steps, mv = parse_lrat_text(lrat)
    assert len(steps) == 1 and mv == 0

    entry = compile_certificate_entry("tiny_rup", dimacs, lrat)
    assert entry["has_rat"] is False
    assert entry["rup_steps"] == 1
    assert entry["rat_steps"] == 0
    assert "checkLRATERTree_unsat_sound" in entry["lean_snippet"]


def test_compile_rat_retains_all_original_clauses_for_soundness() -> None:
    # Odd-cycle 3-var XOR + an unused extra clause (4 5 0); because RAT steps are present,
    # the compiler MUST keep ALL original non-tautological clauses in ClauseTree!
    dimacs = (
        "p cnf 5 7\n"
        "1 2 0\n-1 -2 0\n"
        "2 3 0\n-2 -3 0\n"
        "1 3 0\n-1 -3 0\n"
        "4 5 0\n"
    )
    lrat = (
        "8 -6 1 2 0 0\n"
        "9 -6 -1 -2 0 0\n"
        "10 6 -1 2 0 0\n"
        "11 6 1 -2 0 0\n"
        "12 6 2 0 1 10 0\n"
        "13 6 0 12 2 11 0\n"
        "13 d 1 2 10 11 12 0\n"
        "14 3 0 13 3 5 9 0\n"
        "15 0 14 13 4 6 8 0\n"
    )
    entry = compile_certificate_entry("odd_cycle_er", dimacs, lrat, trim_unused_orig_for_pure_rup=True)
    assert entry["has_rat"] is True
    assert entry["tree_clauses"] == 7  # MUST NOT drop clause 7 when RAT is used!
    assert entry["rat_steps"] == 4
    assert entry["rup_steps"] == 4
    assert entry["deletions"] == 5


def test_rejects_proof_without_empty_clause() -> None:
    dimacs = "p cnf 2 2\n1 2 0\n-1 2 0\n"
    lrat = "3 2 0 1 2 0\n"
    with pytest.raises(ValueError, match="never derives the empty clause"):
        compile_certificate_entry("incomplete", dimacs, lrat)


def test_live_lean4_kernel_check_tseitin_xor_er() -> None:
    """End-to-end compile + LIVE Lean 4.36.0 `lake env lean` kernel check on a Tseitin-XOR ER proof."""
    dimacs = "p cnf 3 6\n1 2 0\n-1 -2 0\n2 3 0\n-2 -3 0\n1 3 0\n-1 -3 0\n"
    lrat = (
        "7 -4 1 2 0 0\n"
        "8 -4 -1 -2 0 0\n"
        "9 4 -1 2 0 0\n"
        "10 4 1 -2 0 0\n"
        "11 4 2 0 1 9 0\n"
        "12 4 0 11 2 10 0\n"
        "12 d 1 2 9 10 11 0\n"
        "13 3 0 12 3 5 8 0\n"
        "14 0 13 12 4 6 7 0\n"
    )
    out = run_capability_lrat_lean_compiler(
        {
            "name": "live_er_k3",
            "dimacs_cnf": dimacs,
            "lrat_proof": lrat,
            "kernel_check": True,
        }
    )
    assert out["status"] == "compiled"
    assert out["kernel_checked"] is True
    assert out["kernel_verified"] is True
    assert out["rat_steps"] == 4
    assert out["deletions"] == 5
    assert len(out["lean_sha256"]) == 64
