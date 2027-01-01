"""End-to-end Algosolve LRAT -> VL-Math Lean kernel handoff."""
from __future__ import annotations

import hashlib
import os
import sys
import unittest
from pathlib import Path

PNP_ADAPTERS = Path(os.environ.get("PNP_ADAPTERS_DIR", str(Path(__file__).resolve().parents[1] / "P-NP-main" / "adapters")))
VL64_SRC = Path(os.environ.get("VL64_SRC", str(Path(__file__).resolve().parents[1] / "VL-64-main" / "src")))
for _path in (PNP_ADAPTERS, VL64_SRC):
    if str(_path) not in sys.path:
        sys.path.insert(0, str(_path))

from proof_emitting_cascade import run_capability_proof_cascade
from vld64.micro_proof import verify_lrat as vl64_verify_lrat

from algosolve.lrat_proof_factory import run_capability_proof_factory
from tools.compile_lrat_to_lean import run_capability_lrat_lean_compiler


class AlgosolveToVLMathKernelHandoffTests(unittest.TestCase):
    def test_native_lrat_proof_becomes_kernel_checked_lean_theorem(self) -> None:
        proof = run_capability_proof_factory({
            "family": "php",
            "pigeons": 2,
            "holes": 1,
            "emit_deletions": True,
            "verify_vl64": True,
        })
        self.assertEqual(proof["status"], "UNSAT")
        self.assertTrue(proof["certified"])
        self.assertTrue(proof["vl64_verified"])
        self.assertTrue(proof["dimacs_cnf"])
        self.assertTrue(proof["lrat_proof"])
        self.assertEqual(
            hashlib.sha256(proof["dimacs_cnf"].encode("utf-8")).hexdigest(),
            proof["cnf_sha256"],
        )
        self.assertEqual(
            hashlib.sha256(proof["lrat_proof"].encode("utf-8")).hexdigest(),
            proof["lrat_sha256"],
        )

        compiled = run_capability_lrat_lean_compiler({
            "name": "algosolve_php21_handoff",
            "dimacs_cnf": proof["dimacs_cnf"],
            "lrat_proof": proof["lrat_proof"],
            "kernel_check": True,
        })
        self.assertEqual(compiled["status"], "compiled")
        self.assertTrue(compiled["kernel_checked"])
        self.assertTrue(compiled["kernel_verified"])
        self.assertEqual(compiled["cnf_sha256"], proof["cnf_sha256"])
        self.assertEqual(compiled["lrat_sha256"], proof["lrat_sha256"])
        self.assertEqual(
            hashlib.sha256(compiled["lean_source"].encode("utf-8")).hexdigest(),
            compiled["lean_sha256"],
        )
        self.assertTrue(compiled["theorem_name"].endswith("_unsat"))


class PNPToVLMathKernelHandoffTests(unittest.TestCase):
    def test_pnp_cascade_proof_becomes_kernel_checked_lean_theorem(self) -> None:
        # Two pigeons competing for one hole: x1 and x2, with at most one occupant.
        # The P-NP cascade must emit an LRAT refutation that VL-Math independently compiles.
        proof = run_capability_proof_cascade({
            "n_vars": 2,
            "clauses": [[1], [2], [-1, -2]],
        })
        self.assertEqual(proof["status"], "UNSAT")
        self.assertTrue(proof["verified"])
        self.assertTrue(proof["dimacs_cnf"])
        self.assertTrue(proof["lrat_proof"])
        self.assertEqual(
            hashlib.sha256(proof["dimacs_cnf"].encode("utf-8")).hexdigest(),
            proof["cnf_sha256"],
        )
        self.assertEqual(
            hashlib.sha256(proof["lrat_proof"].encode("utf-8")).hexdigest(),
            proof["lrat_sha256"],
        )

        # Independent verifier boundary: P-NP's producer receipt is not treated
        # as sufficient evidence by the downstream Lean compiler.
        vl64 = vl64_verify_lrat(proof["dimacs_cnf"], proof["lrat_proof"])
        self.assertTrue(vl64["verified"])
        self.assertEqual(vl64["status"], "VERIFIED")

        compiled = run_capability_lrat_lean_compiler({
            "name": "pnp_php21_handoff",
            "dimacs_cnf": proof["dimacs_cnf"],
            "lrat_proof": proof["lrat_proof"],
            "kernel_check": True,
        })
        self.assertEqual(compiled["status"], "compiled")
        self.assertTrue(compiled["kernel_checked"])
        self.assertTrue(compiled["kernel_verified"])
        self.assertEqual(compiled["cnf_sha256"], proof["cnf_sha256"])
        self.assertEqual(compiled["lrat_sha256"], proof["lrat_sha256"])
        self.assertTrue(compiled["theorem_name"].endswith("_unsat"))


if __name__ == "__main__":
    unittest.main()
