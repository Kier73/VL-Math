"""End-to-end Algosolve LRAT -> VL-Math Lean kernel handoff."""
from __future__ import annotations

import hashlib
import unittest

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


if __name__ == "__main__":
    unittest.main()
