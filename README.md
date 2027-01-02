# VL-Math

VL-Math formalizes mathematical representations, partial observers, quotient dynamics, and finite algebraic certificates in Lean 4 with companion Python verification tools. It accepts finite observer specifications, binary affine packets, and LRAT proofs, and it outputs kernel-checked Lean theorems and capability verification artifacts.

| Field | Value |
|---|---|
| Ecosystem role | Formal Lean 4.36.0 verification spine and LRAT-to-Lean compiler (`vl-math.lrat-lean-compiler`). |
| Status | Verified (`lake build` completes 18,448 jobs; 28 Python/Lean handoff tests pass). |
| Runtime | Lean 4.36.0 and Mathlib 4.36.0 (`lake`), Python >=3.11 (`tools/` and `experiments/`), optional C11. |
| Verification | `lake build && python -m unittest discover -s experiments -p 'test_*.py' -q && python -m pytest tools -q` |
| Upstream / Downstream | `algosolve`, `P-NP-main`, `Navigable-Compute-main` (producer handoffs), and remote forks (`formal-math`, `formal-papers`, `math`) -> `The Virtual Layer`, `Structural-Vision-main`. |

## Implemented Behavior

- Formalizes 65 core Lean 4 modules in `VLMath/Core/` covering representation faithfulness, indexed representation families, observer refinement, observer products, greatest common coarsenings, and the observer information lattice (including the 3-state $M_3$ non-distributivity counterexample).
- Proves all-future observer quotient completion (`VLMath.Core.FutureObserver`), affine future-observer dual-subspace closure (`VLMath.Core.AffineObserver`), affine coordinate compilation (`VLMath.Core.AffineObserverCoordinates`), and sound-and-complete $\mathrm{GF}(2)$ binary affine certificate verification (`VLMath.Core.BinaryAffineCertificate`).
- Formalizes the ADE spherical invariant Laurent kernel (`VLMath.Core.SphericalInvariant`), operational bisimulation (`VLMath.Core.OperationalBisimulation`), and Stage 30 computation soundness modules.
- Compiles finite LRAT proofs from `algosolve` and `P-NP-main` into checkable Lean artifacts (`tools/compile_lrat_to_lean.py`) and exports the 15-key capability manifest (`capabilities/vl-math.lrat-lean-compiler.capability.json`).
- Verifies companion Python experiments (`experiments/test_*.py`) covering finite observer refinement, finite spectrum fingerprints, and ADE spherical invariants across 15 degree pairs.

## Scope and Non-Claims

- Every Lean theorem holds strictly under its explicit formal hypotheses, imported Mathlib definitions, and Lean axioms.
- Existence proofs for predictors, policies, and quotient representatives use classical choice; constructive basis choices are passed explicitly as certified packets.
- Lean and Python checks in this repository do not prove computable learning, cost-optimality, sensor authenticity, or receiver authorization.
- Studies of remote reference forks (`Kier73/math`, `Kier73/formal-math`, `Kier73/formal-papers`) preserve original provenance and do not promote unverified external manuscripts to verified VL-Math theorems.

## Verification

Run the Lean 4 build, Python experiment tests, and LRAT handoff tool tests from the repository root:

```sh
lake build
python -m unittest discover -s experiments -p 'test_*.py' -q
python -m pytest tools -q
```

Observed results on cold local runs:

- `lake build`: `Build completed successfully (18448 jobs).`
- `python -m unittest discover -s experiments -p 'test_*.py' -q`: `Ran 22 tests ... OK`.
- `python -m pytest tools -q`: `6 passed` (`0 failed`).

On a fresh clone, run `lake exe cache get` before `lake build` to fetch prebuilt Mathlib 4.36.0 artifacts.

## Architecture and Entrypoints

| Path | Responsibility | Primary Interface / Output |
|---|---|---|
| `VLMath.lean` | Root Lean library import module | Compiled Lean 4 library |
| `VLMath/Core/` | 65 core modules for structures, representations, observers, quotients, and certificates | Kernel-checked theorems |
| `VLMath/Examples/` | Finite models, counterexamples (including $M_3$), and certificate regression fixtures | Compiled Lean examples |
| `VLMath/Auto/`, `VLMath/ExactFourier/` | Automation helpers and exact Fourier/spectral formalizations | Lean modules |
| `tools/compile_lrat_to_lean.py` | LRAT-to-Lean compiler and capability entrypoint | `run_capability_lrat_lean_compiler` |
| `tools/test_algosolve_handoff.py` | Cross-repo LRAT handoff tests with `algosolve`, `P-NP-main`, and `VL-64-main` | Pytest suite (`tools/`) |
| `experiments/` | Companion dependency-free Python refinement and spherical invariant tests | `unittest` suite |
| `capabilities/` | Capability envelope for the LRAT-to-Lean compiler | `vl-math.lrat-lean-compiler.capability.json` |
| `lean-toolchain`, `lakefile.lean`, `lake-manifest.json` | Pinned Lean 4.36.0 and Mathlib 4.36.0 environment configuration | Reproducible Lake build |
| `docs/THEORY.md` | Research programme, epistemic vs. representational failure, and proof standards | Reference documentation |
| `docs/STATUS.md` | Formalized theorem inventory, PR milestones, and cross-repo bridges | Reference documentation |

## Terminology

| Virtual Layer Term | Standard Equivalent | Meaning in This Repo |
|---|---|---|
| Observer | Projection function / measurement viewpoint | Formal map from source carrier states to observable views inducing an equivalence kernel. |
| Predictive / Future-Observer Quotient | Myhill-Nerode / Moore minimal state quotient | Greatest action-preserved equivalence relation inside the present observer kernel (`VLMath.Core.FutureObserver`). |
| Virtual Ground | Versioned state-transition specification | Declared carrier, transition family, and observer contract formalized in Lean structures. |
| Capability Envelope | Signed, typed cross-repo artifact manifest | 15-key zero-float JSON manifest exporting `vl-math.lrat-lean-compiler`. |
| Receipt | Content-addressed audit record | Structured verification packet checked by `BinaryAffineCertificate` or `compile_lrat_to_lean.py`. |

## Related Repositories

- `The Virtual Layer`: Verifies cross-repo Lean contract alignment through `adapters/ecosystem_bridge/vlmath_bridge.py`.
- `Structural-Vision-main`: Reuses `VLMath` representation and observer modules inside `formal/`.
- `Navigable-Compute-main`: Exports NCR-006 $\mathrm{GF}(2)$ quotient packets verified by `VLMath.Core.BinaryAffineCertificate`.
- `algosolve` and `P-NP-main`: Supply LRAT proofs consumed by `tools/test_algosolve_handoff.py`.
- Remote reference forks (`Kier73/math`, `Kier73/formal-math`, `Kier73/formal-papers`): Indexed as read-only mathematical study reservoirs in [docs/FRONTIER_MATH_SYNTHESIS.md](docs/FRONTIER_MATH_SYNTHESIS.md).
- Programme framing, theorem inventory, and architectural decisions live in [docs/THEORY.md](docs/THEORY.md), [docs/STATUS.md](docs/STATUS.md), [docs/ECOSYSTEM_MATHEMATICS_MAP.md](docs/ECOSYSTEM_MATHEMATICS_MAP.md), and [docs/DECISIONS/](docs/DECISIONS/).
