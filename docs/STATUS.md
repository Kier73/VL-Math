# VL-Math — Formalized Modules, Milestones, and Cross-Repository Status

This document preserves the theorem inventory, milestone records, and PR-level progress moved out of `README.md`.

## Formalized Theorem Families (`VLMath/Core/` — 65 Lean 4.36.0 Modules)

- **Representation and Observer Core:** Faithfulness characterizes predicate expressibility; equal codes induce equal views; injective compatible code maps preserve faithfulness; indexed representation products are faithful iff the family jointly separates all source pairs; complementary lossy representations can jointly be faithful.
- **Observer Lattice and Quotients:** Products form joins and common coarsenings form meets in the observer information lattice (with explicit `Nonempty R.Code` condition); a formalized 3-state $M_3$ counterexample proves the general observer lattice is non-distributive ([OBSERVER_QUOTIENT.md](OBSERVER_QUOTIENT.md), [REPRESENTATION_FAMILIES.md](REPRESENTATION_FAMILIES.md), [REPRESENTATION_FAMILY_QUOTIENTS.md](REPRESENTATION_FAMILY_QUOTIENTS.md), [REPRESENTATION_OBSERVER_BRIDGE.md](REPRESENTATION_OBSERVER_BRIDGE.md), [REPRESENTATION_FAMILY_DYNAMICS.md](REPRESENTATION_FAMILY_DYNAMICS.md)).
- **Future-Observer Completion (`VLMath.Core.FutureObserver`, PR #19):** Proves the all-future kernel is the greatest action-preserved relation inside the present kernel, inducing quotient transitions and universal factorization ([FUTURE_OBSERVER_DYNAMICS.md](FUTURE_OBSERVER_DYNAMICS.md)).
- **Affine Future-Observer Quotient (`VLMath.Core.AffineObserver`, PR #20):** Specializes future closure to affine maps over a field and linear observers via least pullback-closed dual subspaces ([AFFINE_OBSERVER_QUOTIENT.md](AFFINE_OBSERVER_QUOTIENT.md)).
- **Affine Coordinate Compiler (`VLMath.Core.AffineObserverCoordinates`, PR #21):** Converts a certified dual basis into explicit quotient matrices, biases, and exact observer decoders proving $z(T_a x) = M_a z(x) + c_a$ ([AFFINE_COORDINATE_COMPILER.md](AFFINE_COORDINATE_COMPILER.md)).
- **Binary Affine Certificate Checker (`VLMath.Core.BinaryAffineCertificate`, PR #22):** Finite $\mathrm{GF}(2)$ certificate packet with sound-and-complete Boolean verifier proving basis span, future-equivalence, and pullback correspondence.
- **Time-Varying Future Observers ([TIME_VARYING_FUTURE_OBSERVER.md](TIME_VARYING_FUTURE_OBSERVER.md)):** Combines changing observation frames with all-future closure while keeping hash digests separate from mathematical faithfulness.
- **ADE Spherical Invariant Kernel (`VLMath.Core.SphericalInvariant`):** Exact rational Laurent kernel for Klein degrees, lattice-point Molien coefficients, and companion dependency-free Python tests across 15 ADE degree pairs and half-integer spins 0..10 ([SPHERICAL_INVARIANT_KERNEL.md](SPHERICAL_INVARIANT_KERNEL.md)).
- **Stage 30 Computation Soundness & LRAT-to-Lean Compiler (`tools/compile_lrat_to_lean.py`, `tools/test_algosolve_handoff.py`):** Compiles finite RUP/LRAT proofs from `algosolve` and `P-NP-main` into Lean 4 verification artifacts (`capabilities/vl-math.lrat-lean-compiler.capability.json`).

## Cross-Repository Producer & Reference Bridges

- **Navigable-Compute NCR-006 Producer Bridge:** Exports canonical $\mathrm{GF}(2)$ quotients (e.g., 128-bit source -> 3-bit quotient, 10,269-byte packet) into `VLMath.Core.BinaryAffineCertificate` verified by Lean 4.36.0.
- **The Virtual Layer (`adapters/ecosystem_bridge/vlmath_bridge.py`):** Cross-checks `BinaryAffineCertificate`, `FiniteAffineCertificate`, `AdaptiveRouting`, and `ObservationContinuity` contracts.
- **Dynamic Local-to-Global Agenda ([DYNAMIC_LOCAL_GLOBALITY.md](DYNAMIC_LOCAL_GLOBALITY.md)):** Proposed chain-map dynamics for cellular sheaf $H^1$ obstructions (open agenda, not yet a Lean theorem).
- **External Research Reservoirs ([FRONTIER_MATH_SYNTHESIS.md](FRONTIER_MATH_SYNTHESIS.md)):** Studies remote forks `Kier73/math`, `Kier73/formal-math`, and `Kier73/formal-papers` without elevating unverified external claims.

## Initial Milestones (`M0`–`M4`)

- `M0` (Pinned Lean 4.36.0 / Mathlib 4.36.0 Lake environment + CI): Complete.
- `M1`–`M4` (Conceptual kernel, epistemic vs. representational failure examples, preservation/reconstruction theorems, end-to-end verified examples): Complete across `VLMath/Core/` and `VLMath/Examples/`.
