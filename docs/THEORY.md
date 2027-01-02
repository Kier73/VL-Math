# VL-Math — Research Programme, Conceptual Framework, and Standards

This document preserves the conceptual ambition, research questions, foundational principles, and working standards moved out of `README.md`.

## 1. Central Ambition: Epistemic vs. Representational Failure

VL-Math formalizes mathematical reasoning about structures encountered through partial viewpoints and multiple representations. Two distinct failure modes are tracked separately:

1. **Epistemic failure:** An observer or model produces a wrong prediction.
2. **Representational failure:** The chosen coordinates, basis, language, or state encoding cannot express the target structure.

The formal programme models six interacting primitives: **Structures** (objects and relations), **Representations** (encodings, coordinates, bases), **Observers** (partial viewpoints and access), **Transformations** (maps between structures, representations, and observers), **Invariants** (properties preserved under declared maps), and **Inference** (rules linking observations to conclusions).

## 2. Core Research Questions

- **Representation and adequacy:** Faithfulness, information loss, recoverability, intrinsic vs. coordinate-dependent properties, and representation-change effects.
- **Observers and information:** Formal observer models, inference from partial access, separating access vs. representation disagreement, and combining partial viewpoints.
- **Infinite and changing spaces:** Finite descriptions of infinite objects, local-to-global reconstruction, limits and refinements, and detecting vocabulary expansion boundaries.
- **Verified discovery:** Connecting computational conjecture/counterexample generation to Lean 4 kernel-checked proofs while keeping empirical results separate from theorems.

## 3. Progress Taxonomy

| Status | Meaning |
|---|---|
| **Question** | Precise problem statement worth formal study. |
| **Conjecture** | Claim with explicit definitions and hypotheses, not yet proved. |
| **Experimental evidence** | Computational test or counterexample supporting or refuting a conjecture. |
| **Formalized definition** | Lean 4 definition with documented mathematical interpretation. |
| **Verified result** | Theorem whose proof compiles under the pinned Lean 4 / Mathlib toolchain. |
| **Established result** | Verified result with reviewed axioms, documentation, examples, and reproducible build. |

## 4. Foundational Principles and Formalization Standards

1. **Definitions before conclusions:** Explicit meanings before theorems; keep ambiguity visible.
2. **Separate object, representation, observer, and inference.**
3. **Make assumptions visible:** Audit classical choice and axiom dependencies (`#print axioms`).
4. **Treat representation changes as mathematical operations** with explicit domains, codomains, and loss properties.
5. **Respect infinite mathematics:** Finite computation illuminates structure but does not prove universal claims.
6. **Preserve counterexamples** as first-class artifacts (e.g., the 3-state $M_3$ non-distributivity witness for the observer lattice).
7. **Keep discovery distinct from verification:** The Lean kernel checks accepted proofs; `sorry`, `admit`, and unjustified `unsafe` code are forbidden in claimed-complete results.
8. **Documentation accompanies every proof:** State motivation, mathematical meaning, hypotheses, proof strategy, examples, counterexamples, dependencies, and reproduction steps.

## 5. Research Loop and Definition of Done

Frame question -> Define objects -> Probe boundaries computationally -> Formalize minimum viable theory in Lean -> Prove and audit axioms -> Connect to tested executable contracts -> Document limits -> Challenge with adversarial cases.

A development is established when definitions and hypotheses are explicit, `lake build` succeeds under `lean-toolchain` (`4.36.0`) with zero `sorry`, axioms are audited, boundary cases are documented, and external reproduction succeeds. See [ECOSYSTEM_MATHEMATICS_MAP.md](ECOSYSTEM_MATHEMATICS_MAP.md), [FRONTIER_MATH_SYNTHESIS.md](FRONTIER_MATH_SYNTHESIS.md), and [DECISIONS/](DECISIONS/).
