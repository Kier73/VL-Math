# Decision 0012: The observer information lattice is not distributive in general

- **Status:** Accepted; finite Lean example verified by the pinned Lean 4.36.0 project build
- **Date:** 2026-12-01
- **Scope:** A concrete M₃ sublattice on a three-state representation

## Context

The quotient observer construction now yields a lattice for inhabited
representation-code types. Lattice operations alone do not imply
distributivity or completeness. The next question is whether distributivity
can be claimed in general.

## Decision

Record an explicit counterexample over the identity representation of
`Fin 3`. Define three two-block observers:
- A merges 0 and 1;
- B merges 0 and 2;
- C merges 1 and 2.

The join of B and C is equivalent to the identity observer. The meets of
A with B and A with C are equivalent to the constant observer. A is not
equivalent to the constant observer.

Consequently:

```text
A ⊓ (B ⊔ C) ≠ (A ⊓ B) ⊔ (A ⊓ C).
```

## Rationale

- The example is finite, explicit, and checked against the actual quotient
  observer lattice.
- It identifies the source of failure: distinct binary kernels can jointly
  generate the universal equivalence relation, while a different pair of
  kernels jointly retains every state.
- The result blocks an unjustified distributivity claim for the general
  observer information lattice.

## Consequences

- The general observer information lattice is not distributive.
- Specialized sublattices may still be distributive; no classification is
  claimed.
- No completeness claim is implied.
- The example concerns deterministic total observers over one fixed
  representation.

## Revisit when

A characterization of distributive observer subfamilies or a broader
structural classification of observer lattices is developed.
