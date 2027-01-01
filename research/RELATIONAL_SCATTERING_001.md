# Relational Scattering Computation — formalization seed

This branch introduces the first Lean layer for relational path composition.

## Definitions

A Ground is a type of states. A path stage is an endomorphism of that Ground.
For stages \(f,g\), ordered composition is

\[
\operatorname{compose}(f,g)=g\circ f.
\]

The order is operational: first apply \(f\), then apply \(g\).

## Proved in the current module

- composition is associative;
- identity is a left and right unit;
- composition preserves injectivity when both stages are injective;
- composition preserves bijectivity when both stages are bijective;
- finite Grounds are represented by Fin n, with finite path stages as
  endomorphisms.

The theorems are generic over the state type; finiteness is not required for
the algebraic laws themselves.

## Scope and next proof obligations

This module proves elementary composition laws. It does not prove that a
physical communication channel realizes a given function, that a finite
observation identifies an unknown function without exhaustive coverage, or
that a spectral approximation yields an exact symbolic operation.

Next steps:

1. define finite relation tables and prove their evaluator agrees with the
   corresponding function;
2. formalize equality of realizers as equality of induced Ground maps while
   retaining distinct provenance records outside the semantic equality;
3. define observer projections and information loss;
4. connect a verified finite transition system to the VGI interpreter contract;
5. investigate finite spectral invariants with explicit separation and
   stability hypotheses.
