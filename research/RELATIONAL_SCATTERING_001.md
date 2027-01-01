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


## Spectral moment invariance under state relabeling

The Lean module now defines finite-horizon fixed-point sets for an endomap and
proves that conjugating the map by a state-space equivalence induces an
equivalence of those fixed-point sets at every horizon. Consequently, their
finite cardinalities are equal.

For a functional graph, these cardinalities are the exact trace moments
\(\operatorname{tr}(A^k)\). Thus the trace-moment sequence is invariant under
renaming/relabeling states. This formalizes one of the key empirical tests in
the E-CPU implementation.

The theorem does not assert that the trace sequence uniquely identifies the
map. It identifies a relabeling-invariant structural summary.


## Joint-observer separation and redundancy

For observers \(a:X\to A\) and \(b:X\to B\), define
\(J(x)=(a(x),b(x))\). The Lean development proves that \(J\) is injective
exactly when every pair of states that agrees under both observers is equal.
A distinction made by either observer survives the joint map.

It also proves a redundancy criterion: if \(a=g\circ b\), then adding \(a\)
to \(b\) creates no new distinctions; the joint map is injective exactly
when \(b\) already is. This gives a formal criterion for eliminating
communication paths whose observations factor through stronger paths.

The concrete four-state example uses the high and low bit maps
\(a(x)=\lfloor x/2\rfloor\) and \(b(x)=x\bmod 2\) on \(\mathrm{Fin}(4)\).
Each observer separately is non-injective, but their joint map is injective.
The result is proved in Lean, not merely checked by a test fixture.

The fixed-point-set conjugacy theorem establishes an equivalence of
finite-horizon periodic-state subtypes under Ground relabeling. The
cardinality theorem is stated with explicit finite instances for the
subtypes, avoiding any unverified automatic finiteness inference.
