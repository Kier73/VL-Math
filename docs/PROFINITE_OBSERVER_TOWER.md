# Profinite Observer Towers

**Status:** finite-level construction and surjectivity lemmas are Lean-verified; the new finite-prefix theorem is undergoing a proof repair. Infinite realization remains open.

## Construction

For each finite experiment depth n, quotient the source carrier by the
relation that all observer coordinates agree after every action word of
length at most n. Denote this quotient by Q_n.

The horizon filtration gives canonical maps
[
\pi_n : Q_{n+1} \to Q_n.
]
They forget the newest layer of experiments. Every map is surjective: any
class at depth n has a representative source state, and that same state
represents a class at depth n+1.

The observer tower is the inverse-limit type
[
\widehat S = \{(q_n)_{n\in\mathbb N} : \pi_n(q_{n+1})=q_n\}.
]
It contains exactly the coherent sequences of finite-horizon behavioural
classes. Every source state x has a canonical code
[
x \mapsto ([x]_0,[x]_1,[x]_2,\ldots).
]

The formal theorem canonicalTowerCode_eq_iff_actionFutureEquivalent proves
that two source states have the same tower code iff they are indistinguishable
under the complete action-future observer family. Thus the canonical map
factors injectively through the complete future-observer quotient.

## What this does and does not establish

The current Lean module proves:

- finite-horizon quotient construction;
- canonical surjective truncation maps;
- the coherent inverse-limit structure as a type;
- a canonical tower code for every source state;
- equality of tower codes iff complete action-future equivalence;
- an injective embedding of the complete future-observer quotient into the coherent tower.

It does not yet prove topological compactness, that every coherent tower
point is approximated by source states, or that every point is realizable.
Those questions are distinct:

1. **Compactness:** if every Q_n is finite and discrete, the product is
   compact; the coherence equations define a closed subset.
2. **Density:** the canonical source image is dense in the inverse limit
   when every finite prefix of a coherent point can be represented by a
   source state. This follows from the quotient construction at a single
   horizon, but should be formalized as a cylinder-neighborhood theorem.
3. **Surjectivity / new ideal behaviours:** a coherent tower point may fail
   to come from any original state. Such points are genuine completion
   candidates, not automatically realizable computations.
4. **Finite-state collapse:** the existing Moore-bound theorem says that
   finite-state systems stabilize at a finite horizon, so their tower adds
   no new behavioural distinctions.

The main research question is whether infinite systems have nontrivial
observer completions and what structural conditions make those ideal points
useful for emulation, prediction, or scientific computation.

## Finite-level surjectivity (machine checked)

The Lean module now proves two distinct finite-level statements:

- `truncateHorizon_surjective`: every class at horizon `n` is the truncation of a class at horizon `n+1`.
- `canonicalTowerCode_level_surjective`: every class in `Q_n` is attained by the depth-`n` coordinate of some canonical source-state tower code.

These results justify surjectivity of the finite quotient maps and show that every finite-coordinate cylinder is hit at that coordinate. They do **not** imply that every coherent infinite tower is the code of one source state; the infinite realization question remains separate.


## Finite-prefix approximation (proof repair pending)

The theorem `canonicalTowerCode_matches_finite_prefix` states that for every
coherent tower and every finite depth n, there exists one source state whose
canonical tower code agrees with that tower at every coordinate up to n. The
proof chooses a representative at level n and repeatedly applies the
coherence equations to truncate the equality to lower levels.

The intended result is stronger than checking a single coordinate: it proves that every
finite cylinder around a coherent tower point is hit by the canonical source
image. It therefore supplies the algebraic core of density in the inverse-limit
cylinder topology. It still does not produce one source state matching all
infinitely many coordinates at once, so full realization and compactness
remain separate questions.
