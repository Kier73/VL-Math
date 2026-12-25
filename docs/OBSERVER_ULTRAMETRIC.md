# Observer-Induced Non-Archimedean Geometry

**Status:** formal candidate; Lean CI required. This note separates the theorem
proved in the current branch from the metric constructions still to be done.

## Core idea

A finite action word is an experiment. Given a representation family F
and deterministic action semantics, define two states to be separated within
depth n when some word of length at most n, observed through some coordinate
of F, produces unequal outputs.

The bounded observer kernels form a decreasing filtration:
[
K_0 \supseteq K_1 \supseteq K_2 \supseteq \cdots.
]
Each K_n is an equivalence relation. The new result is the strong
triangle law for its complement:
[
(x,z)\notin K_n
\implies
(x,y)\notin K_n\quad\text{or}\quad(y,z)\notin K_n.
]
Equivalently, if x and y agree on every experiment through depth n, and y
and z do too, then x and z also agree through depth n.

This is the threshold form of an ultrametric. If δ(x,y) is the least
length of a distinguishing experiment, with δ(x,y)=∞ when no such
experiment exists, then the natural scale
[
d(x,y)=2^{-\delta(x,y)},\qquad 2^{-\infty}:=0
]
is expected to satisfy the non-Archimedean inequality
[
d(x,z)\leq\max(d(x,y),d(y,z)).
]
The Lean module proves the threshold law directly, without yet introducing
real-valued distances or relying on analytic library machinery.

## Lean development

VLMath/Core/ObserverUltrametric.lean adds:

- separatedWithin: existence of a distinguishing experiment up to a finite
  depth.
- separatedWithin_iff_not_bounded: finite separation is exactly failure of
  bounded-horizon indistinguishability.
- separatedWithin_mono: separation persists at all larger depths.
- separatedWithin_symm: separation is symmetric.
- separatedWithin_ultrametric_triangle: the strong triangle law at every
  finite threshold.
- never_separated_iff_actionFutureEquivalent: the intersection of all
  zero-separation thresholds is exactly complete future-observer equivalence.

The last theorem identifies the kernel of the prospective pseudometric with
the existing future-observer equivalence relation. Thus the metric would be
genuine on the quotient by future equivalence, not necessarily on raw states.

## Why this raises the mathematical stakes

This changes the observer hierarchy from a mere sequence of partitions into
a geometry of distinguishability. The first experiment that separates two
states becomes a scale. Nearby states are those requiring deeper experiments
to tell apart. Quotienting by zero distance removes distinctions no possible
finite observation can expose.

Potential consequences include:

1. Observer topology. Finite-depth equivalence classes become clopen
   neighborhoods. The filtration gives a natural topology on the quotient.
2. Completion. Cauchy sequences represent states that become
   indistinguishable under every fixed finite experimental depth. Determine
   whether the completion adds meaningful ideal states or is already complete
   for finite systems.
3. Finite-state discreteness. The Moore bound gives a uniform finite depth
   at which the filtration stabilizes. For finite carriers, the quotient
   geometry is discrete with a computable separation scale.
4. Representation comparison. Different observer families induce
   different pseudometrics. A refinement of observers should contract
   distances; a coarsening should expand them. The exact order and
   non-expansiveness laws are next targets.
5. Quantitative semantics. Replace exact equality by a metric or
   pseudometric on outputs. This could yield a quantitative observer
   geometry for approximate emulation, noisy sensors, and numerical
   computation.

## Deliberate limits

The current theorem does not yet establish:

- existence of a least distinguishing length as a Lean-valued function;
- the real-valued pseudometric theorem;
- completeness, compactness, separability, or continuity results;
- an efficient algorithm for infinite state or action spaces;
- a claim of mathematical novelty relative to the existing literature.

Those are explicit next proof obligations. The current branch first certifies
the finite-threshold geometry from which such constructions can be built.
