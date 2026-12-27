# Frontier mathematics synthesis programme

**Status:** active research programme; initial cross-source synthesis recorded 2026-12-25.

## Purpose

Use the Virtual Layer as a mathematical environment for extracting, recombining,
re-expressing, and extending ideas from frontier mathematical research. The
programme is not a paper-import pipeline. It is a disciplined process for
turning source results into structural questions, new definitions, conjectures,
counterexamples, executable experiments, and kernel-checked theorems.

The central research question is:

> Can changing the representation, observer, or computational coordinates of
> a mathematical problem expose useful structure that is difficult to see in
> its original formulation?

A source theorem is never upgraded in status merely by being translated into
VL-MATH. Each result retains its original attribution, assumptions, scope,
formalization status, and known deviations.

## Source reservoirs and provenance

### OpenAI mathematical manuscript collection

- Local fork: https://github.com/Kier73/math
- Upstream: https://github.com/openai/math
- Inspected upstream/fork head: 25d68c071b4859f800ddbe07a3d51f37830104d2
- Latest inspected research addition: December 19, 2026, family 386.
- Catalogue at inspected revision: 756 manuscripts in 381 families.
- Repository README describes the manuscripts as raw research data at varying
  verification stages; approximately 42% of top-line results are formalized.

The December 19 family concerns the Birch–Swinnerton-Dyer rank conjecture for
elliptic curves over Q, finiteness of Tate–Shafarevich groups, an elliptic
Riemann-hypothesis statement, and the Tate conjecture for divisors in positive
characteristic. The associated formalization note is
[lean/docs/386.md](https://github.com/Kier73/math/blob/main/lean/docs/386.md).

Important scope distinctions from that note:

- The rank equality for elliptic curves over Q is formalized.
- The higher-symmetric-power extension of the elliptic Riemann hypothesis is
  outside the stated Lean scope.
- The function-field BSD formalization is stated for its documented setting.
- The Tate-divisor formalization covers smooth projective schemes of dimension
  at most two over finite fields, not the full arbitrary-dimensional statement
  in the accompanying manuscript.

The comparator Challenge files intentionally contain placeholders; the
corresponding Solution developments and comparator configuration are the
objects to inspect when assessing formal proof coverage. Manuscript claims,
formal statements, and comparator-verified proofs must be tracked separately.

Primary references:
- https://github.com/openai/math/commit/da599f2cecbc41da346df8a6f7af76ef37f27771
- https://github.com/Kier73/math/blob/main/lean/OAI/NumberTheory/BSD/WeakBSD.lean
- https://github.com/Kier73/math/blob/main/lean/docs/386.md

### Anthropic formal-math collection

- Local fork: https://github.com/Kier73/formal-math
- Upstream: https://github.com/anthropics/formal-math
- Inspected fork/upstream head: 6bb031d7ecd6f25331359cd20e5d4333f389da9b
- Fork and upstream were identical at inspection.

Two especially relevant areas:

1. The invariant-subspace result on l²: a bounded operator is constructed
   with no non-trivial closed invariant subspaces. The Lean development
   separates the statement, construction, limit argument, and final theorem.
   Its DEVIATIONS.md records where the formal proof route differs from the
   paper. This is a rich source for studying invariant subspaces, operator
   dynamics, and the difference between an invariant object and an observer's
   restricted view.
2. Four lattice papers, with 132 main statements and 190 further statements
   checked by the comparator. The repository documents weaker or omitted
   statements and distinguishes the challenge statements from their solutions.

Primary references:
- https://github.com/anthropics/formal-math/commit/9d13dac5bac6f5906b044da4b0d7fb114271117b
- https://github.com/Kier73/formal-math/tree/main/isp-hilbert-spaces
- https://github.com/Kier73/formal-math/tree/main/lattices

### Google DeepMind Formal Papers

- Local fork: https://github.com/Kier73/formal-papers
- Upstream: https://github.com/google-deepmind/formal-papers
- Inspected local fork head: 6fbdced1be1cb1154052f19f5ca64052e32dc819
- Upstream comparison at inspection: 54 commits ahead, zero commits behind.

The upstream additions from December 20–24 include results and proof
developments in probabilistic combinatorics, additive combinatorics, analytic
number theory, Ramsey theory, dynamical systems, game semantics, and Lean
proof engineering. Examples include:
- Positive-density coloring sumsets by refinement.
- Asymptotic Steiner triple existence without a large intermediate theorem.
- A fixed-prime eventual Korobov bound by folding.
- Strong bisimulation game fixed-point characterization derived through
  complement determinacy.
- Removal of unnecessary axioms and duplicated proof dependencies.

The local fork has not yet received these 54 commits. Do not treat it as a
current mirror of upstream. Selective mathematical extraction is independent
of the separate task of updating the fork and migrating its Lean toolchain.

Primary references:
- https://github.com/google-deepmind/formal-papers/compare/main...google-deepmind:main
- https://github.com/google-deepmind/formal-papers/commit/6871b7e393f549f692ab6213a82c26224b7cd876
- https://github.com/google-deepmind/formal-papers/commit/b56612b24d2b854722a4a5e19dff015e638221a0
- https://github.com/google-deepmind/formal-papers/commit/bbd1c3399bbe92fab9f7b7da9e0548a7ed79d273

## First synthesis: game semantics, bisimulation, and future observers

### Source structure

DeepMind's PaperLib/Logic/Bisimulation/StrongGame.lean relates
Spoiler/Duplicator winning regions to apartness and strong bisimilarity. Its
December 24 proof refactor derives a Duplicator greatest-fixed-point
characterization using complement determinacy and the existing
Spoiler/apartness correspondence.

### VL-MATH structure

VL-MATH already defines an evidence-carrying OperationalLTS with:
- Four-valued evidence guards.
- Distinct refusal reasons (refutation, neither, conflict).
- Fail-closed execution.
- Finite action-word execution.
- Future-observational equivalence.

It also has observer refinement, observer quotient, and future-observer
foundations.

### New formal bridge

VLMath/Core/OperationalBisimulation.lean defines an
outcome-sensitive bisimulation for the evidence-carrying LTS. Related states
must have equal current observations; accepted steps must lead to related
successors; refused steps must have exactly matching refusal reasons.

The initial theorem proves:

> Outcome-sensitive operational bisimulation implies equality of every
> finite-horizon future observation.

This is deliberately a one-way soundness result. It does not assert that
future-observational equivalence implies outcome-sensitive bisimulation.
The fail-closed projection can hide refusal distinctions, so the stronger
relation preserves them explicitly.

This is a first translation of a DeepMind proof idea into the Virtual Layer's
operational semantics, not a claim that the source theorem has been imported
or that the full game/fixed-point theory has been reproduced.

### Follow-on questions

1. Characterize the greatest outcome-sensitive bisimulation as a greatest
   fixed point of a monotone operator.
2. Relate its complement to an evidence-carrying notion of apartness.
3. Establish finite-depth approximants and conditions under which finite
   branching or finite state spaces yield bounded witnesses.
4. Compare the resulting quotient with VL-MATH's observer information
   quotient. Determine when operational bisimulation classes refine or
   coincide with future-observer classes.
5. Add explicit counterexamples showing why forgetting refusal reasons is
   unsound for evidence-sensitive equivalence.

## Further cross-source research hypotheses

These are research prompts, not established theorems.

### Invariant subspaces and observer subspaces

The Anthropic l² construction provides a substantial operator-theoretic
example in which non-trivial closed invariant subspaces do not exist.
VL-MATH has affine observer subspaces and observer quotients.

Investigate the distinction between:
- An operator-invariant subspace of the underlying state space.
- A subspace induced by an observer's accessible distinctions.
- A quotient that preserves the action of an operator.
- A representation that is sufficient for a task without being invariant.

The target is a precise criterion for when an observer quotient descends
through a linear or bounded operator, and when a changing observer requires
a transported or time-varying representation.

### Arithmetic local-to-global structure and observer families

The OpenAI BSD/Tate material repeatedly relates local factors, global
objects, cohomological realizations, cycle maps, and obstructions.

Investigate whether the Virtual Layer's observer-family and sheaf machinery
can provide a useful language for:
- Local mathematical observations and compatibility maps.
- Reconstruction of global objects from compatible local data.
- Obstruction classes measuring failure of global realization.
- Distinguishing a failure of local evidence from a genuine global
  representational obstruction.

Any such translation must preserve the precise arithmetic hypotheses and
cannot replace the original number-theoretic proof.

### Symmetry breaking, quotient representations, and refinement

DeepMind's Ramsey, sumset, coloring, and refinement developments can be
compared with VL-MATH's observer quotient and the Virtual Layer's symmetry
breaking work.

Investigate when quotienting by a symmetry group preserves satisfiability,
when a canonical representative can be chosen, and when refinement exposes
structure that is invisible in the original coloring or encoding.

## Research protocol

Every candidate follows this sequence:

1. Source audit: identify exact paper, revision, theorem, assumptions,
   proof artifacts, attribution, and formalization status.
2. Structural extraction: identify objects, morphisms, invariants, observers,
   obstructions, fixed points, and proof dependencies.
3. Representation alternatives: construct at least one faithful
   translation and, where possible, a distinct alternative formulation.
4. Composition search: identify shared structures across papers and
   formulate the exact compatibility conditions required to combine them.
5. Counterexample search: test boundary cases and deliberately attempt to
   break the proposed generalization.
6. Formalization: implement definitions and prove the strongest justified
   lemmas in Lean.
7. Independent verification: build with pinned dependencies, inspect
   theorem axioms, and distinguish the formal statement from its intended
   mathematical interpretation.
8. Research logging: preserve rejected conjectures, proof deviations,
   source hashes, experiment outputs, and remaining questions.

### Result status vocabulary

- Source result: claim made by the cited paper or repository.
- Source formalization: theorem actually represented in the source Lean
  development.
- VL translation: a faithful re-expression, not yet a new result.
- Conjecture: a precise unproved claim.
- Experimental evidence: finite computation, examples, or simulation.
- Verified lemma/theorem: kernel-checked in this repository.
- New mathematical result: a result whose novelty and relation to prior
  work have been reviewed; Lean verification alone does not establish
  novelty.

## Immediate next steps

- Compile and refine the operational-bisimulation bridge.
- Develop the greatest-fixed-point operator and finite-depth approximants.
- Inspect the Anthropic invariant-subspace proof deviations and connect its
  operator construction to observer-subspace theory.
- Select one arithmetic local-to-global question from the OpenAI BSD/Tate
  family for a careful structural audit.
- Produce a controlled update plan for the 54-commit DeepMind fork gap,
  keeping the Lean 4.37 migration separate from VL-MATH's Lean 4.36 work.


## Second synthesis: finite-horizon observer approximants

The existing FutureObserver development already constructs the complete
action-future family, indexed by every finite action word and every original
observer coordinate. It also proves that this full future kernel is the
greatest action-stable subrelation of the present observation kernel.

The new module `VLMath/Core/FiniteHorizonObserver.lean` adds the missing
finite-depth presentation:

- A bounded action-future family retains observations after all action words
  of length at most a chosen natural-number horizon.
- Its indistinguishability relation is characterized exactly by agreement
  over those bounded words.
- Increasing the horizon can only refine indistinguishability.
- The complete action-future relation is exactly the intersection of all
  finite-horizon relations: every finite word is covered at the horizon equal
  to its length.

This is a mathematical bridge between a global greatest-stable abstraction
and a sequence of finite observations. It does not yet assert finite
stabilization for arbitrary systems. Such a claim requires additional
hypotheses, for example a finite state space or a finite bound on relevant
distinguishing depth.

### Immediate consequences to investigate

1. **Bounded witness theorem.** Under finite branching and suitable
   assumptions, determine when failure of behavioural equivalence has a
   finite-depth witness.
2. **Finite stabilization.** For finite state systems, derive a computable
   horizon at which the descending sequence of equivalence relations
   stabilizes, with a bound in terms of state-space cardinality.
3. **Refinement algorithm.** Use a counterexample word to split an observer
   class, preserving the evidence and refusal labels that caused the split.
4. **Greatest-fixed-point correspondence.** Prove that the limit of finite
   approximants coincides with the greatest fixed point of the behavioural
   refinement operator under explicit assumptions.
5. **Operational completeness gap.** Compare ordinary future observations
   with outcome-sensitive operational bisimulation; identify exactly which
   additional observations are needed to retain refusal reasons.

The finite-horizon module is a VL translation and formal candidate until its
Lean build passes. The source FutureObserver theorems remain separately
attributed to the pre-existing VL-MATH development.


## Third synthesis: finite-horizon recurrence and greatest fixed point

The next formal layer makes the finite approximation process recursive rather
than merely extensional.

For a relation (R) on source states, define the one-step refinement operator
by

[
\Phi(R)(x,y) \iff
  F(x)=F(y) \;\land\;
  \forall a,\ R(\operatorname{step}(a,x),\operatorname{step}(a,y)).
]

Here (F(x)=F(y)) abbreviates agreement under every present observer
coordinate. The operator is monotone under pointwise inclusion of relations.

The new module `VLMath/Core/FutureRefinementOperator.lean` formalizes three
claims:

1. **Finite recurrence:** the horizon-((n+1)) relation is exactly
   `Φ` applied to the horizon-(n) relation. A pair survives one more
   horizon precisely when present observations agree and every one-step
   successor pair survives the preceding horizon.
2. **Fixed-point equation:** complete action-future indistinguishability is
   exactly a fixed point of `Φ`.
3. **Greatest property:** every fixed point of `Φ` is contained in the
   complete action-future relation. Together with the fixed-point equation,
   this identifies the complete future relation as the greatest fixed point,
   stated extensionally without depending on a particular complete-lattice
   implementation.

This is stronger than the earlier intersection theorem: it exposes the
recursive structure underlying the limit. It also provides a clean bridge to
partition-refinement algorithms and coinductive behavioural equivalence.

The result is a formal structural characterization, not yet a finite-state
complexity theorem. Finite stabilization, algorithmic complexity, and
outcome-sensitive refusal observations remain separate targets.


## Fourth synthesis: finite distinguishing experiments

The refinement sequence now has a constructive counterexample interface.
The module `VLMath/Core/DistinguishingWitness.lean` proves:

- If two states are not equivalent under the complete action-future family,
  there exists a finite action word and an observer coordinate that separate
  them.
- Failure at a bounded horizon has a witness whose word length is within that
  horizon.
- Every proposed witness is sound: its differing outputs refute complete
  future equivalence.
- A witness is exposed no later than the horizon equal to its word length.

This is logically elementary but operationally important. It converts
non-equivalence into a finite, replayable experiment. A future refinement
engine can return an explanation rather than only a Boolean answer:
`(action word, observer coordinate, left output, right output)`.

The theorem does not claim an efficient search procedure. When the action
alphabet or observer index is infinite, the existence proof need not provide
an executable enumeration. Finite-state/finite-action implementations and
complexity bounds remain separate work.


## Fifth synthesis: executable finite-state refinement

An independent standard-library Python reference implementation now accompanies
the formal existence theorems:

- `experiments/finite_observer_refinement.py` computes the stable partition
  of a finite, total, deterministic, action-labelled system.
- It also searches the finite product graph of state pairs for a shortest
  distinguishing action word.
- Each witness carries its observer coordinate and the two outputs, and can
  be replayed independently against the source system.
- `experiments/test_finite_observer_refinement.py` checks immediate and
  delayed distinctions, equivalent states, invalid inputs, the refinement
  round bound, and randomized systems.

For a system with (N) states, every strict refinement splits at least one
current equivalence class. Since there can be at most (N) classes, there
are at most (N-1) strict refinement rounds. The implementation asserts
this bound. The randomized regression test also checks that every pair's
partition status agrees with the independently searched witness status, and
that each returned witness replays correctly with length at most (N-1).

The algorithm assumes a finite action alphabet and finite observer vectors,
with deterministic total transitions. It does not yet handle partial
transitions or preserve OperationalLTS refusal reasons; those require an
outcome-aware signature and transition model. The Python implementation is
an executable reference, not a proof of asymptotic optimality.


## Sixth synthesis: finite stabilization (Moore bound)

Status: **verified lemma/theorem** (kernel-checked in Lean 4.36.0, 0 `sorry`,
axioms `[propext, Classical.choice, Quot.sound]`).

The module `VLMath/Core/FiniteStabilization.lean` resolves the finite-stabilization
target from the Second and Fifth syntheses:

- `boundedActionFuture_stable_after_step_eq` & `boundedActionFuture_eq_actionFuture_of_step_eq`:
  Once `≡_{d+1} ↔ ≡_d`, every larger horizon `d + k` agrees with `d`, and `≡_d`
  already coincides with the complete infinite-horizon `actionFutureFamily`.
- `horizonClassCount_lt_of_strict_refinement`:
  Every strict refinement strictly increases the finite partition class count.
- `finite_actionFuture_stabilizes_sharp` & `finite_actionFuture_stabilizes`:
  On any finite carrier `Fintype S.Carrier`, complete action-future equivalence
  stabilizes no later than horizon `|S| - κ(0) ≤ |S| - 1`.
- `exists_short_distinguishing_witness_finite`:
  Any two distinguishable states in a finite system of cardinality `|S|` admit a
  distinguishing action word of length at most `|S| - 1`.

This formally proves the strict-split bound previously asserted only dynamically
in `experiments/finite_observer_refinement.py` and `temp-main/tempsynth/finite_observer.py`.


## Seventh synthesis: outcome-sensitive bisimulation completeness & refusal counterexample

Status: **verified lemma/theorem** (kernel-checked in Lean 4.36.0, 0 `sorry`,
axioms `[propext]` / `[propext, Quot.sound]`).

The module `VLMath/Core/BisimulationCompleteness.lean` resolves Follow-on
Questions 1 and 5 from the First synthesis:

- `bisimOperator`, `bisimilar_fixedPoint_iff`, and `bisimilar_greatestFixedPoint`:
  Characterizes greatest outcome-sensitive bisimilarity `M.bisimilar` as the exact
  greatest fixed point of the monotone operator `M.bisimOperator`.
- `refusalCounterexampleLTS`, `refusalCounterexample_futureEquiv`, and
  `refusalCounterexample_not_bisimilar`:
  Constructs an explicit 2-state `OperationalLTS` whose two states share identical
  present observations and fail-closed self-loops (hence `futureEquiv`), yet fail
  with distinct refusal reasons (`.refuted` vs `.conflict`), proving that
  `futureEquiv` does NOT imply `bisimilar`.
- `outcomeLiftedFamily` & `bisimilar_iff_outcomeLifted_actionFuture`:
  Proves that augmenting the observer with per-action outcome tags
  (`none` = accepted, `some r` = refused with reason `r`) yields an exact
  bidirectional equivalence between outcome-sensitive bisimilarity and complete
  action-future equivalence under fail-closed `runStep`.


## Eighth synthesis: operator-quotient descent, Anthropic `l²` obstruction & Stage 30 computation soundness

Status: **verified lemma/theorem** (kernel-checked in Lean 4.36.0, 0 `sorry`).

1. **`VLMath/Core/OperatorQuotientDescent.lean`** (axioms `[propext, Classical.choice, Quot.sound]`):
   - `exists_descended_operator_iff_ker_invariant` & `descended_operator_unique`:
     A linear endomorphism `T : V →ₗ[R] V` descends uniquely through a surjective
     linear observer `O : V →ₗ[R] W` iff `ker(O)` is `T`-invariant.
   - `invariantSubspaceFree_observer_dichotomy`:
     Algebraic bridge to the Anthropic `isp-hilbert-spaces` invariant-subspace-free
     operator theme: if `T` admits no non-trivial `T`-invariant submodules, then
     every linear observer with `T`-invariant kernel is either injective (faithful)
     or identically zero (trivial).
   - `krylovKer_invariant_of_step_eq` & `krylovKer_greatest_invariant_sub_ker`:
     When the descending Krylov observer kernel chain stabilizes, it is `T`-invariant
     and equals the greatest `T`-invariant submodule contained in `ker(O)`.
2. **`VLMath/Core/Stage30ComputationSoundness.lean`** (axioms `[propext]` / `[propext, Quot.sound]`):
   - `rup_proof_unsat_sound`: Soundness of Reverse Unit Propagation (RUP) CNF
     refutations (`ValidRUPProof F P ∧ [] ∈ P → ¬Satisfiable F`), certifying the
     3-way Rust/Python/0-import-WASM RUP proof engine.
   - `q16_relu_bilinear_exact` & `q16_handwritten_automaton_readout_exact`:
     Exact zero-SGD ReLU bilinear conjunction identity
     `max 0 (Q·δ_{s,q} + Q·δ_{a,b} - Q) = Q·1[s=q ∧ a=b]` and full 2-layer readout
     exactness `q16ReadoutSum Q readout s a pairs = readout s a * Q`, certifying
     analytic zero-float `Q16Network` handwriting in `temp-main/tempsynth/handwrite_ai.py`.
   - `m_adic_affine_shortcut_sound`, `m_adic_residue_shift_sound`,
     `antihydra_counter_conservation`, and `modular_closed_invariant_non_halting`:
     Generalized `m`-adic piecewise-affine cylinder shortcut soundness, Antihydra
     counter conservation (`Δb = 2N - 3·odds`), and exact soundness of exhaustive
     modular closed-invariant non-halting certificates (`d ∣ M`), certifying
     Frontier F14 (`vl.busy_beaver_2adic`).

 
## Ninth synthesis: BSD arithmetic volumes, presentation transport, and local-global obstruction

Status: **active research programme; structural mapping recorded, no new BSD theorem claimed.**

The December 25, 2026 OpenAI Math release adds the strong BSD formula for elliptic curves over ℚ and a wider family of work on abelian varieties, synthetic arithmetic cohomology, periods, heights, regulators, L-functions, and Artin twists. The local source fork `Kier73/math` is synchronized with upstream commit `0364b3e06d1c3b91010358658966a9ae79491f15`.

The source's `lean/docs/387.md` records the formalization scope. For elliptic curves over ℚ, the Lean assembly in `OAI/NumberTheory/EllipticCurve/BSD/MinimalEquation.lean` constructs finite generation, torsion and Tate–Shafarevich finiteness, the height pairing and lattice, minimal equation and Tamagawa data, analytic continuation/rank, and the leading-coefficient identity. Its assembly explicitly transports arithmetic values across changes of Weierstrass equation and identifies the regulator determinant. The comparator challenge file is a separate specification; its placeholders must not be confused with the implementation proof.

The structural bridge into existing VL-MATH is unusually direct:

- **Presentation invariance:** `Representation` and `RepresentationTransformation` can model the underlying curve separately from its equation, basis, and coordinate presentation. Prove invariance of a composite expression only after supplying the actual transport laws for its factors.
- **Observer sufficiency:** `RepresentationFamily`, `ObserverQuotient`, and quotient dynamics provide the language for asking when partial analytic/arithmetic observations determine a target invariant. The source's higher-integer sampling and twist-cancellation example is a motivating test case, not a license to infer arbitrary L-functions from finite samples.
- **Local-global obstruction:** Tate–Shafarevich classes motivate a local-section/global-gluing model. First formalize finite abstract covers and obstruction witnesses; do not identify a toy obstruction with Sha without proving the bridge.
- **Typed measurement ledgers:** `LayerEnergyTranslation` may help model compositional transport of differently typed measurements. Arithmetic volume is not being identified with physical energy; normalization and units remain explicit.
- **Twist actions:** finite group actions on exact functions or formal series provide a safe first prototype for equivariant observation and cancellation.

The detailed staged plan, source links, candidate conjectures, and falsification obligations are in [BSD_STRUCTURAL_ADAPTATION.md](BSD_STRUCTURAL_ADAPTATION.md). The next formal work should begin with finite exact prototypes for presentation invariance, observer sufficiency, and twist cancellation, followed by a small local-to-global obstruction model. All source claims and formalization boundaries remain attributed and pinned.
