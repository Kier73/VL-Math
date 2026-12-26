# Profinite Completion of Future-Observer Spaces

**Status:** research programme / theorem targets. The finite-horizon and finite-stabilization results cited below are already present in VL-Math; the inverse-limit construction and its topological consequences are proposed for formalization here. No new theorem is claimed by this note.

## 1. Motivation

VL-Math already constructs the bounded action-future family, its indistinguishability kernel, and the complete action-future quotient. It also proves that, on a finite source carrier, the bounded filtration stabilizes by the Moore bound.

The next question is what the same hierarchy means when the source carrier is infinite, while every finite observation layer remains finite.

The proposed answer is an inverse system of finite observer quotients. Its inverse limit is a compact space of coherent finite observations. The original observable state space embeds densely into this completion after quotienting by complete future indistinguishability.

This is a candidate mathematical foundation for representing unbounded systems through progressively refined finite observations.

## 2. Existing ingredients

Let:
- S be a source structure with carrier X;
- A be a finite action alphabet;
- F be a finite indexed family of observers;
- every component code type of F be finite.

For each n in Nat, let K_n be the bounded action-future indistinguishability relation:

    x K_n y iff
      for every action word w with length at most n,
      and every observer coordinate i,
      F_i(run(w,x)) = F_i(run(w,y)).

The existing development establishes:
1. Each K_n is an equivalence relation.
2. K_(n+1) is contained in K_n: increasing the horizon refines the partition.
3. The intersection of all K_n is complete future-observer equivalence.
4. On finite carriers, the filtration stabilizes by the state-count-minus-one bound.

Relevant modules:
- VLMath/Core/FiniteHorizonObserver.lean
- VLMath/Core/ObserverUltrametric.lean
- VLMath/Core/FiniteStabilization.lean
- VLMath/Core/FutureObserver.lean

## 3. Finite quotient system

Define Q_n := X / K_n.

Since K_(n+1) is contained in K_n, there is a canonical surjection:

    p_n : Q_(n+1) -> Q_n
    [x]_(n+1) |-> [x]_n.

The map is well-defined because equivalence at depth n+1 implies equivalence at depth n. It is surjective because every class [x]_n is the image of [x]_(n+1).

### Finite-level proposition

Under the assumptions that:
- A is finite;
- the observer index type I is finite;
- every component code type is finite;

the set of bounded probes of depth at most n is finite, and the joint observation code at horizon n is finite. Therefore Q_n is finite, even if X is infinite.

A formal proof can use the finite product representation of the bounded family and the existing injective encoding of its source quotient into that product code.

## 4. The inverse limit

Define the coherent observation space:

    Q_hat := inverse_limit Q_n
           = { (q_n)_n in product_n Q_n :
               p_n(q_(n+1)) = q_n for every n }.

Each source state induces a coherent sequence:

    eta : X -> Q_hat
    eta(x) = ([x]_n)_n.

### Theorem target A — kernel identification

    eta(x) = eta(y)
      iff for every n, x K_n y
      iff x ~future y.

The first equivalence follows coordinatewise. The second is the existing all-finite-horizons characterization.

Consequently, eta factors through an injective map:

    eta_bar : X / ~future -> Q_hat.

This says that the inverse limit loses exactly the distinctions that no finite future experiment can ever expose.

### Theorem target B — density

Equip every finite Q_n with the discrete topology and Q_hat with the inverse-limit topology.

Then eta_bar has dense image.

Reason: a basic nonempty cylinder is specified by finitely many coordinates. Coherence and the linear ordering of horizons reduce those constraints to the largest specified horizon n. A representative x in that quotient class has eta(x) in the cylinder and agrees with its prescribed coordinates.

### Theorem target C — compactness and separation

Each Q_n is finite discrete, hence compact Hausdorff. The product of the Q_n is compact Hausdorff, and the coherence equations define a closed subset. Thus Q_hat is compact Hausdorff.

It is also totally disconnected, since its topology has a basis of clopen finite-coordinate cylinders.

If X is empty, the inverse limit is empty as well. For nonempty X, the canonical map supplies coherent points and the density argument applies directly.

## 5. Relation to the observer ultrametric

The existing finite-threshold theorem gives a pseudoultrametric on raw source states:

    d(x,y) = 2^(-delta(x,y)),

where delta(x,y) is the least depth at which some observation distinguishes x and y, and 2^(-infinity) is defined to be zero.

The zero-distance kernel is complete future-observer equivalence, so the induced distance on X / ~future is a genuine ultrametric.

The inverse-limit topology should coincide with this ultrametric topology. Establishing this equivalence is a key bridge theorem, not an assumption to leave implicit.

The resulting picture is:
- finite-depth observer classes are clopen balls;
- deeper horizons give finer scales;
- the inverse limit is the compact completion candidate;
- points added by completion are coherent observation profiles, not necessarily source states.

## 6. Dynamics as resolution-lowering maps

A single action need not induce a self-map Q_n -> Q_n, because predicting n future observation steps after taking an action requires n+1 steps of information beforehand.

But it does induce a map:

    T_(a,n) : Q_(n+1) -> Q_n
    [x]_(n+1) |-> [step(a,x)]_n.

Well-definedness follows from the bounded-horizon recurrence: if two states agree through depth n+1, their successors under action a agree through depth n.

These maps should be compatible with the quotient bonding maps. They therefore induce a continuous action on the inverse limit, with coordinate n computed from input coordinate n+1.

This is a resolution-lowering law: dynamics consume one unit of observation depth. It is a precise candidate for how computation can operate on a hierarchy of partial representations without pretending that any one finite layer contains the entire state.

## 7. Connection to Koopman and invariant closures

The nonlinear Koopman work in Navigable-Compute constructs finite-dimensional invariant feature closures for selected observers. The inverse-limit construction offers a complementary global perspective:

- Koopman closure: find a finite-dimensional invariant representation sufficient for a selected observer.
- Observer quotient: remove distinctions invisible to a declared family.
- Inverse limit: retain all distinctions exposed at every finite horizon.
- Completion: admit coherent limiting observation profiles that may not be represented by an original source state.

A useful research question is whether a family of finite Koopman grounds can be organized as a compatible subsystem of the quotient tower. The required compatibility is stronger than merely having each finite ground reproduce its own finite experiment: the inter-level maps must commute with both observer projection and action dynamics.

## 8. Formalization plan

1. Define the canonical quotient bonding map Q_(n+1) -> Q_n.
2. Prove its surjectivity and compatibility across three successive horizons.
3. Define the inverse-limit subtype of coherent quotient sequences.
4. Construct eta and prove its kernel is future equivalence.
5. Prove density using finite-coordinate cylinders.
6. Prove compactness and total disconnectedness under finite action, observer, and code assumptions.
7. Define the resolution-lowering action maps and prove their coherence.
8. Identify the inverse-limit topology with the topology induced by the observer ultrametric.
9. Investigate whether the resulting compactification is complete and whether its added points have useful operational interpretations.

## 9. Counterexamples and limits to test

- Infinite action alphabets: bounded probe sets need not be finite.
- Infinite observer index sets or infinite code types: finite quotients may fail.
- Incompatible or state-dependent action semantics: bonding/action squares may fail to commute.
- Non-deterministic transitions: action maps may need relational or powerdomain semantics.
- Approximate observers: equality kernels may need replacement by compatible error thresholds.
- Non-surjective observation maps: distinguish source quotient density from surjectivity onto the inverse limit.

No claim is made that every infinite system has a useful compact completion. The finite-layer hypotheses and compatibility conditions are part of the theorem, not implementation details.

## 10. Research significance

The construction would connect three previously separate VL-Math strands:
1. The observer's finite-depth geometry.
2. The algebra of invariant quotients and dynamics.
3. The possibility of constructing a coherent infinite representation from finite observations.

The central question becomes:

> Can an infinite mathematical or computational system be understood as the dense image of its observable behaviour inside a compact space of all coherent finite-resolution states?

This is the next target for definitions, counterexamples, Lean formalization, and independent review.


## 11. A metric on the inverse limit

The inverse limit admits its own canonical first-disagreement distance. For distinct coherent sequences q and r, let

    m(q,r) := least n such that q_n != r_n,
    d_hat(q,r) := 2^(-m(q,r)),

and set d_hat(q,q) = 0.

Coherence implies that once two coordinates differ, every later coordinate differs: equality at a later level would map to equality at the earlier level. Thus the least disagreement coordinate exists for every distinct pair.

The standard first-disagreement argument gives the ultrametric inequality:

    d_hat(q,s) <= max(d_hat(q,r), d_hat(r,s)).

For source states, the first coordinate at which eta(x) and eta(y) differ is exactly the least distinguishing horizon delta(x,y). Therefore:

    d_hat(eta_bar([x]), eta_bar([y])) = d(x,y).

This is the isometric-embedding target. Since the inverse limit is compact and metrizable under the finite-level assumptions, it is complete. Combined with density, it would establish that the inverse limit is the metric completion of the observable quotient, not merely a compactification candidate.

The proof must still be formalized in Lean, including the topology/metric compatibility and the isometry statement. The mathematical argument is elementary once the quotient tower and its inverse-limit topology are in place, but the formal interfaces should make the index conventions and zero-distance quotient explicit.


### Resolution-loss bound for actions

Let two inverse-limit profiles first disagree at coordinate m. Their input coordinates agree below m. Since output coordinate n is computed from input coordinate n+1, the two action images agree at every n with n+1 < m. Their first output disagreement is therefore no earlier than m-1.

For the first-disagreement ultrametric this yields:

    d_hat(T_a(q), T_a(r)) <= 2 * d_hat(q,r).

The bound also holds when m is 0 or 1, since the metric is bounded by 1. Thus every extended action is 2-Lipschitz. By composition, a word of length k is at most 2^k-Lipschitz.

This is a quantitative expression of the one-level resolution cost of an action. It should be formalized after the action maps and inverse-limit metric are defined. The bound is an upper bound, not a claim that every action realizes maximal resolution loss.
