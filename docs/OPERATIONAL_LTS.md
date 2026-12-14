# Operational Evidence Labelled Transition Systems

## Motivation

`VLMath.Core.OperationalLogic` formalizes the four-valued evidence algebra
\[
E(p) = (s, r) \in \mathbb{B} \times \mathbb{B}
\]
and proves conservative extension of Boolean truth operations under the classical embedding
\(\iota(b) = (b, \neg b)\). `VLMath.Core.OperationalLTS` lifts that algebra from static truth values to **guarded state-machine execution**, connecting four-valued evidence, fail-closed refusal semantics, state invariants, and `VLMath.Core.FutureObserver` observational equivalence.

## Formal Objects

Given state carrier \(X\), action alphabet \(A\), and observation space \(O\):

- A `ClassicalLTS` carries an invariant \(I : X \to \mathrm{Prop}\), a Boolean guard \(g_c : A \to X \to \mathbb{B}\), a transition kernel \(\tau : A \to X \to X\), and an observer \(\mathrm{obs} : X \to O\).
- An `OperationalLTS` replaces the Boolean guard with a four-valued evidence guard \(g_e : A \to X \to \mathrm{Evidence}\) and returns an explicit `StepOutcome X`:
\[
\mathrm{step}_e(a, x) =
\begin{cases}
\mathrm{accepted}(\tau(a, x)) & \text{if } \mathrm{status}(g_e(a, x)) = \mathrm{supportOnly}, \\
\mathrm{refused}(\mathrm{refuted}) & \text{if } \mathrm{status}(g_e(a, x)) = \mathrm{refutationOnly}, \\
\mathrm{refused}(\mathrm{neither}) & \text{if } \mathrm{status}(g_e(a, x)) = \mathrm{neither}, \\
\mathrm{refused}(\mathrm{conflict}) & \text{if } \mathrm{status}(g_e(a, x)) = \mathrm{conflict}.
\end{cases}
\]
- Fail-closed execution \(\mathrm{runStep}(a, x)\) leaves \(x\) unchanged on any refusal and iterates over finite action words \(w \in A^*\) via \(\mathrm{runWord}(w, x)\).

## Key Verified Theorems (`VLMath/Core/OperationalLTS.lean`)

1. **Admission characterization (`step_eq_accepted_iff`):**
   \(\mathrm{step}_e(a, x) = \mathrm{accepted}(x') \iff \mathrm{legacyProjection}(g_e(a, x)) = \mathrm{true} \land x' = \tau(a, x)\).
2. **Distinct fail-closed refusals (`step_of_noEvidence`, `step_of_conflict`, `step_of_refutation`):**
   Absence of evidence, conflict, and classical refutation are preserved as distinct refusal reasons rather than collapsed.
3. **Invariant preservation (`step_preserves_invariant`, `runWord_preserves_invariant`, `execWord_preserves_invariant`):**
   Any invariant preserved by admissible transitions is preserved across arbitrary finite action words under both fail-closed and strict execution.
4. **Conservative execution extension (`embed_step_toOption`, `embed_runWord`, `embed_execWord_toOption`, `embed_observe_runWord`, `embed_futureEquiv_iff`):**
   Embedding a classical LTS via \(g_e(a, x) = \iota(g_c(a, x))\) reproduces identical step outcomes, word trajectories, observations, and all-future observational equivalence, and never emits `.neither` or `.conflict`.
5. **Multi-source conflict veto (`joinGuards_conflict_veto`, `joinGuards_refutation_blocks_acceptance`):**
   Joining an independent evidence guard via \(\sqcup_k\) guarantees that any refutation blocks acceptance, and support plus refutation produces `.conflict`.
6. **Future-observer bridge (`runWord_eq_actionWordIterate`, `futureEquiv_iff_actionFutureFamily`):**
   Fail-closed LTS observational equivalence coincides exactly with `RepresentationFamily.actionFutureFamily` from `VLMath.Core.FutureObserver`.
7. **Kleene \(\mathcal{K}_3\) + conflict factorization (`Evidence.toKleene3_collapses_nonclassical`, `Evidence.toKleene3WithConflict_injective`):**
   Proves that the projection \(\pi_{\mathcal{K}_3} : \mathrm{Evidence} \to \mathcal{K}_3\) collapses `noEvidence` and `conflict` to `kUnknown`, whereas the paired map \(\Phi(e) = (\pi_{\mathcal{K}_3}(e), \mathrm{isConflict}(e)) \in \mathcal{K}_3 \times \mathbb{B}\) is injective—recovering the full four-valued algebra when a three-valued runtime (`vl.triad.K3`/`SAVCE`) carries an explicit conflict/sheaf-\(H^1\) witness.

## Worked Example (`VLMath/Examples/OperationalLTS.lean`)

Instantiates `OperationalLTS` on `ResourceState` (`used ≤ capacity`), proving:
- exact agreement with `ResourceState.allocate`,
- preservation of `used ≤ capacity` over arbitrary finite allocation traces,
- observational equivalence with the classical allocator, and
- fail-closed `.conflict` refusal when an external sensor refutes an otherwise in-capacity allocation.
