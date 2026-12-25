import VLMath.Core.OperationalLTS

universe u v w

/-!
# Operational bisimulation and future observers

A VL-MATH bridge inspired by the strong-bisimulation game and fixed-point
characterizations in Google DeepMind's Formal Papers library.

The relation below is deliberately outcome-sensitive: accepted transitions
must lead to related states, while refused transitions must preserve the
same refusal reason. This prevents the fail-closed execution projection from
silently identifying absence of evidence, refutation, and conflict.

The main theorem states that operational bisimilarity is sufficient for
future-observational equivalence. It does not claim the converse.
-/

namespace VLMath

namespace OperationalLTS

variable {State : Type u} {Action : Type v} {Obs : Type w}
variable (M : OperationalLTS State Action Obs)
variable (R : State → State → Prop)

/--
An outcome-sensitive bisimulation for an evidence-carrying operational LTS.

Related states have the same current observation. For every action, either
both steps are accepted and their successors remain related, or both are
refused for exactly the same reason.
-/
def IsBisimulation : Prop :=
  ∀ ⦃x y⦄, R x y →
    M.observe x = M.observe y ∧
    ∀ a, match M.step a x, M.step a y with
      | .accepted x', .accepted y' => R x' y'
      | .refused r, .refused r' => r = r'
      | _, _ => False

/--
One fail-closed operational step preserves any outcome-sensitive
bisimulation. In the accepted case this uses successor closure; in the
refused case both executions remain at their original states.
-/
theorem runStep_preserves_bisimulation
    (hBis : M.IsBisimulation R) {x y : State} (hxy : R x y) (a : Action) :
    R (M.runStep a x) (M.runStep a y) := by
  have hmatch := (hBis hxy).2 a
  cases hx : M.step a x with
  | accepted x' =>
    cases hy : M.step a y with
    | accepted y' =>
      have hnext : R x' y' := by
        simpa [hx, hy] using hmatch
      simpa [runStep, hx, hy] using hnext
    | refused r =>
      have hfalse : False := by
        simpa [hx, hy] using hmatch
      exact hfalse.elim
  | refused r =>
    cases hy : M.step a y with
    | accepted y' =>
      have hfalse : False := by
        simpa [hx, hy] using hmatch
      exact hfalse.elim
    | refused r' =>
      have _hsameReason : r = r' := by
        simpa [hx, hy] using hmatch
      simpa [runStep, hx, hy] using hxy

/--
Bisimulation is preserved by every finite action word under fail-closed
execution.
-/
theorem runWord_preserves_bisimulation
    (hBis : M.IsBisimulation R) (word : List Action) :
    ∀ {x y : State}, R x y →
      R (M.runWord word x) (M.runWord word y) := by
  induction word with
  | nil =>
    intro x y hxy
    exact hxy
  | cons a rest ih =>
    intro x y hxy
    apply ih
    exact M.runStep_preserves_bisimulation (R := R) hBis hxy a

/--
An outcome-sensitive operational bisimulation implies equality of every
finite-horizon future observation.

This is a soundness direction only: the theorem does not identify
observational equivalence with operational bisimulation.
-/
theorem bisimulation_implies_futureEquiv
    (hBis : M.IsBisimulation R) {x y : State} (hxy : R x y) :
    M.futureEquiv x y := by
  intro word
  exact (hBis (M.runWord_preserves_bisimulation (R := R) hBis word hxy)).1

end OperationalLTS

end VLMath
