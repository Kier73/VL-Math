import VLMath.Core.FiniteHorizonObserver

universe u v wIndex wAction

namespace VLMath

namespace RepresentationFamily

variable {S : Structure.{u}} {Index : Type wIndex}
variable (F : RepresentationFamily.{u, v, wIndex} S Index)

/--
The one-step refinement operator retains present observations and requires
the supplied relation to hold after every declared action.
-/
def actionRefinementOperator {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier)
    (relation : S.Carrier → S.Carrier → Prop) :
    S.Carrier → S.Carrier → Prop :=
  fun x y =>
    F.indistinguishable x y ∧
      ∀ label, relation (step label x) (step label y)

/-- The refinement operator is monotone under pointwise relation inclusion. -/
theorem actionRefinementOperator_monotone {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier)
    {R Q : S.Carrier → S.Carrier → Prop}
    (hRQ : ∀ x y, R x y → Q x y) :
    ∀ x y,
      F.actionRefinementOperator step R x y →
        F.actionRefinementOperator step Q x y := by
  intro x y hxy
  exact ⟨hxy.1, fun label => hRQ _ _ (hxy.2 label)⟩

/--
The successor horizon is exactly one application of the refinement
operator to the preceding horizon. This is the finite-depth recurrence:
observe now, then compare every one-step successor through the old horizon.
-/
theorem boundedActionFuture_succ_iff {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier)
    (depth : Nat) (x y : S.Carrier) :
    (F.boundedActionFutureFamily step (depth + 1)).indistinguishable x y ↔
      F.actionRefinementOperator step
        (fun a b =>
          (F.boundedActionFutureFamily step depth).indistinguishable a b)
        x y := by
  constructor
  · intro h
    constructor
    · intro index
      exact
        (F.boundedActionFutureIndistinguishable_iff step (depth + 1) x y).1
          h [] index (by simp)
    · intro label
      apply (F.boundedActionFutureIndistinguishable_iff step depth
        (step label x) (step label y)).2
      intro word index hLength
      have hWord :=
        (F.boundedActionFutureIndistinguishable_iff step (depth + 1) x y).1
          h (label :: word) index (by simpa using hLength)
      simpa [actionWordIterate] using hWord
  · rintro ⟨hPresent, hNext⟩
    apply (F.boundedActionFutureIndistinguishable_iff step (depth + 1) x y).2
    intro word index hLength
    cases word with
    | nil =>
        exact hPresent index
    | cons label rest =>
        have hRest : rest.length ≤ depth := by simpa using hLength
        have hTail :=
          (F.boundedActionFutureIndistinguishable_iff step depth
            (step label x) (step label y)).1 (hNext label) rest index hRest
        simpa [actionWordIterate] using hTail

/--
The complete action-future relation is a fixed point of the refinement
operator: two states agree on every future observation exactly when they
agree now and their successors agree on every future observation.
-/
theorem actionFuture_fixedPoint_iff {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier)
    (x y : S.Carrier) :
    (F.actionFutureFamily step).indistinguishable x y ↔
      F.actionRefinementOperator step
        (fun a b => (F.actionFutureFamily step).indistinguishable a b)
        x y := by
  constructor
  · intro h
    constructor
    · exact F.actionFuture_refines_present step h
    · intro label
      apply (F.actionFutureIndistinguishable_iff step
        (step label x) (step label y)).2
      intro word index
      exact (F.actionFutureIndistinguishable_iff step x y).1 h
        (label :: word) index
  · rintro ⟨hPresent, hNext⟩
    apply (F.actionFutureIndistinguishable_iff step x y).2
    intro word index
    cases word with
    | nil =>
        exact hPresent index
    | cons label rest =>
        have hTail :=
          (F.actionFutureIndistinguishable_iff step
            (step label x) (step label y)).1 (hNext label) rest index
        simpa [actionWordIterate] using hTail

/--
Greatest-fixed-point property, stated extensionally without requiring a
particular complete-lattice implementation: every fixed point of the
refinement operator is contained in the complete action-future relation.
Together with actionFuture_fixedPoint_iff, this characterizes that relation
as the greatest fixed point.
-/
theorem actionFuture_greatestFixedPoint {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier)
    (relation : S.Carrier → S.Carrier → Prop)
    (hFixed : ∀ x y,
      relation x y ↔
        F.actionRefinementOperator step relation x y)
    {x y : S.Carrier} (hxy : relation x y) :
    (F.actionFutureFamily step).indistinguishable x y := by
  apply F.action_stable_relation_subrelation_future step relation
  · intro a b hab
    exact ((hFixed a b).1 hab).1
  · intro label a b hab
    exact ((hFixed a b).1 hab).2 label
  · exact hxy

end RepresentationFamily
end VLMath
