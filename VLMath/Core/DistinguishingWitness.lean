import VLMath.Core.FiniteHorizonObserver

universe u v wIndex wAction

namespace VLMath

namespace RepresentationFamily

variable {S : Structure.{u}} {Index : Type wIndex}
variable (F : RepresentationFamily.{u, v, wIndex} S Index)

/--
Failure of complete future indistinguishability has a concrete finite
distinguishing experiment: an action word and an observer coordinate whose
outputs differ.
-/ 
theorem exists_future_distinguishing_witness {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier)
    (x y : S.Carrier)
    (h : ¬ (F.actionFutureFamily step).indistinguishable x y) :
    ∃ word index,
      (F.component index).encode (actionWordIterate step word x) ≠
        (F.component index).encode (actionWordIterate step word y) := by
  classical
  apply Classical.byContradiction
  intro hNoWitness
  apply h
  apply (F.actionFutureIndistinguishable_iff step x y).2
  intro word index
  by_cases hEqual :
      (F.component index).encode (actionWordIterate step word x) =
        (F.component index).encode (actionWordIterate step word y)
  · exact hEqual
  · exact False.elim (hNoWitness ⟨word, index, hEqual⟩)

/--
A finite horizon fails exactly when there is a distinguishing action word
whose length is within that horizon.
-/ 
theorem exists_bounded_distinguishing_witness {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier)
    (depth : Nat) (x y : S.Carrier)
    (h : ¬ (F.boundedActionFutureFamily step depth).indistinguishable x y) :
    ∃ word index,
      word.length ≤ depth ∧
      (F.component index).encode (actionWordIterate step word x) ≠
        (F.component index).encode (actionWordIterate step word y) := by
  classical
  apply Classical.byContradiction
  intro hNoWitness
  apply h
  apply (F.boundedActionFutureIndistinguishable_iff step depth x y).2
  intro word index hLength
  by_cases hEqual :
      (F.component index).encode (actionWordIterate step word x) =
        (F.component index).encode (actionWordIterate step word y)
  · exact hEqual
  · exact False.elim (hNoWitness ⟨word, index, hLength, hEqual⟩)

/--
Conversely, any finite distinguishing experiment certifies that the two
states are not equivalent under the complete future-observer family.
-/ 
theorem future_distinguishing_witness_sound {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier)
    (x y : S.Carrier)
    (word : List Label) (index : Index)
    (hDifferent :
      (F.component index).encode (actionWordIterate step word x) ≠
        (F.component index).encode (actionWordIterate step word y)) :
    ¬ (F.actionFutureFamily step).indistinguishable x y := by
  intro hEquivalent
  exact hDifferent
    ((F.actionFutureIndistinguishable_iff step x y).1 hEquivalent word index)

/--
The horizon equal to a witness word's length is sufficient to expose that
distinction. This connects witness production directly to bounded refinement.
-/ 
theorem distinguishing_witness_exposes_at_length {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier)
    (x y : S.Carrier)
    (word : List Label) (index : Index)
    (hDifferent :
      (F.component index).encode (actionWordIterate step word x) ≠
        (F.component index).encode (actionWordIterate step word y)) :
    ¬ (F.boundedActionFutureFamily step word.length).indistinguishable x y := by
  intro hEquivalent
  exact hDifferent
    ((F.boundedActionFutureIndistinguishable_iff step word.length x y).1
      hEquivalent word index (Nat.le_refl _))

end RepresentationFamily
end VLMath
