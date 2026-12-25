import VLMath.Core.DistinguishingWitness

/-!
# The Non-Archimedean Geometry of Observer Distinguishability

A finite action word is a probe. Two states are separated by depth n when
some probe of length at most n produces different observer outputs.

The key structural result is a threshold ultrametric law: if x and z can be
separated by depth n, then either x and y or y and z can already be separated
by that same depth. Thus the hierarchy of finite observer kernels behaves
like the nested balls of a non-Archimedean geometry.

This module proves the filtration law and identifies its zero-separation
kernel with complete future-observer equivalence. A numerical metric
(real-valued distance, completion, or compactness theorem) is deliberately
left as a separate development.
-/

universe u v wIndex wAction

namespace VLMath

namespace RepresentationFamily

variable {S : Structure.{u}} {Index : Type wIndex}
variable (F : RepresentationFamily.{u, v, wIndex} S Index)

/-- Two states are distinguishable by an experiment of length at most depth. -/
def separatedWithin {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier → S.Carrier)
    (depth : Nat) (x y : S.Carrier) : Prop :=
  ∃ word index,
    word.length ≤ depth ∧
    (F.component index).encode (actionWordIterate step word x) ≠
      (F.component index).encode (actionWordIterate step word y)

/-- Finite separation is exactly failure of bounded-horizon indistinguishability. -/
theorem separatedWithin_iff_not_bounded {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier → S.Carrier)
    (depth : Nat) (x y : S.Carrier) :
    F.separatedWithin step depth x y ↔
      ¬ (F.boundedActionFutureFamily step depth).indistinguishable x y := by
  constructor
  · rintro ⟨word, index, hLength, hDifferent⟩ hEquivalent
    exact hDifferent
      ((F.boundedActionFutureIndistinguishable_iff step depth x y).1
        hEquivalent word index hLength)
  · intro hNotEquivalent
    classical
    apply Classical.byContradiction
    intro hNoWitness
    apply hNotEquivalent
    apply (F.boundedActionFutureIndistinguishable_iff step depth x y).2
    intro word index hLength
    apply Classical.byContradiction
    intro hDifferent
    exact hNoWitness ⟨word, index, hLength, hDifferent⟩

/-- Increasing the allowed experiment depth preserves every existing separation. -/
theorem separatedWithin_mono {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier → S.Carrier)
    {small large : Nat} (hDepth : small ≤ large)
    {x y : S.Carrier}
    (h : F.separatedWithin step small x y) :
    F.separatedWithin step large x y := by
  rcases h with ⟨word, index, hLength, hDifferent⟩
  exact ⟨word, index, le_trans hLength hDepth, hDifferent⟩

/-- Separation is symmetric: the same experiment distinguishes in either direction. -/
theorem separatedWithin_symm {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier → S.Carrier)
    (depth : Nat) {x y : S.Carrier}
    (h : F.separatedWithin step depth x y) :
    F.separatedWithin step depth y x := by
  rcases h with ⟨word, index, hLength, hDifferent⟩
  exact ⟨word, index, hLength, fun hEqual => hDifferent hEqual.symm⟩

/--
Threshold ultrametric law (strong triangle inequality).

If x and z are separated by some experiment no deeper than depth, then
at least one of x/y or y/z is separated at that same depth. In the associated
first-separation scale 2^(-depth), this is precisely the non-Archimedean
triangle principle: a pair cannot become distinguishable at a scale finer
than both links through an intermediate state.
-/
theorem separatedWithin_ultrametric_triangle {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier → S.Carrier)
    (depth : Nat) (x y z : S.Carrier)
    (hXZ : F.separatedWithin step depth x z) :
    F.separatedWithin step depth x y ∨
      F.separatedWithin step depth y z := by
  rcases hXZ with ⟨word, index, hLength, hXZDifferent⟩
  by_cases hXY :
      (F.component index).encode (actionWordIterate step word x) =
        (F.component index).encode (actionWordIterate step word y)
  · right
    refine ⟨word, index, hLength, ?_⟩
    intro hYZ
    exact hXZDifferent (hXY.trans hYZ)
  · left
    exact ⟨word, index, hLength, hXY⟩

/--
No finite experiment separates x and y iff they are equivalent under the
complete action-future observer family. This identifies the zero-distance
kernel of the induced non-Archimedean separation geometry.
-/
theorem never_separated_iff_actionFutureEquivalent {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier → S.Carrier)
    (x y : S.Carrier) :
    (∀ depth, ¬ F.separatedWithin step depth x y) ↔
      (F.actionFutureFamily step).indistinguishable x y := by
  constructor
  · intro hNever
    apply (F.actionFuture_iff_all_bounded step x y).2
    intro depth
    have hNotNot :
        ¬¬ (F.boundedActionFutureFamily step depth).indistinguishable x y := by
      intro hNot
      exact hNever depth
        ((F.separatedWithin_iff_not_bounded step depth x y).2 hNot)
    exact Classical.not_not.mp hNotNot
  · intro hEquivalent depth hSeparated
    exact (F.separatedWithin_iff_not_bounded step depth x y).1 hSeparated
      ((F.actionFuture_iff_all_bounded step x y).1 hEquivalent depth)

end RepresentationFamily

end VLMath
