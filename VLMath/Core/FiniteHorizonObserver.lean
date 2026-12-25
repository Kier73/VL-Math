import VLMath.Core.FutureObserver

universe u v wIndex wAction

namespace VLMath

namespace RepresentationFamily

variable {S : Structure.{u}} {Index : Type wIndex}
variable (F : RepresentationFamily.{u, v, wIndex} S Index)

/--
A finite-horizon action-future family retains the original observer
coordinates after every action word whose length is at most the horizon.
The horizon bounds observation depth, not the number of available actions.
-/
def boundedActionFutureFamily {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier) (depth : Nat) :
    RepresentationFamily.{u, v, max wAction wIndex} S
      { pair : List Label × Index // pair.1.length ≤ depth } where
  component := fun boundedPair =>
    { Code := (F.component boundedPair.1.2).Code
      encode := fun source =>
        (F.component boundedPair.1.2).encode
          (actionWordIterate step boundedPair.1.1 source) }

/--
The bounded future kernel is exactly agreement on every original observer
after every action word up to the selected finite depth.
-/
theorem boundedActionFutureIndistinguishable_iff
    {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier)
    (depth : Nat) (x y : S.Carrier) :
    (F.boundedActionFutureFamily step depth).indistinguishable x y ↔
      ∀ word index, word.length ≤ depth →
        (F.component index).encode (actionWordIterate step word x) =
          (F.component index).encode (actionWordIterate step word y) := by
  constructor
  · intro h word index hdepth
    exact h ⟨(word, index), hdepth⟩
  · intro h boundedPair
    exact h boundedPair.1.1 boundedPair.1.2 boundedPair.2

/--
Increasing the observation horizon can only refine the induced
indistinguishability relation.
-/
theorem boundedActionFuture_monotone
    {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier)
    {small large : Nat} (hDepth : small ≤ large)
    {x y : S.Carrier}
    (h : (F.boundedActionFutureFamily step large).indistinguishable x y) :
    (F.boundedActionFutureFamily step small).indistinguishable x y := by
  apply (F.boundedActionFutureIndistinguishable_iff step small x y).2
  intro word index hLength
  exact (F.boundedActionFutureIndistinguishable_iff step large x y).1 h
    word index (Nat.le_trans hLength hDepth)

/--
The complete action-future relation is the intersection of all finite
horizons. Every finite word appears once the horizon reaches its length.
-/
theorem actionFuture_iff_all_bounded
    {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier)
    (x y : S.Carrier) :
    (F.actionFutureFamily step).indistinguishable x y ↔
      ∀ depth,
        (F.boundedActionFutureFamily step depth).indistinguishable x y := by
  constructor
  · intro h depth
    apply (F.boundedActionFutureIndistinguishable_iff step depth x y).2
    intro word index hLength
    exact (F.actionFutureIndistinguishable_iff step x y).1 h word index
  · intro h
    apply (F.actionFutureIndistinguishable_iff step x y).2
    intro word index
    exact (F.boundedActionFutureIndistinguishable_iff step word.length x y).1
      (h word.length) word index (Nat.le_refl _)

end RepresentationFamily
end VLMath
