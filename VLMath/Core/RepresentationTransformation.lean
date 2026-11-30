import VLMath.Core.Representation

universe u v w

namespace VLMath

/--
A code-level transformation between two representations of the same
underlying domain. The preservation field states that encoding an object
after the change agrees with changing its original code.
-/
structure RepresentationTransformation
    {S : Structure.{u}}
    (source target : Representation S) where
  mapCode : source.Code → target.Code
  preserves : ∀ x, mapCode (source.encode x) = target.encode x

namespace RepresentationTransformation

variable {S : Structure.{u}}
variable {source target : Representation S}
variable (T : RepresentationTransformation source target)

/--
An injective, encoding-compatible change of codes preserves faithfulness.
This is a sufficient condition; the theorem does not claim it is necessary.
-/
theorem target_faithful_of_injective_map
    (hMap : Function.Injective T.mapCode)
    (hSource : source.faithful) :
    target.faithful := by
  intro x y hTarget
  apply hSource
  apply hMap
  calc
    T.mapCode (source.encode x) = target.encode x := T.preserves x
    _ = target.encode y := hTarget
    _ = T.mapCode (source.encode y) := (T.preserves y).symm

end RepresentationTransformation
end VLMath
