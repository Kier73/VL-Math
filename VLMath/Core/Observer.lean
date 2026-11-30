import VLMath.Core.Representation

universe u v w

namespace VLMath

/--
An observer of a representation. It maps representation codes to values
in an observer-specific view. The observation map is not assumed to be
injective: observers may collapse distinctions that the representation
itself retains.
-/
structure Observer {S : Structure.{u}} (R : Representation S) where
  View : Type w
  observe : R.Code → View

namespace Observer

variable {S : Structure.{u}}
variable {R : Representation S}
variable (O : Observer R)

/-- The view produced by an observer for an underlying object. -/
def view (x : S.Carrier) : O.View :=
  O.observe (R.encode x)

/-- Two source objects are indistinguishable to this observer. -/
def indistinguishable (x y : S.Carrier) : Prop :=
  O.view x = O.view y

/-- The observer separates codes when its observation map is injective. -/
def separatesCodes : Prop :=
  Function.Injective O.observe

/--
Equal representation codes necessarily produce equal observer views.
An observer cannot recover a distinction already erased by the encoding.
-/
theorem indistinguishable_of_equal_codes
    {x y : S.Carrier} (hCode : R.encode x = R.encode y) :
    O.indistinguishable x y := by
  exact congrArg O.observe hCode

/--
When the observer's map is injective, equality of views is equivalent to
equality of the representation codes.
-/
theorem same_view_iff_same_code
    (hSeparates : O.separatesCodes)
    {x y : S.Carrier} :
    O.indistinguishable x y ↔ R.encode x = R.encode y := by
  constructor
  · intro hView
    exact hSeparates hView
  · intro hCode
    exact congrArg O.observe hCode

end Observer
end VLMath
