import VLMath.Core.Observer
import VLMath.Core.RepresentationTransformation

namespace VLMath.Examples

open VLMath

/-- A two-element domain used to exercise the core definitions. -/
def boolDomain : Structure where
  Carrier := Bool

/-- The identity representation retains the full Boolean distinction. -/
def identityBool : Representation boolDomain where
  Code := Bool
  encode := fun value => value

/-- The constant representation maps both objects to the same code. -/
def constantBool : Representation boolDomain where
  Code := Unit
  encode := fun _ => ()

/-- The identity representation is faithful. -/
theorem identityBool_is_faithful : identityBool.faithful := by
  intro x y h
  exact h

/-- The constant representation is not faithful. -/
theorem constantBool_is_not_faithful : ¬ constantBool.faithful := by
  intro h
  have impossible : true = false := h (by rfl)
  cases impossible

/-- The property that distinguishes the two Boolean values. -/
def isTrue (value : boolDomain.Carrier) : Prop :=
  value = true

/--
The constant representation cannot express the property that its source
value is true: its sole code is shared by both source values.
-/
theorem isTrue_not_representable_by_constant :
    ¬ constantBool.represents isTrue := by
  rintro ⟨Q, hQ⟩
  have hTrue : Q () := (hQ true).1 rfl
  have hFalse : false = true := (hQ false).2 hTrue
  cases hFalse

/--
This observer collapses the two distinct codes of the identity
representation into one view.
-/
def unitObserver : Observer identityBool where
  View := Unit
  observe := fun _ => ()

/-- The observer cannot distinguish the two Boolean objects. -/
theorem unitObserver_merges_values :
    unitObserver.indistinguishable true false := by
  rfl

/-- The underlying identity representation still distinguishes them. -/
theorem identityBool_retains_distinction :
    identityBool.encode true ≠ identityBool.encode false := by
  change true ≠ false
  decide

/-- A coherent transformation from the identity codes to the constant code. -/
def identityToConstant :
    RepresentationTransformation identityBool constantBool where
  mapCode := fun _ => ()
  preserves := by
    intro value
    rfl

end VLMath.Examples
