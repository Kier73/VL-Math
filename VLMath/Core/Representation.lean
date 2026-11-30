import VLMath.Core.Structure

universe u v

namespace VLMath

/--
A representation of an underlying domain as a type of codes.

The encoding is not assumed to be injective: lossy representations are
mathematically meaningful and must remain available for study.
-/
structure Representation (S : Structure.{u}) where
  Code : Type v
  encode : S.Carrier → Code

namespace Representation

variable {S : Structure.{u}} (R : Representation S)

/-- A representation is faithful when distinct objects receive distinct codes. -/
def faithful : Prop :=
  Function.Injective R.encode

/--
A property of the underlying objects is represented when some predicate on
codes agrees with it on every encoded object.
-/
def represents (property : S.Carrier → Prop) : Prop :=
  ∃ codeProperty : R.Code → Prop,
    ∀ x, property x ↔ codeProperty (R.encode x)

/--
At the level of unrestricted propositions, injectivity is exactly the
condition under which every property of the source domain can be expressed
as a property of representation codes.
-/
theorem faithful_iff_every_property_is_representable :
    R.faithful ↔ ∀ property : S.Carrier → Prop, R.represents property := by
  constructor
  · intro h property
    refine ⟨fun c => ∃ x, R.encode x = c ∧ property x, ?_⟩
    intro x
    constructor
    · intro hx
      exact ⟨x, rfl, hx⟩
    · rintro ⟨y, hCode, hProperty⟩
      have hyx : y = x := h hCode
      subst y
      exact hProperty
  · intro h x y hCode
    obtain ⟨Q, hQ⟩ := h (fun z => z = x)
    have hxQ : Q (R.encode x) := (hQ x).1 rfl
    have hyQ : Q (R.encode y) := by
      rw [← hCode]
      exact hxQ
    exact ((hQ y).2 hyQ).symm

/--
A representation is non-faithful exactly when at least one source property
cannot be represented by any predicate on its codes.
-/
theorem nonfaithful_iff_not_every_property_is_representable :
    ¬ R.faithful ↔
      ¬ ∀ property : S.Carrier → Prop, R.represents property := by
  constructor
  · intro hNotFaithful hAll
    exact hNotFaithful
      ((faithful_iff_every_property_is_representable R).mpr hAll)
  · intro hNotAll hFaithful
    exact hNotAll
      ((faithful_iff_every_property_is_representable R).mp hFaithful)

end Representation
end VLMath
