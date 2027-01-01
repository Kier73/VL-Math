import Mathlib

/-!
# Relational Scattering: composition laws

This module formalizes the algebraic core of REL-SCATTER-001. A path stage is
an endomorphism of one Ground; ordered path composition is function composition.
The development deliberately separates these exact algebraic laws from any
claim that a measured physical channel realizes a particular function.
-/

namespace VLMath.RelationalScattering

variable {α : Type*}

def compose (f g : α → α) : α → α := g ∘ f

def identity : α → α := id

theorem compose_assoc (f g h : α → α) :
    compose (compose f g) h = compose f (compose g h) := by
  funext x
  rfl

theorem compose_identity_left (f : α → α) :
    compose identity f = f := by
  funext x
  rfl

theorem compose_identity_right (f : α → α) :
    compose f identity = f := by
  funext x
  rfl

theorem compose_injective
    (f g : α → α)
    (hf : Function.Injective f)
    (hg : Function.Injective g) :
    Function.Injective (compose f g) := by
  intro x y h
  apply hf
  apply hg
  exact h

theorem compose_bijective
    (f g : α → α)
    (hf : Function.Bijective f)
    (hg : Function.Bijective g) :
    Function.Bijective (compose f g) := by
  constructor
  · exact compose_injective f g hf.1 hg.1
  · intro z
    obtain ⟨y, hy⟩ := hg.2 z
    obtain ⟨x, hx⟩ := hf.2 y
    refine ⟨x, ?_⟩
    change g (f x) = z
    rw [hx, hy]

/-- A finite Ground with n distinguishable states. -/
abbrev FiniteGround (n : Nat) := Fin n

/-- A path stage over a finite Ground is a total state transformation. -/
abbrev FinitePath (n : Nat) := FiniteGround n → FiniteGround n

theorem finite_path_composition_assoc {n : Nat}
    (f g h : FinitePath n) :
    compose (compose f g) h = compose f (compose g h) :=
  compose_assoc f g h

theorem finite_path_identity_left {n : Nat} (f : FinitePath n) :
    compose identity f = f :=
  compose_identity_left f

theorem finite_path_identity_right {n : Nat} (f : FinitePath n) :
    compose f identity = f :=
  compose_identity_right f

end VLMath.RelationalScattering
