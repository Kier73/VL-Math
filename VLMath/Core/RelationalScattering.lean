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


/-- Iterate a transition map by composing one additional stage on the left. -/
def iterateMap {α : Type*} (f : α → α) : Nat → α → α
  | 0 => id
  | n + 1 => f ∘ iterateMap f n

/-- Relabel a Ground by an equivalence, transporting a transition map. -/
def conjugate {α β : Type*} (e : α ≃ β) (f : α → α) : β → β :=
  fun y => e (f (e.symm y))

theorem conjugate_iterate {α β : Type*} (e : α ≃ β) (f : α → α) (n : Nat) :
    iterateMap (conjugate e f) n =
      fun y => e (iterateMap f n (e.symm y)) := by
  induction n with
  | zero =>
      funext y
      simp [iterateMap]
  | succ n ih =>
      funext y
      simp [iterateMap, conjugate, ih]

/-- The states fixed after n transitions, as a finite subtype when α is finite. -/
def fixedPoints {α : Type*} (f : α → α) (n : Nat) :=
  {x : α // iterateMap f n x = x}

/-- Conjugate Grounds have equivalent fixed-point sets at every horizon. -/
def conjugateFixedPoints {α β : Type*} (e : α ≃ β) (f : α → α) (n : Nat) :
    fixedPoints f n ≃ fixedPoints (conjugate e f) n where
  toFun x := by
    refine ⟨e x.1, ?_⟩
    change iterateMap (conjugate e f) n (e x.1) = e x.1
    rw [conjugate_iterate]
    simp [x.2]
  invFun y := by
    refine ⟨e.symm y.1, ?_⟩
    change iterateMap f n (e.symm y.1) = e.symm y.1
    have hy : e (iterateMap f n (e.symm y.1)) = e (e.symm y.1) := by
      simpa [conjugate_iterate] using y.2
    exact e.injective hy
  left_inv := by
    intro x
    apply Subtype.ext
    simp
  right_inv := by
    intro y
    apply Subtype.ext
    simp

/-- Exact fixed-point counts, hence functional-graph trace moments, are invariant under state relabeling. -/
theorem fixedPointCount_conjugate {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : α → α) (n : Nat)
    [Fintype (fixedPoints f n)] [Fintype (fixedPoints (conjugate e f) n)] :
    Fintype.card (fixedPoints f n) =
      Fintype.card (fixedPoints (conjugate e f) n) := by
  exact Fintype.card_congr (conjugateFixedPoints e f n)


namespace VLMath.RelationalObservation

variable {α β γ : Type*}

/-- Joint observation retains both observer symbols for each Ground state. -/
def jointObservation (left : α → β) (right : α → γ) : α → β × γ :=
  fun x => (left x, right x)

/-- A distinction made by either observer survives the joint observation. -/
theorem joint_distinguishes_left
    (left : α → β) (right : α → γ) {x y : α}
    (h : left x ≠ left y) :
    jointObservation left right x ≠ jointObservation left right y := by
  intro pair_eq
  exact h (congrArg Prod.fst pair_eq)

/-- Joint observation is injective exactly when the two observers jointly
    separate every pair of distinct Ground states. -/
theorem joint_injective_iff
    (left : α → β) (right : α → γ) :
    Function.Injective (jointObservation left right) ↔
      ∀ x y, left x = left y → right x = right y → x = y := by
  constructor
  · intro h x y hleft hright
    apply h
    simp [jointObservation, hleft, hright]
  · intro h x y hpair
    apply h x y
    · exact congrArg Prod.fst hpair
    · exact congrArg Prod.snd hpair

/-- If one observer already identifies every state, adding another observer
    cannot destroy that injectivity. -/
theorem joint_injective_of_left
    (left : α → β) (right : α → γ)
    (hleft : Function.Injective left) :
    Function.Injective (jointObservation left right) := by
  intro x y hpair
  apply hleft
  exact congrArg Prod.fst hpair

/-- Symmetric injectivity result for the right observer. -/
theorem joint_injective_of_right
    (left : α → β) (right : α → γ)
    (hright : Function.Injective right) :
    Function.Injective (jointObservation left right) := by
  intro x y hpair
  apply hright
  exact congrArg Prod.snd hpair


/-- Symmetric form: a distinction made by the right observer survives the join. -/
theorem joint_distinguishes_right
    (left : α → β) (right : α → γ) {x y : α}
    (h : right x ≠ right y) :
    jointObservation left right x ≠ jointObservation left right y := by
  intro pair_eq
  exact h (congrArg Prod.snd pair_eq)

/-- If one observer factors through another, it contributes no new state
    distinctions: the joint map is injective exactly when the stronger
    observer is injective. -/
theorem joint_injective_iff_right_of_factor
    (left : α → β) (right : α → γ)
    (factor : ∃ g : γ → β, left = g ∘ right) :
    Function.Injective (jointObservation left right) ↔
      Function.Injective right := by
  rcases factor with ⟨g, hg⟩
  constructor
  · intro hj x y hright
    have hleft : left x = left y := by
      rw [hg]
      change g (right x) = g (right y)
      exact congrArg g hright
    apply hj
    exact Prod.ext hleft hright
  · intro hr x y hpair
    exact hr (congrArg Prod.snd hpair)


/-- First one-bit observer: the high bit of a two-bit state address. -/
def highBitObserver (x : Fin 4) : Fin 2 :=
  ⟨x.val / 2, by have hx := x.isLt; omega⟩

/-- Second one-bit observer: the low bit of a two-bit state address. -/
def lowBitObserver (x : Fin 4) : Fin 2 :=
  ⟨x.val % 2, by have hx := x.isLt; omega⟩

/-- Neither one-bit observer identifies all four states. -/
theorem highBitObserver_not_injective :
    ¬ Function.Injective highBitObserver := by
  intro h
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  apply h01
  apply h
  decide

theorem lowBitObserver_not_injective :
    ¬ Function.Injective lowBitObserver := by
  intro h
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  apply h02
  apply h
  decide

/-- Their joint observation recovers the complete two-bit state address. -/
theorem two_bit_joint_observation_injective :
    Function.Injective (jointObservation highBitObserver lowBitObserver) := by
  apply (joint_injective_iff highBitObserver lowBitObserver).2
  intro x y hhigh hlow
  apply Fin.ext
  have hhigh' : x.val / 2 = y.val / 2 := by
    simpa [highBitObserver] using congrArg Fin.val hhigh
  have hlow' : x.val % 2 = y.val % 2 := by
    simpa [lowBitObserver] using congrArg Fin.val hlow
  have hx := x.isLt
  have hy := y.isLt
  omega

end VLMath.RelationalObservation
