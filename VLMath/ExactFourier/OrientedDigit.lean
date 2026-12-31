import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

universe u v w x

open scoped Kronecker

namespace VLMath.ExactFourier

/--
An oriented factorization: a square matrix P factors through a smaller
intermediate type R, has unit diagonal, and has no pair of opposing
off-diagonal nonzeros. The factorization is the explicit low-rank witness.
-/
structure OrientedFactor (Y R : Type*)
    [Fintype Y] [DecidableEq Y] [Fintype R] [DecidableEq R] where
  U : Matrix Y R ℚ
  V : Matrix R Y ℚ
  P : Matrix Y Y ℚ
  factor : U * V = P
  diagonal : ∀ i, P i i = 1
  directed : ∀ i j, P i j ≠ 0 → P j i ≠ 0 → i = j
  edge : ∃ i j, i ≠ j ∧ P i j ≠ 0

namespace OrientedFactor

variable {Y R Z T : Type*}
variable [Fintype Y] [DecidableEq Y] [Fintype R] [DecidableEq R]
variable [Fintype Z] [DecidableEq Z] [Fintype T] [DecidableEq T]

/-- Tensoring two oriented factorizations preserves the orientation invariant
and multiplies the intermediate dimensions. -/
def tensor (A : OrientedFactor Y R) (B : OrientedFactor Z T) :
    OrientedFactor (Y × Z) (R × T) where
  U := A.U ⊗ₖ B.U
  V := A.V ⊗ₖ B.V
  P := A.P ⊗ₖ B.P
  factor := by
    rw [← Matrix.mul_kronecker_mul, A.factor, B.factor]
  diagonal := by
    rintro ⟨y, z⟩
    simp [Matrix.kronecker_apply, A.diagonal y, B.diagonal z]
  directed := by
    rintro ⟨y₁, z₁⟩ ⟨y₂, z₂⟩ h₁ h₂
    have h₁' : A.P y₁ y₂ * B.P z₁ z₂ ≠ 0 := by
      simpa [Matrix.kronecker_apply] using h₁
    have h₂' : A.P y₂ y₁ * B.P z₂ z₁ ≠ 0 := by
      simpa [Matrix.kronecker_apply] using h₂
    have ha₁ : A.P y₁ y₂ ≠ 0 := by
      intro h
      exact h₁' (by simp [h])
    have hb₁ : B.P z₁ z₂ ≠ 0 := by
      intro h
      exact h₁' (by simp [h])
    have ha₂ : A.P y₂ y₁ ≠ 0 := by
      intro h
      exact h₂' (by simp [h])
    have hb₂ : B.P z₂ z₁ ≠ 0 := by
      intro h
      exact h₂' (by simp [h])
    have hy : y₁ = y₂ := A.directed y₁ y₂ ha₁ ha₂
    have hz : z₁ = z₂ := B.directed z₁ z₂ hb₁ hb₂
    exact Prod.ext hy hz
  edge := by
    obtain ⟨y₁, y₂, hy, hedge⟩ := A.edge
    obtain ⟨z₁, _, _, _⟩ := B.edge
    refine ⟨(y₁, z₁), (y₂, z₁), ?_, ?_⟩
    · intro h
      exact hy (Prod.mk.inj h).1
    · simpa [Matrix.kronecker_apply, B.diagonal z₁] using hedge

/-- Tensoring multiplies the relative intermediate dimension. -/
theorem tensor_relative_dimension
    (A : OrientedFactor Y R) (B : OrientedFactor Z T) :
    (Fintype.card (R × T) : ℚ) / Fintype.card (Y × Z) =
      ((Fintype.card R : ℚ) / Fintype.card Y) *
      ((Fintype.card T : ℚ) / Fintype.card Z) := by
  obtain ⟨y, _, _, _⟩ := A.edge
  obtain ⟨z, _, _, _⟩ := B.edge
  have hy : (Fintype.card Y : ℚ) ≠ 0 := by
    have hpos : 0 < Fintype.card Y := Fintype.card_pos_iff.mpr ⟨y⟩
    exact_mod_cast (ne_of_gt hpos)
  have hz : (Fintype.card Z : ℚ) ≠ 0 := by
    have hpos : 0 < Fintype.card Z := Fintype.card_pos_iff.mpr ⟨z⟩
    exact_mod_cast (ne_of_gt hpos)
  simp only [Fintype.card_prod, Nat.cast_mul]
  field_simp [hy, hz]

end OrientedFactor

/--
The three-state, two-coordinate seed used in the optimal Walsh construction.
Its product is the directed 3-cycle matrix and factors through only two
coordinates.
-/
def orientedDigitSeed : OrientedFactor (Fin 3) (Fin 2) where
  U := !![1, 0; 0, 1; -1, -1]
  V := !![1, -1, 0; 0, 1, -1]
  P := !![1, -1, 0; 0, 1, -1; -1, 0, 1]
  factor := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  diagonal := by
    intro i
    fin_cases i <;> norm_num
  directed := by
    intro i j h₁ h₂
    fin_cases i <;> fin_cases j
    all_goals
      first
      | rfl
      | norm_num at h₁
      | norm_num at h₂
  edge := by
    refine ⟨0, 1, by decide, ?_⟩
    norm_num

/-- One tensor step squares the state and intermediate dimensions: 3×3 states
are represented through 2×2 intermediate coordinates. -/
theorem orientedDigitSeed_tensor_dimensions :
    Fintype.card (Fin 3 × Fin 3) = 9 ∧
    Fintype.card (Fin 2 × Fin 2) = 4 := by
  simp


/-- The seed uses two intermediate coordinates for three states. -/
theorem orientedDigitSeed_relative_dimension :
    (Fintype.card (Fin 2) : ℚ) / Fintype.card (Fin 3) = 2 / 3 := by
  norm_num

/-- Tensoring two seed digits squares the relative intermediate dimension. -/
theorem orientedDigitSeed_tensor_relative_dimension :
    (Fintype.card (Fin 2 × Fin 2) : ℚ) /
      Fintype.card (Fin 3 × Fin 3) = 4 / 9 := by
  norm_num

end VLMath.ExactFourier
