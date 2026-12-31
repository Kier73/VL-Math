import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

universe u v w

namespace VLMath

/--
A triangular batch of copies of one linear operator.

The outer matrix indexes copies; each entry is a linear map on State.
In the declared copy order, blocks above the diagonal vanish and every
diagonal block is the same target operator. The copy-basis is part of the
mathematical witness, not an instruction that the runtime must execute.
-/
structure TriangularBatch
    (Copy State : Type*)
    (R : Type*)
    [Fintype Copy] [DecidableEq Copy] [LinearOrder Copy]
    [Fintype State] [DecidableEq State] [Semiring R] where
  blocks : Matrix Copy Copy (Matrix State State R)
  target : Matrix State State R
  lower : ∀ i j, i < j → blocks i j = 0
  diagonal : ∀ i, blocks i i = target

namespace TriangularBatch

variable {Copy State R : Type*}
variable [Fintype Copy] [DecidableEq Copy] [LinearOrder Copy]
variable [Fintype State] [DecidableEq State] [Semiring R]

/--
Composition of two triangular batches in the same copy basis is triangular,
and its diagonal operator is the composition of their diagonal operators.
-/
def compose
    (A B : TriangularBatch Copy State R) :
    TriangularBatch Copy State R where
  blocks := A.blocks * B.blocks
  target := A.target * B.target
  lower := by
    intro i j hij
    apply Matrix.ext
    intro x y
    change (∑ k, (A.blocks i k * B.blocks k j) x y) = 0
    apply Finset.sum_eq_zero
    intro k hk
    by_cases hik : i < k
    · rw [A.lower i k hik]
      simp
    · have hkj : k < j := by
        rcases lt_or_eq_of_le (le_of_not_gt hik) with hki | hki
        · exact lt_trans hki hij
        · subst k
          exact hij
      rw [B.lower k j hkj]
      simp
  diagonal := by
    intro i
    apply Matrix.ext
    intro x y
    change (∑ k, (A.blocks i k * B.blocks k i) x y) =
      (A.target * B.target) x y
    rw [Finset.sum_eq_single i]
    · rw [A.diagonal i, B.diagonal i]
    · intro k hk hki
      by_cases hik : i < k
      · rw [A.lower i k hik]
        simp
      · have hki' : k < i := by
          rcases lt_or_eq_of_le (le_of_not_gt hik) with hlt | heq
          · exact hlt
          · exact (hki heq.symm).elim
        rw [B.lower k i hki']
        simp
    · simp

@[simp]
theorem compose_target
    (A B : TriangularBatch Copy State R) :
    (A.compose B).target = A.target * B.target := rfl

/-- The diagonal invariant survives any finite composition of batches. -/
theorem compose_diagonal
    (A B : TriangularBatch Copy State R) (i : Copy) :
    (A.compose B).blocks i i = A.target * B.target := by
  exact (A.compose B).diagonal i

end TriangularBatch
end VLMath
