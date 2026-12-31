import Mathlib.Data.Matrix.Basic
import VLMath.Core.TriangularBatch

universe u v w

namespace VLMath.TriangularBatch

variable {Copy State R : Type*}
variable [Fintype Copy] [DecidableEq Copy] [LinearOrder Copy]
variable [Fintype State] [DecidableEq State]

/-- A block matrix is strictly lower triangular when all blocks on or above
the diagonal vanish. -/
def StrictlyLower {S : Type*} [Zero S]
    (M : Matrix Copy Copy S) : Prop :=
  ∀ i j, i ≤ j → M i j = 0

/--
The off-diagonal error of a triangular batch, obtained by subtracting its
repeated diagonal target from every copy-diagonal block.
-/
def offDiagonal
    [Ring R]
    (A : VLMath.TriangularBatch Copy State R) : Matrix Copy Copy (Matrix State State R) :=
  A.blocks - Matrix.diagonal (fun _ => A.target)

/-- The diagonal blocks of the off-diagonal error vanish exactly. -/
theorem offDiagonal_diagonal
    [Ring R]
    (A : VLMath.TriangularBatch Copy State R) (i : Copy) :
    offDiagonal A i i = 0 := by
  simp [offDiagonal, A.diagonal i]

/-- The off-diagonal error is strictly lower triangular in the copy order. -/
theorem offDiagonal_strictlyLower
    [Ring R]
    (A : VLMath.TriangularBatch Copy State R) :
    StrictlyLower (offDiagonal A) := by
  intro i j hij
  by_cases h : i = j
  · subst j
    exact offDiagonal_diagonal A i
  · have hlt : i < j := lt_of_le_of_ne hij h
    simp [offDiagonal, A.lower i j hlt, Matrix.diagonal_apply_ne _ h]

end VLMath.TriangularBatch
