import Mathlib.LinearAlgebra.Matrix.BlockTriangularFrom
import VLMath.Core.TriangularBatch

universe u v w

namespace VLMath.TriangularBatch

variable {Copy State R : Type*}
variable [Fintype Copy] [DecidableEq Copy] [LinearOrder Copy]
variable [Fintype State] [DecidableEq State]

/--
The off-diagonal error of a triangular batch, obtained by subtracting its
repeated diagonal target from every copy-diagonal block.
-/
def offDiagonal
    (A : VLMath.TriangularBatch Copy State R)
    [Ring R] : Matrix Copy Copy (Matrix State State R) :=
  A.blocks - Matrix.diagonal (fun _ => A.target)

/-- The off-diagonal error is strictly lower triangular in the copy order. -/
theorem offDiagonal_isStrictlyLower
    (A : VLMath.TriangularBatch Copy State R)
    [Ring R] :
    (offDiagonal A).IsStrictlyLowerTriangular := by
  intro i j hij
  change i ≤ j at hij
  by_cases h : i = j
  · subst j
    simp [offDiagonal, A.diagonal i]
  · have hlt : i < j := lt_of_le_of_ne hij h
    simp [offDiagonal, A.lower i j hlt]

/--
The strictly lower-triangular error vanishes after at most one power per
copy. This gives an explicit nilpotence exponent for the correction term.
-/
theorem offDiagonal_pow_card_eq_zero
    (A : VLMath.TriangularBatch Copy State R)
    [Ring R] [LocallyFiniteOrder Copy] :
    (offDiagonal A) ^ Fintype.card Copy = 0 := by
  have hstrict : (offDiagonal A).IsStrictlyLowerTriangular :=
    offDiagonal_isStrictlyLower A
  have htri : (offDiagonal A).BlockTriangularFrom toDual 1 :=
    (Matrix.blockTriangularFrom_one_iff).2 hstrict
  have hpow := htri.pow (Fintype.card Copy)
  exact Matrix.BlockTriangularFrom.eq_zero_of_card_le hpow (by simp)

end VLMath.TriangularBatch
