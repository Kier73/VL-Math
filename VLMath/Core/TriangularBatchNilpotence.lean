import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic
import VLMath.Core.TriangularBatchOffDiagonal

universe u v w

namespace VLMath.TriangularBatch

variable {Copy S : Type*}
variable [Fintype Copy] [DecidableEq Copy] [LinearOrder Copy]

/-- The rank of an index is the number of strictly smaller indices. -/
def copyRank (i : Copy) : Nat :=
  (Finset.univ.filter fun j : Copy => j < i).card

theorem copyRank_lt_of_lt {i j : Copy} (hij : i < j) :
    copyRank i < copyRank j := by
  unfold copyRank
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact lt_trans hx hij
  · intro heq
    have hmem : i ∈ Finset.univ.filter (fun k : Copy => k < j) := by
      simp [hij]
    have hmem' : i ∈ Finset.univ.filter (fun k : Copy => k < i) := by
      rw [heq]
      exact hmem
    simpa using hmem'

theorem copyRank_le_of_le {i j : Copy} (hij : i ≤ j) :
    copyRank i ≤ copyRank j := by
  rcases eq_or_lt_of_le hij with heq | hlt
  · subst j
    rfl
  · exact Nat.le_of_lt (copyRank_lt_of_lt hlt)

theorem copyRank_lt_card (i : Copy) :
    copyRank i < Fintype.card Copy := by
  unfold copyRank
  have hsubset :
      (Finset.univ.filter fun j : Copy => j < i) ⊂ Finset.univ := by
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · exact Finset.filter_subset _ _
    · intro heq
      have hmem : i ∈ Finset.univ.filter (fun j : Copy => j < i) := by
        rw [heq]
        exact Finset.mem_univ i
      simpa using hmem
  simpa using Finset.card_lt_card hsubset

/-- A matrix whose nonzero entries require at least k rank steps. -/
def RankLower {S : Type*} [Zero S]
    (M : Matrix Copy Copy S) (k : Nat) : Prop :=
  ∀ i j, copyRank i < copyRank j + k → M i j = 0

theorem strictlyLower_rankLower
    {S : Type*} [Zero S]
    (M : Matrix Copy Copy S)
    (hM : StrictlyLower M) :
    RankLower M 1 := by
  intro i j hij
  have hle : i ≤ j := by
    by_contra hnot
    have hji : j < i := lt_of_not_ge hnot
    have hrank : copyRank j < copyRank i := copyRank_lt_of_lt hji
    omega
  exact hM i j hle

theorem rankLower_mul
    {S : Type*} [Semiring S]
    (A B : Matrix Copy Copy S) (k l : Nat)
    (hA : RankLower A k) (hB : RankLower B l) :
    RankLower (A * B) (k + l) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro a ha
  by_cases hleft : copyRank i < copyRank a + k
  · simp [hA i a hleft]
  · have hright : copyRank a < copyRank j + l := by omega
    simp [hB a j hright]

theorem rankLower_pow
    {S : Type*} [Semiring S]
    (M : Matrix Copy Copy S) (k : Nat)
    (hM : RankLower M k) (n : Nat) :
    RankLower (M ^ n) (n * k) := by
  induction n with
  | zero =>
      intro i j hij
      have hne : i ≠ j := by
        intro heq
        subst j
        exact (Nat.lt_irrefl _ hij)
      simp [hne]
  | succ n ih =>
      simpa [pow_succ, Nat.succ_mul] using
        rankLower_mul (M ^ n) M (n * k) k ih hM

/-- Every strictly lower matrix on a finite linear order is nilpotent,
with the number of indices as an explicit exponent. -/
theorem strictlyLower_pow_card_eq_zero
    {S : Type*} [Semiring S]
    (M : Matrix Copy Copy S)
    (hM : StrictlyLower M) :
    M ^ Fintype.card Copy = 0 := by
  have hrank : RankLower M 1 := strictlyLower_rankLower M hM
  have hpow := rankLower_pow M 1 hrank (Fintype.card Copy)
  apply Matrix.ext
  intro i j
  have hbound : copyRank i < copyRank j + Fintype.card Copy := by
    have hi := copyRank_lt_card i
    omega
  have hzero := hpow i j (by simpa using hbound)
  simpa using hzero

/-- The off-diagonal error of a triangular batch has a finite nilpotence
bound, independent of the scalar ring used inside each block. -/
theorem offDiagonal_pow_card_eq_zero
    {State R : Type*}
    [Fintype State] [DecidableEq State] [Ring R]
    (A : VLMath.TriangularBatch Copy State R) :
    (offDiagonal A) ^ Fintype.card Copy = 0 :=
  strictlyLower_pow_card_eq_zero (offDiagonal A)
    (offDiagonal_strictlyLower A)

end VLMath.TriangularBatch
