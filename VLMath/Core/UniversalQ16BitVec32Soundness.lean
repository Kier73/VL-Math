import VLMath.Core.UniversalQ16BitVec32Defs

/-!
# Formal 32-Bit Signed Hardware No-Overflow & Block-Diagonal Q16 Orthogonality Proofs

Pure core Lean 4.36.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Proves:
  1. `wrapI32_eq_self_of_inI32`: two's-complement 32-bit wrapping is the identity on `[-2^31, 2^31 - 1]`.
  2. `universal_q16_clause_i32_no_overflow`: every intermediate wire in `q16_clause_unit`
     (`f_q16`, `k_q16`, `s_b`, `s_a`, `s_a + S`) lies in `InI32`, and `headA`/`headB ∈ [0, S]`.
  3. `universal_q16_block_i32_no_overflow`: under `2 * N < 32768`, `1 + M + N < 32768`,
     `0 ≤ a l ≤ 65536`, `0 ≤ conf ≤ 65536`, EVERY wire in `universal_q16_rup_core.v` /
     `vl-core` / `vl-wasm` (`u_acc`, `u_acc - S`, `a_next`, `c_direct`, `c_var`, `conf_sum`,
     `conf_sum - S`) is strictly overflow-free (`InI32`) and preserves `[0, 65536]` closure.
  4. `block_diag_q16_linear_zero_interference`: exact 0-LSB invariance of block-diagonal
     integer matrix multiplication `(x_sem ++ x_alg) · (w_sem ++ 0) >> 16 = (x_sem · w_sem) >> 16`.
-/

namespace VLMath

namespace Phase1Hardening

open UniversalQ16

theorem wrapI32_eq_self_of_inI32 (x : Int) (h : InI32 x) :
    wrapI32 x = x := by
  unfold wrapI32 InI32 i32Min i32Max i32Mod at *
  have hMod : (x + 2147483648) % 4294967296 = x + 2147483648 := by
    apply Int.emod_eq_of_lt <;> omega
  omega

private theorem q16Heaviside_bounds (z : Int) :
    0 ≤ q16Heaviside z ∧ q16Heaviside z ≤ q16One := by
  unfold q16Heaviside q16ReLU q16One
  omega

private theorem q16ClampUnit_bounds (z : Int) :
    0 ≤ q16ClampUnit z ∧ q16ClampUnit z ≤ q16One := by
  unfold q16ClampUnit q16ReLU q16One
  omega

private theorem falsifiedSum_bounds {a : Nat → Int} (ha : InQ16UnitRange a) (C : List Nat) :
    0 ≤ falsifiedSum a C ∧ falsifiedSum a C ≤ (C.length : Int) * q16One := by
  induction C with
  | nil =>
      simp [falsifiedSum]
  | cons l rest ih =>
      unfold falsifiedSum at *
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hl := ha (negLit l)
      unfold q16One at *
      omega

theorem universal_q16_clause_i32_no_overflow
    {a : Nat → Int} {N : Nat} {C : List Nat}
    (ha : InQ16UnitRange a) (hN : 2 * N < 32768) (hCLen : C.length ≤ 2 * N) :
    InI32 (falsifiedSum a C) ∧
    InI32 ((C.length : Int) * q16One) ∧
    InI32 (falsifiedSum a C - (C.length : Int) * q16One) ∧
    InI32 (falsifiedSum a C - (C.length : Int) * q16One + q16One) ∧
    InI32 (falsifiedSum a C - (C.length : Int) * q16One + q16One + q16One) ∧
    (0 ≤ headA_attn a C ∧ headA_attn a C ≤ q16One) ∧
    (0 ≤ headB_attn a C ∧ headB_attn a C ≤ q16One) := by
  have hF := falsifiedSum_bounds ha C
  have hA := q16Heaviside_bounds (falsifiedSum a C - ((C.length : Int) - 1) * q16One)
  have hB := q16Heaviside_bounds (falsifiedSum a C - (C.length : Int) * q16One)
  unfold InI32 i32Min i32Max headA_attn headB_attn q16One at *
  refine ⟨?_, ?_, ?_, ?_, ?_, hA, hB⟩ <;> omega

private theorem uAcc_bounds {a : Nat → Int} (F : List (List Nat)) (l : Nat) :
    0 ≤ uAcc a F l ∧ uAcc a F l ≤ (F.length : Int) * q16One := by
  induction F with
  | nil =>
      simp [uAcc]
  | cons C rest ih =>
      unfold uAcc at *
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hA := q16Heaviside_bounds (falsifiedSum a C - ((C.length : Int) - 1) * q16One)
      unfold headA_attn q16One at *
      by_cases hMem : l ∈ C <;> simp only [hMem, ↓reduceIte] <;> omega

private theorem directConflict_bounds {a : Nat → Int} (F : List (List Nat)) :
    0 ≤ directConflict a F ∧ directConflict a F ≤ (F.length : Int) * q16One := by
  induction F with
  | nil =>
      simp [directConflict]
  | cons C rest ih =>
      unfold directConflict at *
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hB := q16Heaviside_bounds (falsifiedSum a C - (C.length : Int) * q16One)
      unfold headB_attn q16One at *
      omega

private theorem forwardA_bounds {a : Nat → Int} (ha : InQ16UnitRange a) (F : List (List Nat)) :
    InQ16UnitRange (forwardA a F) := by
  intro l
  unfold forwardA q16StateUpdate q16MaskedDelta q16ReLU
  have hu := q16ClampUnit_bounds (uAcc a F l)
  have hl := ha l
  have hn := ha (negLit l)
  unfold q16One at *
  omega

private theorem varConflict_list_bounds {a : Nat → Int} (ha : InQ16UnitRange a) (vs : List Nat) :
    0 ≤ (vs.map (fun v => q16ReLU (a (2 * v) + a (2 * v + 1) - q16One))).sum ∧
    (vs.map (fun v => q16ReLU (a (2 * v) + a (2 * v + 1) - q16One))).sum ≤ (vs.length : Int) * q16One := by
  induction vs with
  | nil =>
      simp
  | cons v rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h0 := ha (2 * v)
      have h1 := ha (2 * v + 1)
      unfold q16ReLU q16One at *
      omega

private theorem varConflict_bounds {a : Nat → Int} (ha : InQ16UnitRange a) (N : Nat) :
    0 ≤ varConflict a N ∧ varConflict a N ≤ (N : Int) * q16One := by
  unfold varConflict
  have h := varConflict_list_bounds ha (List.range N)
  rw [List.length_range] at h
  exact h

theorem universal_q16_block_i32_no_overflow
    {a : Nat → Int} {conf : Int} {F : List (List Nat)} {N : Nat}
    (ha : InQ16UnitRange a)
    (hConf : 0 ≤ conf ∧ conf ≤ q16One)
    (hSumBound : 1 + F.length + N < 32768) :
    (∀ l, InI32 (uAcc a F l) ∧ InI32 (uAcc a F l - q16One)) ∧
    InQ16UnitRange (forwardA a F) ∧
    InI32 (directConflict a F) ∧
    InI32 (varConflict (forwardA a F) N) ∧
    InI32 (conf + directConflict a F + varConflict (forwardA a F) N) ∧
    InI32 (conf + directConflict a F + varConflict (forwardA a F) N - q16One) ∧
    (0 ≤ forwardConf a conf F N ∧ forwardConf a conf F N ≤ q16One) := by
  have hNext := forwardA_bounds ha F
  have hDir := directConflict_bounds (a := a) F
  have hVar := varConflict_bounds hNext N
  have hConfOut := q16ClampUnit_bounds (conf + directConflict a F + varConflict (forwardA a F) N)
  refine ⟨?_, hNext, ?_, ?_, ?_, ?_, hConfOut⟩
  · intro l
    have hU := uAcc_bounds (a := a) F l
    unfold InI32 i32Min i32Max q16One at *
    constructor <;> omega
  · unfold InI32 i32Min i32Max q16One at *
    omega
  · unfold InI32 i32Min i32Max q16One at *
    omega
  · unfold InI32 i32Min i32Max q16One at *
    omega
  · unfold InI32 i32Min i32Max q16One at *
    omega

private theorem intDot_zeros (xs : List Int) :
    intDot xs (List.replicate xs.length 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.length_cons, List.replicate_succ, intDot, Int.mul_zero, Int.zero_add]
      exact ih

theorem block_diag_q16_linear_zero_interference
    (xSem wSem xAlg : List Int) (hLen : xSem.length = wSem.length) :
    intDot (xSem ++ xAlg) (wSem ++ List.replicate xAlg.length 0) = intDot xSem wSem ∧
    q16Shift16 (intDot (xSem ++ xAlg) (wSem ++ List.replicate xAlg.length 0)) =
      q16Shift16 (intDot xSem wSem) := by
  have hDot : intDot (xSem ++ xAlg) (wSem ++ List.replicate xAlg.length 0) = intDot xSem wSem := by
    induction xSem generalizing wSem with
    | nil =>
        cases wSem with
        | nil =>
            simp only [List.nil_append, intDot]
            exact intDot_zeros xAlg
        | cons _ _ =>
            cases hLen
    | cons x xs ih =>
        cases wSem with
        | nil =>
            cases hLen
        | cons w ws =>
            simp only [List.cons_append, intDot]
            rw [ih ws (Nat.succ.inj hLen)]
  exact ⟨hDot, by rw [hDot]⟩

end Phase1Hardening

end VLMath
