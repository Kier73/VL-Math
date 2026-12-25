import VLMath.Core.UniversalQ16TransformerDefs

/-!
# Universal Soundness of the Fixed-Weight Ternary Q16.16 Binary-Attention Transformer Verifier

Pure core Lean 4.36.0 proofs (zero Mathlib, zero `sorry`, zero `native_decide`, zero `Lean.ofReduceBool`).
Judged directly by `lake comparator` against `specs/FrozenUniversalQ16Specs.lean`.
-/

namespace VLMath

namespace UniversalQ16

/-! ## 1. Elementary Zero-Float Q16.16 ReLU Operator Exactness -/

theorem q16Heaviside_mul_eq (m : Int) :
    q16Heaviside (m * q16One) = if 0 ≤ m then q16One else 0 := by
  unfold q16Heaviside q16ReLU q16One
  split <;> omega

theorem q16ClampUnit_mul_eq (m : Nat) :
    q16ClampUnit ((m : Int) * q16One) = if 0 < m then q16One else 0 := by
  unfold q16ClampUnit q16ReLU q16One
  split <;> omega

private theorem q16MaskedDelta_exact {uSat aNeg : Int}
    (hu : uSat = 0 ∨ uSat = q16One) (ha : aNeg = 0 ∨ aNeg = q16One) :
    (q16MaskedDelta uSat aNeg = 0 ∨ q16MaskedDelta uSat aNeg = q16One) ∧
    (q16MaskedDelta uSat aNeg = q16One ↔ uSat = q16One ∧ aNeg = 0) := by
  unfold q16MaskedDelta q16ReLU q16One at *
  rcases hu with rfl | rfl <;> rcases ha with rfl | rfl <;> omega

private theorem q16StateUpdate_exact {a delta : Int}
    (ha : a = 0 ∨ a = q16One) (hd : delta = 0 ∨ delta = q16One) :
    (q16StateUpdate a delta = 0 ∨ q16StateUpdate a delta = q16One) ∧
    (q16StateUpdate a delta = q16One ↔ a = q16One ∨ delta = q16One) := by
  unfold q16StateUpdate q16ReLU q16One at *
  rcases ha with rfl | rfl <;> rcases hd with rfl | rfl <;> omega

private theorem evalLit_negLit (σ : Nat → Bool) (l : Nat) :
    evalLit σ (negLit l) = !(evalLit σ l) := by
  unfold evalLit negLit
  by_cases h : l % 2 = 0
  · have h1 : (l + 1) % 2 ≠ 0 := by omega
    have h2 : (l + 1) / 2 = l / 2 := by omega
    simp [h, h1, h2]
  · have h1 : (l - 1) % 2 = 0 := by omega
    have h2 : (l - 1) / 2 = l / 2 := by omega
    simp [h, h1, h2]

/-! ## 2. Exact Cross-Attention Dot Products (Head A & Head B) -/

private theorem falsifiedSum_eq_count_mul {a : Nat → Int} (hb : IsBoolQ16 a) (C : List Nat) :
    falsifiedSum a C = (falsifiedCount a C : Int) * q16One := by
  induction C with
  | nil => simp [falsifiedSum, falsifiedCount]
  | cons x xs ih =>
      unfold falsifiedSum falsifiedCount at *
      rcases hb (negLit x) with hx | hx
      · have hDec0 : decide (0 = q16One) = false := rfl
        simp [List.map, List.filter, hx, hDec0, ih]
      · simp [List.map, List.filter, hx, ih]
        unfold q16One
        omega

private theorem falsifiedCount_lt_len_of_zero {a : Nat → Int} {C : List Nat}
    (hmem : ∃ l ∈ C, a (negLit l) = 0) :
    falsifiedCount a C < C.length := by
  rcases hmem with ⟨l, hl, hzero⟩
  induction C with
  | nil => cases hl
  | cons x xs ih =>
      simp only [List.mem_cons] at hl
      unfold falsifiedCount at *
      rcases hl with rfl | hxs
      · have hDec : decide (a (negLit l) = q16One) = false := by
          rw [hzero]; rfl
        have hle := List.length_filter_le (fun y => decide (a (negLit y) = q16One)) xs
        simp [List.filter, hDec]
        omega
      · have hlt := ih hxs
        by_cases hx : a (negLit x) = q16One
        · simp only [List.filter_cons, hx, decide_true, ↓reduceIte, List.length_cons]
          exact Nat.succ_lt_succ hlt
        · simp only [List.filter_cons, hx, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          exact Nat.lt_succ_of_lt hlt

private theorem all_other_falsified_of_count_eq_pred
    {a : Nat → Int} (hb : IsBoolQ16 a) {C : List Nat}
    (hnodup : C.Nodup) {lStar : Nat} (hmem : lStar ∈ C) (hzero : a (negLit lStar) = 0)
    (hge : C.length ≤ falsifiedCount a C + 1) :
    ∀ l ∈ C, l ≠ lStar → a (negLit l) = q16One := by
  induction C with
  | nil => cases hmem
  | cons x xs ih =>
      rw [List.nodup_cons] at hnodup
      rcases hnodup with ⟨_, hxs_nodup⟩
      simp only [List.mem_cons] at hmem
      unfold falsifiedCount at hge
      intro l hl hne
      simp only [List.mem_cons] at hl
      rcases hmem with rfl | hstar_in_xs
      · have hDec : decide (a (negLit lStar) = q16One) = false := by
          rw [hzero]; rfl
        simp [List.filter, hDec] at hge
        rcases hl with rfl | hl_in_xs
        · exact absurd rfl hne
        · rcases hb (negLit l) with hl_zero | hl_one
          · exfalso
            have hlt := falsifiedCount_lt_len_of_zero ⟨l, hl_in_xs, hl_zero⟩
            unfold falsifiedCount at hlt
            omega
          · exact hl_one
      · have hlt_xs := falsifiedCount_lt_len_of_zero ⟨lStar, hstar_in_xs, hzero⟩
        have hx_eq : a (negLit x) = q16One := by
          rcases hb (negLit x) with hx0 | hx1
          · exfalso
            have hDec : decide (a (negLit x) = q16One) = false := by
              rw [hx0]; rfl
            simp [List.filter, hDec] at hge
            unfold falsifiedCount at hlt_xs
            omega
          · exact hx1
        rcases hl with rfl | hl_in_xs
        · exact hx_eq
        · have hDec : decide (a (negLit x) = q16One) = true := by
            rw [hx_eq]; rfl
          simp [List.filter, hDec] at hge
          exact ih hxs_nodup hstar_in_xs (by unfold falsifiedCount; omega) l hl_in_xs hne

private theorem headA_attn_eq {a : Nat → Int} (hb : IsBoolQ16 a) (C : List Nat) :
    headA_attn a C = if C.length ≤ falsifiedCount a C + 1 then q16One else 0 := by
  unfold headA_attn
  rw [falsifiedSum_eq_count_mul hb C]
  have hmul : (falsifiedCount a C : Int) * q16One - ((C.length : Int) - 1) * q16One =
      ((falsifiedCount a C : Int) - ((C.length : Int) - 1)) * q16One := by
    unfold q16One; omega
  rw [hmul, q16Heaviside_mul_eq]
  split <;> split <;> omega

private theorem headB_zero_of_sat {σ : Nat → Bool} {a : Nat → Int} {C : List Nat}
    (hb : IsBoolQ16 a) (hag : AgreesWith σ a) (hsat : satClause σ C) :
    headB_attn a C = 0 := by
  rcases hsat with ⟨lStar, hmem, htrue⟩
  have hzero : a (negLit lStar) = 0 := by
    rcases hb (negLit lStar) with hz | hone
    · exact hz
    · have h := hag (negLit lStar) hone
      rw [evalLit_negLit, htrue] at h
      cases h
  have hlt := falsifiedCount_lt_len_of_zero ⟨lStar, hmem, hzero⟩
  unfold headB_attn
  rw [falsifiedSum_eq_count_mul hb C]
  have hmul : (falsifiedCount a C : Int) * q16One - (C.length : Int) * q16One =
      ((falsifiedCount a C : Int) - (C.length : Int)) * q16One := by
    unfold q16One; omega
  rw [hmul, q16Heaviside_mul_eq]
  split <;> omega

/-! ## 3. Accumulation & Full Transformer Block Invariant -/

private theorem uAcc_eq_nat_mul {a : Nat → Int} (hb : IsBoolQ16 a)
    (F : List (List Nat)) (l : Nat) :
    ∃ m : Nat, uAcc a F l = (m : Int) * q16One ∧
      (0 < m ↔ ∃ C ∈ F, l ∈ C ∧ headA_attn a C = q16One) := by
  induction F with
  | nil =>
      refine ⟨0, by simp [uAcc], ?_⟩
      simp
  | cons C rest ih =>
      rcases ih with ⟨m, hmEq, hmPos⟩
      have hA := headA_attn_eq hb C
      by_cases hMem : l ∈ C
      · by_cases hFire : C.length ≤ falsifiedCount a C + 1
        · have hA1 : headA_attn a C = q16One := by simp [hA, hFire]
          refine ⟨m + 1, ?_, ?_⟩
          · unfold uAcc at *
            simp only [List.map_cons, List.sum_cons, hMem, ↓reduceIte, hA1, hmEq]
            unfold q16One; omega
          · constructor
            · intro _
              exact ⟨C, List.mem_cons_self .., hMem, hA1⟩
            · intro _
              omega
        · have hA0 : headA_attn a C = 0 := by simp [hA, hFire]
          refine ⟨m, ?_, ?_⟩
          · unfold uAcc at *
            simp only [List.map_cons, List.sum_cons, hMem, ↓reduceIte, hA0, hmEq]
            omega
          · constructor
            · intro hPos
              rcases hmPos.1 hPos with ⟨C', hC'Mem, hlC', hAC'⟩
              exact ⟨C', List.mem_cons_of_mem _ hC'Mem, hlC', hAC'⟩
            · intro hEx
              rcases hEx with ⟨C', hC'Mem, hlC', hAC'⟩
              rcases List.mem_cons.1 hC'Mem with rfl | hInRest
              · rw [hA0] at hAC'
                unfold q16One at hAC'; omega
              · exact hmPos.2 ⟨C', hInRest, hlC', hAC'⟩
      · refine ⟨m, ?_, ?_⟩
        · unfold uAcc at *
          simp only [List.map_cons, List.sum_cons, hMem, ↓reduceIte, hmEq]
          omega
        · constructor
          · intro hPos
            rcases hmPos.1 hPos with ⟨C', hC'Mem, hlC', hAC'⟩
            exact ⟨C', List.mem_cons_of_mem _ hC'Mem, hlC', hAC'⟩
          · intro hEx
            rcases hEx with ⟨C', hC'Mem, hlC', hAC'⟩
            rcases List.mem_cons.1 hC'Mem with rfl | hInRest
            · exact absurd hlC' hMem
            · exact hmPos.2 ⟨C', hInRest, hlC', hAC'⟩

private theorem directConflict_zero_of_sat {σ : Nat → Bool} {a : Nat → Int}
    {F : List (List Nat)} (hb : IsBoolQ16 a) (hag : AgreesWith σ a) (hsat : satCNF σ F) :
    directConflict a F = 0 := by
  induction F with
  | nil => simp [directConflict]
  | cons C rest ih =>
      have hC : satClause σ C := hsat C (List.mem_cons_self ..)
      have hRest : satCNF σ rest := fun C' hC' => hsat C' (List.mem_cons_of_mem _ hC')
      unfold directConflict at *
      simp only [List.map_cons, List.sum_cons]
      rw [headB_zero_of_sat hb hag hC, ih hRest]
      omega

private theorem varConflict_zero_of_agrees {σ : Nat → Bool} {a : Nat → Int}
    (hb : IsBoolQ16 a) (hag : AgreesWith σ a) (N : Nat) :
    varConflict a N = 0 := by
  unfold varConflict
  suffices hAll : ∀ vs : List Nat,
      (vs.map (fun v => q16ReLU (a (2 * v) + a (2 * v + 1) - q16One))).sum = 0 from
    hAll (List.range N)
  intro vs
  induction vs with
  | nil => simp
  | cons v rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      have hTerm : q16ReLU (a (2 * v) + a (2 * v + 1) - q16One) = 0 := by
        rcases hb (2 * v) with h0 | h1
        · rcases hb (2 * v + 1) with h0' | h1' <;>
            unfold q16ReLU q16One at * <;> omega
        · rcases hb (2 * v + 1) with h0' | h1'
          · unfold q16ReLU q16One at *; omega
          · exfalso
            have e0 := hag (2 * v) h1
            have e1 := hag (2 * v + 1) h1'
            unfold evalLit at e0 e1
            have hm0 : (2 * v) % 2 = 0 := by omega
            have hd0 : (2 * v) / 2 = v := by omega
            have hd1 : (2 * v + 1) / 2 = v := by omega
            simp [hm0, hd0] at e0
            simp [hd1] at e1
            rw [e0] at e1
            cases e1
      omega

/--
Master Single-Block Universal Transformer Soundness Theorem:
Under any satisfying assignment `σ` agreeing with Boolean-Q16 state `a`,
one forward block of the Fixed-Weight Ternary Q16.16 Binary-Attention Transformer
preserves Boolean-Q16 closure, semantic model agreement, and zero conflict.
-/
theorem universal_q16_block_preserves_model
    {σ : Nat → Bool} {a : Nat → Int} {F : List (List Nat)} {N : Nat}
    (hNodup : ∀ C ∈ F, C.Nodup)
    (hb : IsBoolQ16 a) (hag : AgreesWith σ a) (hsat : satCNF σ F) :
    IsBoolQ16 (forwardA a F) ∧
    AgreesWith σ (forwardA a F) ∧
    forwardConf a 0 F N = 0 := by
  have hbNext : IsBoolQ16 (forwardA a F) := by
    intro l
    unfold forwardA
    rcases uAcc_eq_nat_mul hb F l with ⟨m, hmEq, _⟩
    rw [hmEq, q16ClampUnit_mul_eq]
    have hu : (if 0 < m then q16One else 0) = 0 ∨ (if 0 < m then q16One else 0) = q16One := by
      split <;> simp
    have hd := (q16MaskedDelta_exact hu (hb (negLit l))).1
    exact (q16StateUpdate_exact (hb l) hd).1
  have hagNext : AgreesWith σ (forwardA a F) := by
    intro l hOne
    unfold forwardA at hOne
    rcases uAcc_eq_nat_mul hb F l with ⟨m, hmEq, hmPos⟩
    rw [hmEq, q16ClampUnit_mul_eq] at hOne
    have hu : (if 0 < m then q16One else 0) = 0 ∨ (if 0 < m then q16One else 0) = q16One := by
      split <;> simp
    have hDelta := q16MaskedDelta_exact hu (hb (negLit l))
    have hUpd := (q16StateUpdate_exact (hb l) hDelta.1).2.1 hOne
    rcases hUpd with hAlready | hNew
    · exact hag l hAlready
    · have ⟨hClamp1, hNegZero⟩ := hDelta.2.1 hNew
      have hmGt : 0 < m := by
        by_cases hPos : 0 < m
        · exact hPos
        · simp [hPos] at hClamp1
          unfold q16One at hClamp1; omega
      rcases hmPos.1 hmGt with ⟨C, hCMem, hlC, hHeadA1⟩
      have hCntGe : C.length ≤ falsifiedCount a C + 1 := by
        rw [headA_attn_eq hb C] at hHeadA1
        by_cases hLe : C.length ≤ falsifiedCount a C + 1
        · exact hLe
        · simp [hLe] at hHeadA1
          unfold q16One at hHeadA1; omega
      rcases hsat C hCMem with ⟨lStar, hlStarMem, hlStarTrue⟩
      have hlStarZero : a (negLit lStar) = 0 := by
        rcases hb (negLit lStar) with hz | h1
        · exact hz
        · have h := hag (negLit lStar) h1
          rw [evalLit_negLit, hlStarTrue] at h
          cases h
      by_cases hEq : l = lStar
      · exact hEq ▸ hlStarTrue
      · exfalso
        have hFals := all_other_falsified_of_count_eq_pred hb (hNodup C hCMem)
          hlStarMem hlStarZero hCntGe l hlC hEq
        rw [hNegZero] at hFals
        unfold q16One at hFals; omega
  have hConf0 : forwardConf a 0 F N = 0 := by
    unfold forwardConf
    rw [directConflict_zero_of_sat hb hag hsat, varConflict_zero_of_agrees hbNext hagNext N]
    have hZero : (0 : Int) + 0 + 0 = ((0 : Nat) : Int) * q16One := by simp
    rw [hZero, q16ClampUnit_mul_eq]
    simp
  exact ⟨hbNext, hagNext, hConf0⟩

private theorem transformerIter_preserves_model
    {σ : Nat → Bool} {F : List (List Nat)} {N : Nat}
    (hNodup : ∀ C ∈ F, C.Nodup) (hsat : satCNF σ F) :
    ∀ t (a : Nat → Int), IsBoolQ16 a → AgreesWith σ a →
      (transformerIter F N t (a, 0)).2 = 0 := by
  intro t
  induction t with
  | zero =>
      intro a _ _
      rfl
  | succ k ih =>
      intro a hb hag
      unfold transformerIter
      have hStep := universal_q16_block_preserves_model (N := N) hNodup hb hag hsat
      rw [hStep.2.2]
      exact ih (forwardA a F) hStep.1 hStep.2.1

/-! ## 4. Full RUP Step & Complete Multi-Step Refutation Soundness -/

theorem universal_q16_rup_step_sound
    {F : List (List Nat)} {N t : Nat} {cand : List Nat}
    (hNodup : ∀ C ∈ F, C.Nodup)
    (hAcc : transformerAcceptsRUP F N t cand) :
    ∀ σ, satCNF σ F → satClause σ cand := by
  intro σ hsat
  apply Classical.byContradiction
  intro hNotSat
  have hbInit : IsBoolQ16 (initStateForCandidate cand) := by
    intro l
    unfold initStateForCandidate
    split <;> simp
  have hagInit : AgreesWith σ (initStateForCandidate cand) := by
    intro l hOne
    unfold initStateForCandidate at hOne
    by_cases hMem : negLit l ∈ cand
    · have hFalse : evalLit σ (negLit l) = false := by
        cases hVal : evalLit σ (negLit l)
        · rfl
        · exfalso
          exact hNotSat ⟨negLit l, hMem, hVal⟩
      rw [evalLit_negLit] at hFalse
      cases hL : evalLit σ l <;> simp [hL] at hFalse ⊢
    · simp [hMem] at hOne
      unfold q16One at hOne; omega
  have hConfZero := transformerIter_preserves_model (N := N) hNodup hsat t (initStateForCandidate cand) hbInit hagInit
  unfold transformerAcceptsRUP at hAcc
  rw [hConfZero] at hAcc
  unfold q16One at hAcc; omega

theorem universal_q16_refutation_unsat_sound
    {F : List (List Nat)} {P : List (List Nat)} {N : Nat}
    (hNodup : ∀ C ∈ F, C.Nodup)
    (hProof : ValidUniversalQ16Proof N F P)
    (hEmpty : [] ∈ P) :
    ∀ σ, ¬ satCNF σ F := by
  induction hProof with
  | nil F =>
      cases hEmpty
  | cons F C rest t hNodupC hStep _ ih =>
      intro σ hsat
      have hSatC : satClause σ C := universal_q16_rup_step_sound hNodup hStep σ hsat
      rcases List.mem_cons.1 hEmpty with rfl | hInRest
      · rcases hSatC with ⟨l, hl, _⟩
        cases hl
      · have hNodupNext : ∀ D ∈ C :: F, D.Nodup := by
          intro D hD
          rcases List.mem_cons.1 hD with rfl | hInF
          · exact hNodupC
          · exact hNodup D hInF
        have hSatNext : satCNF σ (C :: F) := by
          intro D hD
          rcases List.mem_cons.1 hD with rfl | hInF
          · exact hSatC
          · exact hsat D hInF
        exact ih hNodupNext hInRest σ hSatNext

end UniversalQ16

end VLMath
