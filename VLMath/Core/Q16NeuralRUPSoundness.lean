import VLMath.Core.Q16NeuralRUPDefs

/-!
# Phase 1 Formal Soundness: Zero-Float `Q16NeuralRUPVerifier`, `0-LSB` Orthogonal Graft & Fixed-Weight Binary-Attention Kronecker Gate

Pure Lean 4.36.0 proofs (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms)
judged directly by `lake comparator` against `specs/FrozenTargetSpecs.lean`.
-/

namespace VLMath

namespace Q16NeuralRUP

open Stage30ComputationSoundness

/-! ## 1. Exact Q16.16 Clause Unit-Implication ReLU Neuron -/

private theorem boolList_sum_le_len_mul
    (xs : List Int) (hBool : ∀ v ∈ xs, IsQ16Bool v) :
    xs.sum ≤ (xs.length : Int) * q16One := by
  induction xs with
  | nil => simp [q16One]
  | cons x rest ih =>
      have hx : IsQ16Bool x := hBool x (List.mem_cons_self ..)
      have hRest : ∀ v ∈ rest, IsQ16Bool v := fun v hv => hBool v (List.mem_cons_of_mem _ hv)
      have hSumRest := ih hRest
      simp only [List.sum_cons, List.length_cons]
      rcases hx with rfl | rfl <;> unfold q16One at * <;> omega

private theorem boolList_sum_eq_len_mul_iff
    (xs : List Int) (hBool : ∀ v ∈ xs, IsQ16Bool v) :
    xs.sum = (xs.length : Int) * q16One ↔ ∀ v ∈ xs, v = q16One := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      have hx : IsQ16Bool x := hBool x (List.mem_cons_self ..)
      have hRest : ∀ v ∈ rest, IsQ16Bool v := fun v hv => hBool v (List.mem_cons_of_mem _ hv)
      have hBoundRest := boolList_sum_le_len_mul rest hRest
      constructor
      · intro hEq
        simp only [List.sum_cons, List.length_cons] at hEq
        have hxEq : x = q16One := by
          rcases hx with rfl | rfl
          · unfold q16One at *; omega
          · rfl
        have hRestEq : rest.sum = (rest.length : Int) * q16One := by
          rw [hxEq] at hEq
          unfold q16One at *; omega
        have hAllRest := (ih hRest).1 hRestEq
        intro v hv
        rcases List.mem_cons.1 hv with rfl | hMem
        · exact hxEq
        · exact hAllRest v hMem
      · intro hAll
        have hxEq : x = q16One := hAll x (List.mem_cons_self ..)
        have hRestEq : rest.sum = (rest.length : Int) * q16One :=
          (ih hRest).2 (fun v hv => hAll v (List.mem_cons_of_mem _ hv))
        simp only [List.sum_cons, List.length_cons]
        rw [hxEq, hRestEq]
        unfold q16One; omega

private theorem boolList_sum_le_pred_of_exists_zero
    (xs : List Int) (hBool : ∀ v ∈ xs, IsQ16Bool v)
    (hZero : ∃ v ∈ xs, v = 0) :
    xs.sum ≤ ((xs.length : Int) - 1) * q16One := by
  induction xs with
  | nil =>
      rcases hZero with ⟨_, hMem, _⟩
      cases hMem
  | cons x rest ih =>
      have hx : IsQ16Bool x := hBool x (List.mem_cons_self ..)
      have hRest : ∀ v ∈ rest, IsQ16Bool v := fun v hv => hBool v (List.mem_cons_of_mem _ hv)
      rcases hZero with ⟨z, hzMem, rfl⟩
      simp only [List.sum_cons, List.length_cons]
      rcases List.mem_cons.1 hzMem with hEq | hInRest
      · subst hEq
        have hBoundRest := boolList_sum_le_len_mul rest hRest
        unfold q16One at *; omega
      · have hBoundRest := ih hRest ⟨0, hInRest, rfl⟩
        rcases hx with rfl | rfl <;> unfold q16One at * <;> omega

/-- Exact Q16.16 clause unit-implication neuron soundness: fires `q16One` iff every other literal is falsified. -/
theorem q16_clause_neuron_exact
    (k : Nat) (otherFalsified : List Int)
    (hBool : ∀ v ∈ otherFalsified, IsQ16Bool v)
    (hLen : otherFalsified.length = k - 1) (hk : 1 ≤ k) :
    q16ClauseNeuron k otherFalsified = q16One ↔
      ∀ v ∈ otherFalsified, v = q16One := by
  have hLenInt : (otherFalsified.length : Int) = (k : Int) - 1 := by omega
  have hBound := boolList_sum_le_len_mul otherFalsified hBool
  unfold q16ClauseNeuron q16ReLU
  constructor
  · intro hFire
    have hSumEq : otherFalsified.sum = (otherFalsified.length : Int) * q16One := by
      unfold q16One at *
      have hMax : otherFalsified.sum - ((k : Int) - 2) * 65536 = 65536 := by omega
      omega
    exact (boolList_sum_eq_len_mul_iff otherFalsified hBool).1 hSumEq
  · intro hAll
    have hSumEq := (boolList_sum_eq_len_mul_iff otherFalsified hBool).2 hAll
    rw [hSumEq, hLenInt]
    unfold q16One; omega

private theorem exists_zero_of_not_all_one
    (xs : List Int) (hBool : ∀ v ∈ xs, IsQ16Bool v)
    (hNot : ¬ ∀ v ∈ xs, v = q16One) :
    ∃ v ∈ xs, v = 0 := by
  induction xs with
  | nil =>
      exfalso
      apply hNot
      intro v hv; cases hv
  | cons x rest ih =>
      have hx := hBool x (List.mem_cons_self ..)
      rcases hx with rfl | rfl
      · exact ⟨0, List.mem_cons_self .., rfl⟩
      · have hNotRest : ¬ ∀ v ∈ rest, v = q16One := by
          intro hR
          apply hNot
          intro v hv
          rcases List.mem_cons.1 hv with rfl | hm
          · rfl
          · exact hR v hm
        rcases ih (fun v hv => hBool v (List.mem_cons_of_mem _ hv)) hNotRest with ⟨z, hz, rfl⟩
        exact ⟨0, List.mem_cons_of_mem _ hz, rfl⟩

/-- Output of `q16ClauseNeuron` is strictly binary in `{0, q16One}` (0-LSB exact closure). -/
theorem q16_clause_neuron_bool
    (k : Nat) (otherFalsified : List Int)
    (hBool : ∀ v ∈ otherFalsified, IsQ16Bool v)
    (hLen : otherFalsified.length = k - 1) (hk : 1 ≤ k) :
    IsQ16Bool (q16ClauseNeuron k otherFalsified) := by
  by_cases hAll : ∀ v ∈ otherFalsified, v = q16One
  · right
    exact (q16_clause_neuron_exact k otherFalsified hBool hLen hk).2 hAll
  · left
    have hExistsZero := exists_zero_of_not_all_one otherFalsified hBool hAll
    have hBound := boolList_sum_le_pred_of_exists_zero otherFalsified hBool hExistsZero
    have hLenInt : (otherFalsified.length : Int) = (k : Int) - 1 := by omega
    unfold q16ClauseNeuron q16ReLU q16One at *
    omega

/-! ## 2. Exact Pure-ReLU Monotone State Clamp & Conflict Readout -/

theorem q16_clamp_reLU_exact
    (x : Int) (m : Nat) (hx : IsQ16Bool x) :
    q16ClampReLU x ((m : Int) * q16One) =
      if x = q16One ∨ 0 < m then q16One else 0 := by
  unfold q16ClampReLU q16ReLU
  rcases hx with rfl | rfl
  · cases m with
    | zero => unfold q16One; decide
    | succ m' =>
        simp only [Nat.zero_lt_succ, or_true, ↓reduceIte]
        unfold q16One; omega
  · simp only [true_or, ↓reduceIte]
    unfold q16One; omega

theorem q16_conflict_from_complement_exact
    (rPos rNeg : Int) (hPos : IsQ16Bool rPos) (hNeg : IsQ16Bool rNeg) :
    q16ConflictFromComplement rPos rNeg = q16One ↔ (rPos = 0 ∧ rNeg = 0) := by
  unfold q16ConflictFromComplement q16ReLU
  rcases hPos with rfl | rfl <;> rcases hNeg with rfl | rfl <;> unfold q16One <;> decide

/-! ## 3. Full Q16 Neural RUP Refutation Soundness (`¬ Satisfiable F`) -/

private theorem q16StateOfList_bool (A : List Lit) (l : Lit) :
    IsQ16Bool (q16StateOfList A l) := by
  unfold q16StateOfList
  by_cases h : l ∈ A <;> simp [h, IsQ16Bool]

private theorem q16StateOfList_eq_one_iff (A : List Lit) (l : Lit) :
    q16StateOfList A l = q16One ↔ l ∈ A := by
  unfold q16StateOfList
  by_cases h : l ∈ A
  · simp [h]
  · simp [h, q16One]

private theorem length_filter_ne_of_nodup {α : Type} [DecidableEq α]
    (xs : List α) (u : α) (hNodup : xs.Nodup) (hu : u ∈ xs) :
    (xs.filter (fun x => x != u)).length = xs.length - 1 := by
  induction xs with
  | nil => cases hu
  | cons a rest ih =>
      rcases List.nodup_cons.1 hNodup with ⟨hNotIn, hRestNodup⟩
      rcases List.mem_cons.1 hu with rfl | hInRest
      · have hFiltRest : rest.filter (fun x => x != u) = rest := by
          apply List.filter_eq_self.2
          intro x hx
          have hNe : x ≠ u := fun hEq => hNotIn (hEq ▸ hx)
          exact bne_iff_ne.2 hNe
        simp [hFiltRest]
      · have hNe : a ≠ u := fun hEq => hNotIn (hEq ▸ hInRest)
        have hBne : (a != u) = true := bne_iff_ne.2 hNe
        have hPos : 1 ≤ rest.length := List.length_pos_of_mem hInRest
        have hIh := ih hRestNodup hInRest
        simp only [List.filter_cons, hBne, ↓reduceIte, List.length_cons]
        omega

private theorem q16NeuralUPConflict_to_upConflict {F : CNF} {A : List Lit}
    (h : Q16NeuralUPConflict F A) : UPConflict F A := by
  induction h with
  | directConflict A C hC hAll =>
      have hBool : ∀ v ∈ C.map (fun l => q16StateOfList A l.neg), IsQ16Bool v := by
        intro v hv
        rcases List.mem_map.1 hv with ⟨l, _, rfl⟩
        exact q16StateOfList_bool A l.neg
      have hLen : (C.map (fun l => q16StateOfList A l.neg)).length = (C.length + 1) - 1 := by
        simp
      have hAllOne := (q16_clause_neuron_exact (C.length + 1) _ hBool hLen (Nat.succ_pos _)).1 hAll
      apply UPConflict.directConflict A C hC
      intro l hl
      have hOne := hAllOne (q16StateOfList A l.neg) (List.mem_map.2 ⟨l, hl, rfl⟩)
      exact (q16StateOfList_eq_one_iff A l.neg).1 hOne
  | literalCollision A l hConf =>
      have hPos := q16StateOfList_bool A l
      have hNeg := q16StateOfList_bool A l.neg
      have hBoth : q16StateOfList A l = q16One ∧ q16StateOfList A l.neg = q16One := by
        unfold q16ConflictDirect q16ReLU at hConf
        rcases hPos with h1 | h1 <;> rcases hNeg with h2 | h2 <;>
          rw [h1, h2] at hConf <;> unfold q16One at hConf
        · omega
        · omega
        · omega
        · exact ⟨h1, h2⟩
      exact UPConflict.contradictoryAssumptions A l
        ((q16StateOfList_eq_one_iff A l).1 hBoth.1)
        ((q16StateOfList_eq_one_iff A l.neg).1 hBoth.2)
  | unitImply A C u hC hu hNoDup hFire _ ih =>
      have hBool : ∀ v ∈ (C.filter (fun l => l != u)).map (fun l => q16StateOfList A l.neg), IsQ16Bool v := by
        intro v hv
        rcases List.mem_map.1 hv with ⟨l, _, rfl⟩
        exact q16StateOfList_bool A l.neg
      have hLen : ((C.filter (fun l => l != u)).map (fun l => q16StateOfList A l.neg)).length = C.length - 1 := by
        rw [List.length_map]
        exact length_filter_ne_of_nodup C u hNoDup hu
      have hk : 1 ≤ C.length := List.length_pos_of_mem hu
      have hAllOne := (q16_clause_neuron_exact C.length _ hBool hLen hk).1 hFire
      apply UPConflict.unitProp A C u hC hu
      · intro l hl hNe
        have hMemFilt : l ∈ C.filter (fun x => x != u) :=
          List.mem_filter.2 ⟨hl, bne_iff_ne.2 hNe⟩
        have hOne := hAllOne (q16StateOfList A l.neg) (List.mem_map.2 ⟨l, hMemFilt, rfl⟩)
        exact (q16StateOfList_eq_one_iff A l.neg).1 hOne
      · exact ih

private theorem validQ16NeuralRUPProof_to_validRUPProof {F : CNF} {P : List Clause}
    (h : ValidQ16NeuralRUPProof F P) : ValidRUPProof F P := by
  induction h with
  | nil F => exact ValidRUPProof.nil F
  | cons F C rest hStep _ ih =>
      exact ValidRUPProof.cons F C rest (q16NeuralUPConflict_to_upConflict hStep) ih

/--
Master Q16 Neural RUP Refutation Soundness Theorem:
If a CNF formula `F` and proof `P` deriving `[]` are accepted purely by iterated
Q16.16 ReLU neural unit-propagation passes (`ValidQ16NeuralRUPProof F P`), then `F`
is provably unsatisfiable (`¬ Satisfiable F`).
-/
theorem q16_neural_rup_refutation_unsat_sound
    {F : CNF} {P : List Clause}
    (hProof : ValidQ16NeuralRUPProof F P) (hEmpty : [] ∈ P) :
    ¬ Satisfiable F :=
  rup_proof_unsat_sound (validQ16NeuralRUPProof_to_validRUPProof hProof) hEmpty

/-! ## 4. Zero-LSB Orthogonal Direct-Sum Grafting -/

theorem orthogonal_direct_sum_graft_zero_interference
    {SIn AIn SOut AOut : Type}
    (baseSem : SIn → SOut) (algQ16 : AIn → AOut) (s : SIn) (a1 a2 : AIn) :
    (directSumGraftEval baseSem algQ16 (s, a1)).1 = baseSem s ∧
    (directSumGraftEval baseSem algQ16 (s, a1)).1 =
      (directSumGraftEval baseSem algQ16 (s, a2)).1 :=
  ⟨rfl, rfl⟩

/-! ## 5. Fixed-Weight Universal Binary-Attention Kronecker Gate Soundness (Tier 2) -/

private theorem q16BipolarProd_eq (a b : Int) (ha : IsQ16Bipolar a) (hb : IsQ16Bipolar b) :
    (a * b) / q16One = if a = b then q16One else -q16One := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> unfold q16One <;> decide

private theorem q16BipolarDot_le_len_mul
    (q k : List Int)
    (hq : ∀ v ∈ q, IsQ16Bipolar v) (hk : ∀ v ∈ k, IsQ16Bipolar v)
    (hLen : q.length = k.length) :
    q16BipolarDot q k ≤ (q.length : Int) * q16One := by
  induction q generalizing k with
  | nil =>
      cases k with
      | nil => simp [q16BipolarDot]
      | cons _ _ => cases hLen
  | cons a as ih =>
      cases k with
      | nil => cases hLen
      | cons b bs =>
          have ha := hq a (List.mem_cons_self ..)
          have hb := hk b (List.mem_cons_self ..)
          have hProd := q16BipolarProd_eq a b ha hb
          have hRest := ih bs
            (fun v hv => hq v (List.mem_cons_of_mem _ hv))
            (fun v hv => hk v (List.mem_cons_of_mem _ hv))
            (Nat.succ.inj hLen)
          simp only [q16BipolarDot, List.length_cons]
          rw [hProd]
          by_cases hab : a = b <;> simp only [hab, ↓reduceIte] <;> unfold q16One at * <;> omega

private theorem q16BipolarDot_eq_of_eq
    (q : List Int) (hq : ∀ v ∈ q, IsQ16Bipolar v) :
    q16BipolarDot q q = (q.length : Int) * q16One := by
  induction q with
  | nil => simp [q16BipolarDot]
  | cons a as ih =>
      have ha := hq a (List.mem_cons_self ..)
      have hProd := q16BipolarProd_eq a a ha ha
      have hRest := ih (fun v hv => hq v (List.mem_cons_of_mem _ hv))
      simp only [q16BipolarDot, List.length_cons]
      rw [hProd, hRest]
      simp only [↓reduceIte]
      unfold q16One; omega

private theorem q16BipolarDot_le_sub_two_of_ne
    (q k : List Int)
    (hq : ∀ v ∈ q, IsQ16Bipolar v) (hk : ∀ v ∈ k, IsQ16Bipolar v)
    (hLen : q.length = k.length) (hNe : q ≠ k) :
    q16BipolarDot q k ≤ ((q.length : Int) - 2) * q16One := by
  induction q generalizing k with
  | nil =>
      cases k with
      | nil => exact absurd rfl hNe
      | cons _ _ => cases hLen
  | cons a as ih =>
      cases k with
      | nil => cases hLen
      | cons b bs =>
          have ha := hq a (List.mem_cons_self ..)
          have hb := hk b (List.mem_cons_self ..)
          have hProd := q16BipolarProd_eq a b ha hb
          have hAs := fun v hv => hq v (List.mem_cons_of_mem _ hv)
          have hBs := fun v hv => hk v (List.mem_cons_of_mem _ hv)
          have hLenRest := Nat.succ.inj hLen
          simp only [q16BipolarDot, List.length_cons]
          rw [hProd]
          by_cases hab : a = b
          · subst hab
            have hRestNe : as ≠ bs := fun hEq => hNe (by rw [hEq])
            have hRest := ih bs hAs hBs hLenRest hRestNe
            simp only [↓reduceIte]
            unfold q16One at *; omega
          · have hRest := q16BipolarDot_le_len_mul as bs hAs hBs hLenRest
            simp only [hab, ↓reduceIte]
            unfold q16One at *; omega

/--
Fixed-Weight Universal Binary-Attention Kronecker Gate Soundness (Tier 2):
For any two bipolar Q16 code vectors `q, k ∈ {-65536, +65536}^d` (`d ≥ 1`),
`ReLU(dot_Q16(q, k) - (d - 1) * 65536) = 65536` iff `q = k`, and `0` otherwise.
-/
theorem universal_binary_attn_kronecker_exact
    (q k : List Int)
    (hq : ∀ v ∈ q, IsQ16Bipolar v)
    (hk : ∀ v ∈ k, IsQ16Bipolar v)
    (hLen : q.length = k.length) (hPos : 1 ≤ q.length) :
    q16BinaryAttnGate q.length q k = if q = k then q16One else 0 := by
  have _ := hPos
  unfold q16BinaryAttnGate q16ReLU
  by_cases hEq : q = k
  · subst hEq
    rw [q16BipolarDot_eq_of_eq q hq]
    simp only [↓reduceIte]
    unfold q16One; omega
  · have hBound := q16BipolarDot_le_sub_two_of_ne q k hq hk hLen hEq
    simp only [hEq, ↓reduceIte]
    unfold q16One at *; omega

end Q16NeuralRUP

end VLMath
