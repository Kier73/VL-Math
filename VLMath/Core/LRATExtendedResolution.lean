import VLMath.Core.Stage30ComputationSoundness

/-!
# Exact DRAT / RAT, Cook's Extended Resolution, and Executable LRAT Proof-Checker Soundness

Advances the formal SAT / proof-carrying verification spine of `VL-Math` beyond Stage 30's pure
RUP (`VLMath.Core.Stage30ComputationSoundness`, `VLMath.Core.Stage30WitnessBridge`) to the full
**DRAT / Extended-Resolution / LRAT** proof system:

1. **Unit-Propagation Monotonicity, Chaining (`UPChain`), and Tautologies:**
   - `upConflict_mono`, `isRUP_mono`, `isRUP_of_subset`, `isRUP_of_tautology`
   - `UPChain.compose_conflict` & `UPChain.sound`: formalizes two-phase unit-propagation
     chaining (`A₀ ⊢_UP A₁` composed with `A₁ ++ B ⊢_UP ⊥` implies `A₀ ++ B ⊢_UP ⊥`).
2. **Resolution Asymmetric Tautology (RAT) & Flip-Model Equisatisfiability:**
   - `IsRAT F C p`: `p ∈ C` and for every `D ∈ F` with `p.neg ∈ D`,
     `IsRUP F (C ++ D.filter (· != p.neg))` (removing every duplicate occurrence of `p.neg`).
   - `isRAT_flip_satisfies`: if `σ ⊨ F` and `σ ⊭ C`, flipping `p.var` to `p.pos` satisfies `C :: F`.
   - `isRAT_preserves_satisfiable` & `isRAT_equisatisfiable`: exact equisatisfiability
     `Satisfiable (C :: F) ↔ Satisfiable F`, strictly generalizing RUP's model preservation.
   - `isRAT_of_isRUP` & `isRAT_of_fresh_pivot`: every non-empty RUP clause and every pure-pivot
     clause is RAT.
3. **Cook's Extended Resolution (Arbitrary-Arity & Binary Tseitin Gate Definitions via RAT):**
   - `extended_resolution_conj_equisatisfiable` & `tseitinConjClauses_eval_iff`:
     introducing a fresh variable `z ↔ ⋀_{l ∈ L} l` for ANY finite literal list `L` is a valid
     sequence of RAT steps and preserves exact satisfiability.
   - `extended_resolution_and_equisatisfiable`, `extended_resolution_or_equisatisfiable`,
     and `extended_resolution_xor_equisatisfiable`: exact Tseitin AND, OR, and XOR gate
     definitions proved equisatisfiable as RAT corollaries.
4. **Full DRAT Proof System Soundness (RUP + RAT + Clause Deletion):**
   - `ValidDRATProof`, `validDRATProof_preserves_satisfiable`, and `drat_proof_unsat_sound`:
     any valid interleaved sequence of RUP additions, RAT additions, and clause deletions deriving
     the empty clause `[]` certifies `¬ Satisfiable F`.
5. **Executable, Fail-Closed, Hint-Indexed LRAT Verifier Soundness (`checkLRAT_unsat_sound`):**
   - Clause-ID-only unit-propagation hints (`propagateLRATHints` automatically infers unit
     literals vs. conflicts via `findUnitOrConflict`, rejecting non-unit or trailing hints),
   - Full two-phase LRAT-RAT checking (`checkAllRATClauses`: checks EVERY active clause containing
     `p.neg`, supporting blocked/tautological resolvents via `hasContradiction` and explicit
     per-clause propagation hints `ratHints`, failing closed on missing or invalid hints),
   - Explicit clause deletion (`LRATStep.delete`),
   - Proved sound via pure kernel reduction (`rfl`) with 0 `sorry`, 0 `native_decide`,
     0 custom axioms.
-/

namespace VLMath

namespace LRATExtendedResolution

open Stage30ComputationSoundness

/-! ## 1. Unit-Propagation Monotonicity, Chaining (`UPChain`), and Tautologies -/

/-- Unit-propagation conflict is monotone under formula extension and assumption extension. -/
theorem upConflict_mono {F F' : CNF} {A A' : List Lit}
    (hF : ∀ C ∈ F, C ∈ F') (hA : ∀ l ∈ A, l ∈ A')
    (hConf : UPConflict F A) : UPConflict F' A' := by
  induction hConf generalizing A' with
  | directConflict A C hC hAllFalse =>
      exact UPConflict.directConflict A' C (hF C hC) (fun l hl => hA l.neg (hAllFalse l hl))
  | contradictoryAssumptions A l h1 h2 =>
      exact UPConflict.contradictoryAssumptions A' l (hA l h1) (hA l.neg h2)
  | unitProp A C u hC hu hOthersFalse _ ih =>
      apply UPConflict.unitProp A' C u (hF C hC) hu (fun l hl hNe => hA l.neg (hOthersFalse l hl hNe))
      apply ih
      intro l hl
      rcases List.mem_cons.1 hl with rfl | hMem
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem u (hA l hMem)

/-- RUP entailment is monotone under formula weakening (`F ⊆ F'`). -/
theorem isRUP_mono {F F' : CNF} {C : Clause}
    (hF : ∀ D ∈ F, D ∈ F') (hRUP : IsRUP F C) : IsRUP F' C :=
  upConflict_mono hF (fun _ h => h) hRUP

/-- RUP entailment is monotone under clause weakening (`C ⊆ C'`). -/
theorem isRUP_of_subset {F : CNF} {C C' : Clause}
    (hSub : ∀ l ∈ C, l ∈ C') (hRUP : IsRUP F C) : IsRUP F C' := by
  refine upConflict_mono (fun _ h => h) ?_ hRUP
  intro x hx
  rcases List.mem_map.1 hx with ⟨l, hlC, rfl⟩
  exact List.mem_map.2 ⟨l, hSub l hlC, rfl⟩

/-- Every tautological clause (containing both `l` and `l.neg`) is trivially RUP for any `F`. -/
theorem isRUP_of_tautology (F : CNF) {C : Clause} {l : Lit}
    (h1 : l ∈ C) (h2 : l.neg ∈ C) : IsRUP F C := by
  have hm1 : l.neg ∈ C.map Lit.neg := List.mem_map.2 ⟨l, h1, rfl⟩
  have hm2 : l.neg.neg ∈ C.map Lit.neg := by
    rw [Lit.neg_neg]
    exact List.mem_map.2 ⟨l.neg, h2, Lit.neg_neg l⟩
  exact UPConflict.contradictoryAssumptions (C.map Lit.neg) l.neg hm1 hm2

/--
Inductive chain of sound unit-propagation extensions `A ⊢_UP A'` relative to formula `F`.
Models Phase 1 of an LRAT-RAT check, where RUP hints extend `¬C` to an implied assignment `A₁`.
-/
inductive UPChain (F : CNF) : List Lit → List Lit → Prop where
  | refl (A : List Lit) : UPChain F A A
  | step (A A' : List Lit) (C : Clause) (u : Lit)
      (hC : C ∈ F) (hu : u ∈ C)
      (hOthersFalse : ∀ l ∈ C, l ≠ u → l.neg ∈ A)
      (hRest : UPChain F (u :: A) A') :
      UPChain F A A'

/--
Composing a unit-propagation chain `A ⊢_UP A'` with a downstream conflict from `A' ++ B`
yields a conflict directly from `A ++ B`.
-/
theorem UPChain.compose_conflict {F : CNF} {A A' B : List Lit}
    (hChain : UPChain F A A') (hConf : UPConflict F (A' ++ B)) :
    UPConflict F (A ++ B) := by
  induction hChain with
  | refl _ => exact hConf
  | step A _ C u hC hu hOthers _ ih =>
      exact UPConflict.unitProp (A ++ B) C u hC hu
        (fun l hl hNe => List.mem_append.2 (Or.inl (hOthers l hl hNe)))
        (ih hConf)

/-- Every assignment satisfying `F` and `A` also satisfies every literal derived in `UPChain F A A'`. -/
theorem UPChain.sound {F : CNF} {A A' : List Lit}
    (hChain : UPChain F A A') (σ : Assign)
    (hF : evalCNF σ F = true) (hA : ∀ l ∈ A, evalLit σ l = true) :
    ∀ l ∈ A', evalLit σ l = true := by
  induction hChain with
  | refl _ => exact hA
  | step A _ C u hC hu hOthers _ ih =>
      have huTrue : evalLit σ u = true := by
        have hCsat := (evalCNF_eq_true_iff σ F).1 hF C hC
        rcases (evalClause_eq_true_iff σ C).1 hCsat with ⟨l, hlC, hlTrue⟩
        by_cases hlu : l = u
        · rw [← hlu]; exact hlTrue
        · have hNegTrue := hA l.neg (hOthers l hlC hlu)
          rw [evalLit_neg, hlTrue] at hNegTrue
          cases hNegTrue
      apply ih
      intro l hl
      rcases List.mem_cons.1 hl with rfl | hMem
      · exact huTrue
      · exact hA l hMem

/-! ## 2. Resolution Asymmetric Tautology (RAT) & Flip-Model Equisatisfiability -/

/-- Flip assignment `σ` on the single variable `p.var` so that literal `p` evaluates to `true`. -/
def flipAssign (σ : Assign) (p : Lit) : Assign :=
  fun v => if v == p.var then p.pos else σ v

theorem evalLit_flipAssign_self (σ : Assign) (p : Lit) :
    evalLit (flipAssign σ p) p = true := by
  cases p with
  | mk v pos =>
      cases pos <;> simp [evalLit, flipAssign]

theorem evalLit_flipAssign_of_var_ne (σ : Assign) (p l : Lit) (hNe : l.var ≠ p.var) :
    evalLit (flipAssign σ p) l = evalLit σ l := by
  have hBeq : (l.var == p.var) = false := beq_false_of_ne hNe
  simp [evalLit, flipAssign, hBeq]

private theorem var_ne_of_evalLit_false_true_ne_neg
    (σ : Assign) (p l : Lit)
    (hpFalse : evalLit σ p = false)
    (hlTrue : evalLit σ l = true)
    (hlNeNeg : l ≠ p.neg) :
    l.var ≠ p.var := by
  intro hVar
  cases l with
  | mk lv lp =>
      cases p with
      | mk pv pp =>
          simp only at hVar
          subst hVar
          cases lp <;> cases pp
          · rw [hpFalse] at hlTrue; cases hlTrue
          · exact hlNeNeg rfl
          · exact hlNeNeg rfl
          · rw [hpFalse] at hlTrue; cases hlTrue

/--
Resolution Asymmetric Tautology (RAT):
Clause `C` is RAT with respect to formula `F` on pivot literal `p` iff `p ∈ C` and for every
clause `D ∈ F` containing `p.neg`, the resolvent `C ++ D.filter (· != p.neg)` (with all
occurrences of `p.neg` removed from `D`) is a RUP consequence of `F`.
-/
def IsRAT (F : CNF) (C : Clause) (p : Lit) : Prop :=
  p ∈ C ∧ ∀ D ∈ F, p.neg ∈ D → IsRUP F (C ++ D.filter (fun l => l != p.neg))

/-- Every non-empty RUP clause `C` is automatically RAT on any pivot `p ∈ C`. -/
theorem isRAT_of_isRUP {F : CNF} {C : Clause} {p : Lit}
    (hp : p ∈ C) (hRUP : IsRUP F C) : IsRAT F C p := by
  refine ⟨hp, ?_⟩
  intro D _ _
  exact isRUP_of_subset (fun l hl => List.mem_append.2 (Or.inl hl)) hRUP

/-- Pure-literal / fresh-pivot RAT rule: if `p.neg` occurs nowhere in `F`, any clause containing `p` is RAT. -/
theorem isRAT_of_fresh_pivot {F : CNF} {C : Clause} {p : Lit}
    (hp : p ∈ C) (hNoNeg : ∀ D ∈ F, p.neg ∉ D) : IsRAT F C p :=
  ⟨hp, fun D hD hMem => False.elim (hNoNeg D hD hMem)⟩

/-- Computable Boolean membership test for literals. -/
def litMem (l : Lit) : List Lit → Bool
  | [] => false
  | x :: xs => if x == l then true else litMem l xs

theorem litMem_sound {l : Lit} {A : List Lit} (h : litMem l A = true) : l ∈ A := by
  induction A with
  | nil => cases h
  | cons x xs ih =>
      unfold litMem at h
      cases hEq : (x == l) with
      | true =>
          have hx : x = l := eq_of_beq hEq
          subst hx
          exact List.mem_cons_self ..
      | false =>
          rw [hEq] at h
          exact List.mem_cons_of_mem x (ih h)

theorem litMem_complete {l : Lit} {A : List Lit} (h : l ∈ A) : litMem l A = true := by
  induction A with
  | nil => cases h
  | cons x xs ih =>
      unfold litMem
      rcases List.mem_cons.1 h with rfl | hMem
      · simp
      · cases hEq : (x == l) with
        | true => rfl
        | false => exact ih hMem

/--
RAT Witness-Flipping Lemma:
If `σ` satisfies `F` but falsifies a RAT clause `C` (on pivot `p`), then flipping `p.var` to
`p.pos` produces a model `flipAssign σ p` satisfying BOTH `C` and every clause of `F`.
-/
theorem isRAT_flip_satisfies {F : CNF} {C : Clause} {p : Lit}
    (hRAT : IsRAT F C p) (σ : Assign)
    (hF : evalCNF σ F = true) (hCFalse : evalClause σ C = false) :
    evalCNF (flipAssign σ p) (C :: F) = true := by
  have hpFalse : evalLit σ p = false := by
    cases hpv : evalLit σ p with
    | false => rfl
    | true =>
        have hSat : evalClause σ C = true := (evalClause_eq_true_iff σ C).2 ⟨p, hRAT.1, hpv⟩
        rw [hCFalse] at hSat
        cases hSat
  rw [evalCNF_eq_true_iff]
  intro D hD
  rcases List.mem_cons.1 hD with rfl | hDF
  · exact (evalClause_eq_true_iff (flipAssign σ p) D).2 ⟨p, hRAT.1, evalLit_flipAssign_self σ p⟩
  · cases hNegMem : litMem p.neg D with
    | true =>
        have hNegInD : p.neg ∈ D := litMem_sound hNegMem
        have hResRUP : IsRUP F (C ++ D.filter (fun l => l != p.neg)) := hRAT.2 D hDF hNegInD
        have hResSat : evalClause σ (C ++ D.filter (fun l => l != p.neg)) = true :=
          isRUP_sound hResRUP σ hF
        rcases (evalClause_eq_true_iff σ _).1 hResSat with ⟨l, hlRes, hlTrue⟩
        rcases List.mem_append.1 hlRes with hlC | hlFilt
        · have hCSat : evalClause σ C = true := (evalClause_eq_true_iff σ C).2 ⟨l, hlC, hlTrue⟩
          rw [hCFalse] at hCSat
          cases hCSat
        · rcases List.mem_filter.1 hlFilt with ⟨hlD, hlBne⟩
          have hlNeNeg : l ≠ p.neg := bne_iff_ne.1 hlBne
          have hVarNe := var_ne_of_evalLit_false_true_ne_neg σ p l hpFalse hlTrue hlNeNeg
          refine (evalClause_eq_true_iff (flipAssign σ p) D).2 ⟨l, hlD, ?_⟩
          rw [evalLit_flipAssign_of_var_ne σ p l hVarNe]
          exact hlTrue
    | false =>
        have hNegNotInD : p.neg ∉ D := fun hIn => by
          have ht := litMem_complete hIn
          rw [hNegMem] at ht
          cases ht
        have hDSat : evalClause σ D = true := (evalCNF_eq_true_iff σ F).1 hF D hDF
        rcases (evalClause_eq_true_iff σ D).1 hDSat with ⟨l, hlD, hlTrue⟩
        have hlNeNeg : l ≠ p.neg := fun hEq => hNegNotInD (hEq ▸ hlD)
        have hVarNe := var_ne_of_evalLit_false_true_ne_neg σ p l hpFalse hlTrue hlNeNeg
        refine (evalClause_eq_true_iff (flipAssign σ p) D).2 ⟨l, hlD, ?_⟩
        rw [evalLit_flipAssign_of_var_ne σ p l hVarNe]
        exact hlTrue

/-- Adding a RAT clause preserves satisfiability. -/
theorem isRAT_preserves_satisfiable {F : CNF} {C : Clause} {p : Lit}
    (hRAT : IsRAT F C p) (hSat : Satisfiable F) : Satisfiable (C :: F) := by
  rcases hSat with ⟨σ, hF⟩
  cases hC : evalClause σ C with
  | true =>
      refine ⟨σ, (evalCNF_eq_true_iff σ (C :: F)).2 ?_⟩
      intro D hD
      rcases List.mem_cons.1 hD with rfl | hDF
      · exact hC
      · exact (evalCNF_eq_true_iff σ F).1 hF D hDF
  | false =>
      exact ⟨flipAssign σ p, isRAT_flip_satisfies hRAT σ hF hC⟩

/--
Master RAT Equisatisfiability Theorem:
Every RAT addition yields an equisatisfiable CNF formula: `Satisfiable (C :: F) ↔ Satisfiable F`.
-/
theorem isRAT_equisatisfiable {F : CNF} {C : Clause} {p : Lit}
    (hRAT : IsRAT F C p) :
    Satisfiable (C :: F) ↔ Satisfiable F := by
  constructor
  · rintro ⟨σ, hCF⟩
    refine ⟨σ, (evalCNF_eq_true_iff σ F).2 ?_⟩
    intro D hD
    exact (evalCNF_eq_true_iff σ (C :: F)).1 hCF D (List.mem_cons_of_mem C hD)
  · exact isRAT_preserves_satisfiable hRAT

/-! ## 3. Cook's Extended Resolution (Arbitrary-Arity & Binary Tseitin Definitions via RAT) -/

/-- Variable `v` does not occur anywhere in CNF formula `F`. -/
def VarFreshIn (v : Nat) (F : CNF) : Prop :=
  ∀ C ∈ F, ∀ l ∈ C, l.var ≠ v

/-- Auxiliary Tseitin implication clauses `z → l` (`[¬z, l]`) for each `l ∈ L`. -/
def tseitinConjImplies (z : Nat) : List Lit → CNF
  | [] => []
  | l :: rest => [⟨z, false⟩, l] :: tseitinConjImplies z rest

/-- Complete Tseitin conjunction definition clauses encoding `z ↔ ⋀_{l ∈ L} l`. -/
def tseitinConjClauses (z : Nat) (L : List Lit) : CNF :=
  (⟨z, true⟩ :: L.map Lit.neg) :: tseitinConjImplies z L

private theorem tseitinConjImplies_mem_iff {z : Nat} {L : List Lit} {D : Clause} :
    D ∈ tseitinConjImplies z L ↔ ∃ l ∈ L, D = [⟨z, false⟩, l] := by
  induction L with
  | nil =>
      simp [tseitinConjImplies]
  | cons a rest ih =>
      simp only [tseitinConjImplies, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨l, hl, rfl⟩)
        · exact ⟨a, Or.inl rfl, rfl⟩
        · exact ⟨l, Or.inr hl, rfl⟩
      · rintro ⟨l, rfl | hl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨l, hl, rfl⟩

private theorem tseitinConjImplies_no_pos (z : Nat) (L : List Lit)
    (hFreshL : ∀ l ∈ L, l.var ≠ z) :
    ∀ D ∈ tseitinConjImplies z L, ⟨z, true⟩ ∉ D := by
  intro D hD hPos
  rcases tseitinConjImplies_mem_iff.1 hD with ⟨l, hl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hPos
  rcases hPos with h1 | h2
  · cases h1
  · exact hFreshL l hl (congrArg Lit.var h2.symm)

private theorem tseitinConjImplies_equisatisfiable {F : CNF} {z : Nat} {L : List Lit}
    (hFreshF : VarFreshIn z F) (hFreshL : ∀ l ∈ L, l.var ≠ z) :
    Satisfiable (tseitinConjImplies z L ++ F) ↔ Satisfiable F := by
  induction L with
  | nil => simp [tseitinConjImplies]
  | cons a rest ih =>
      have hRestFresh : ∀ l ∈ rest, l.var ≠ z := fun l hl => hFreshL l (List.mem_cons_of_mem a hl)
      have hRAT : IsRAT (tseitinConjImplies z rest ++ F) [⟨z, false⟩, a] ⟨z, false⟩ := by
        apply isRAT_of_fresh_pivot (List.mem_cons_self ..)
        intro D hD hPos
        rcases List.mem_append.1 hD with hInImp | hInF
        · exact tseitinConjImplies_no_pos z rest hRestFresh D hInImp hPos
        · exact hFreshF D hInF ⟨z, true⟩ hPos rfl
      change Satisfiable ([⟨z, false⟩, a] :: (tseitinConjImplies z rest ++ F)) ↔ Satisfiable F
      exact (isRAT_equisatisfiable hRAT).trans (ih hRestFresh)

private theorem exists_false_of_not_all_evalLit (σ : Assign) (L : List Lit)
    (hNotAll : ¬ ∀ l ∈ L, evalLit σ l = true) :
    ∃ l ∈ L, evalLit σ l = false := by
  induction L with
  | nil =>
      exfalso
      apply hNotAll
      intro l hl
      cases hl
  | cons a rest ih =>
      cases ha : evalLit σ a with
      | false => exact ⟨a, List.mem_cons_self .., ha⟩
      | true =>
          have hNotRest : ¬ ∀ l ∈ rest, evalLit σ l = true := by
            intro hR
            apply hNotAll
            intro l hl
            rcases List.mem_cons.1 hl with rfl | hm
            · exact ha
            · exact hR l hm
          rcases ih hNotRest with ⟨l, hl, hlF⟩
          exact ⟨l, List.mem_cons_of_mem a hl, hlF⟩

/--
Exact Semantic Characterization of Arbitrary-Arity Tseitin Conjunction Clauses:
`σ` satisfies `tseitinConjClauses z L` iff `σ z = true ↔ ∀ l ∈ L, evalLit σ l = true`.
-/
theorem tseitinConjClauses_eval_iff (σ : Assign) (z : Nat) (L : List Lit) :
    evalCNF σ (tseitinConjClauses z L) = true ↔
      (σ z = true ↔ ∀ l ∈ L, evalLit σ l = true) := by
  rw [evalCNF_eq_true_iff]
  constructor
  · intro hAll
    constructor
    · intro hz l hl
      have hImpMem : [⟨z, false⟩, l] ∈ tseitinConjClauses z L :=
        List.mem_cons_of_mem _ (tseitinConjImplies_mem_iff.2 ⟨l, hl, rfl⟩)
      have hSat := hAll _ hImpMem
      rcases (evalClause_eq_true_iff σ _).1 hSat with ⟨x, hx, hxTrue⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp [evalLit, hz] at hxTrue
      · exact hxTrue
    · intro hL
      have hMainSat := hAll (⟨z, true⟩ :: L.map Lit.neg) (List.mem_cons_self ..)
      rcases (evalClause_eq_true_iff σ _).1 hMainSat with ⟨x, hx, hxTrue⟩
      rcases List.mem_cons.1 hx with rfl | hInMap
      · simpa [evalLit] using hxTrue
      · rcases List.mem_map.1 hInMap with ⟨l, hl, rfl⟩
        rw [evalLit_neg, hL l hl] at hxTrue
        cases hxTrue
  · intro hIff D hD
    rcases List.mem_cons.1 hD with rfl | hInImp
    · cases hz : σ z with
      | true =>
          exact (evalClause_eq_true_iff σ _).2 ⟨⟨z, true⟩, List.mem_cons_self .., by simp [evalLit, hz]⟩
      | false =>
          have hNotAll : ¬ ∀ l ∈ L, evalLit σ l = true := by
            intro hAllL
            have hzT := hIff.2 hAllL
            rw [hz] at hzT
            cases hzT
          rcases exists_false_of_not_all_evalLit σ L hNotAll with ⟨l, hl, hlFalse⟩
          refine (evalClause_eq_true_iff σ _).2 ⟨l.neg, List.mem_cons_of_mem _ (List.mem_map.2 ⟨l, hl, rfl⟩), ?_⟩
          rw [evalLit_neg, hlFalse]; rfl
    · rcases tseitinConjImplies_mem_iff.1 hInImp with ⟨l, hl, rfl⟩
      cases hz : σ z with
      | false =>
          exact (evalClause_eq_true_iff σ _).2 ⟨⟨z, false⟩, List.mem_cons_self .., by simp [evalLit, hz]⟩
      | true =>
          exact (evalClause_eq_true_iff σ _).2
            ⟨l, List.mem_cons_of_mem _ (List.mem_cons_self ..), hIff.1 hz l hl⟩

/--
Master Cook Extended-Resolution Theorem (Arbitrary-Arity Tseitin Conjunction via RAT):
Adjoining the `|L| + 1` definition clauses for `z ↔ ⋀_{l ∈ L} l` (with `z` fresh in `F` and `L`)
is a sequence of RAT additions and preserves exact satisfiability.
-/
theorem extended_resolution_conj_equisatisfiable {F : CNF} {z : Nat} {L : List Lit}
    (hFreshF : VarFreshIn z F) (hFreshL : ∀ l ∈ L, l.var ≠ z) :
    Satisfiable (tseitinConjClauses z L ++ F) ↔ Satisfiable F := by
  let F1 := tseitinConjImplies z L ++ F
  have hMainRAT : IsRAT F1 (⟨z, true⟩ :: L.map Lit.neg) ⟨z, true⟩ := by
    refine ⟨List.mem_cons_self .., ?_⟩
    intro D hD hNegInD
    rcases List.mem_append.1 hD with hInImp | hInF
    · rcases tseitinConjImplies_mem_iff.1 hInImp with ⟨l, hl, rfl⟩
      have hlNe : l ≠ ⟨z, false⟩ := fun hEq => hFreshL l hl (congrArg Lit.var hEq)
      have hlInFilt : l ∈ ([⟨z, false⟩, l].filter (fun x => x != ⟨z, false⟩)) := by
        apply List.mem_filter.2
        exact ⟨List.mem_cons_of_mem _ (List.mem_cons_self ..), bne_iff_ne.2 hlNe⟩
      have hlInRes : l ∈ (⟨z, true⟩ :: L.map Lit.neg) ++ ([⟨z, false⟩, l].filter (fun x => x != ⟨z, false⟩)) :=
        List.mem_append.2 (Or.inr hlInFilt)
      have hlNegInRes : l.neg ∈ (⟨z, true⟩ :: L.map Lit.neg) ++ ([⟨z, false⟩, l].filter (fun x => x != ⟨z, false⟩)) :=
        List.mem_append.2 (Or.inl (List.mem_cons_of_mem _ (List.mem_map.2 ⟨l, hl, rfl⟩)))
      exact isRUP_of_tautology F1 hlInRes hlNegInRes
    · exact False.elim (hFreshF D hInF ⟨z, false⟩ hNegInD rfl)
  change Satisfiable ((⟨z, true⟩ :: L.map Lit.neg) :: F1) ↔ Satisfiable F
  exact (isRAT_equisatisfiable hMainRAT).trans (tseitinConjImplies_equisatisfiable hFreshF hFreshL)

/-- Binary Tseitin AND definition clauses (`z ↔ a ∧ b`). -/
def tseitinAndClauses (z : Nat) (a b : Lit) : CNF :=
  tseitinConjClauses z [a, b]

/-- Binary Tseitin AND gate (`z ↔ a ∧ b`) exact equisatisfiability (Cook's Extended Resolution). -/
theorem extended_resolution_and_equisatisfiable {F : CNF} {z : Nat} {a b : Lit}
    (hFreshF : VarFreshIn z F) (ha : a.var ≠ z) (hb : b.var ≠ z) :
    Satisfiable (tseitinAndClauses z a b ++ F) ↔ Satisfiable F := by
  apply extended_resolution_conj_equisatisfiable hFreshF
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact ha
  · exact hb

theorem tseitinAndClauses_eval_iff (σ : Assign) (z : Nat) (a b : Lit) :
    evalCNF σ (tseitinAndClauses z a b) = true ↔ σ z = (evalLit σ a && evalLit σ b) := by
  rw [tseitinAndClauses, tseitinConjClauses_eval_iff]
  cases hz : σ z <;> cases ha : evalLit σ a <;> cases hb : evalLit σ b <;> simp [ha, hb]

/-- Binary Tseitin OR definition clauses (`z ↔ a ∨ b`). -/
def tseitinOrClauses (z : Nat) (a b : Lit) : CNF :=
  [[⟨z, false⟩, a, b], [⟨z, true⟩, a.neg], [⟨z, true⟩, b.neg]]

theorem tseitinOrClauses_eval_iff (σ : Assign) (z : Nat) (a b : Lit) :
    evalCNF σ (tseitinOrClauses z a b) = true ↔ σ z = (evalLit σ a || evalLit σ b) := by
  simp only [tseitinOrClauses, evalCNF, evalClause, List.all_cons, List.all_nil, List.any_cons,
    List.any_nil, evalLit_neg, Bool.or_false, Bool.and_true]
  cases hz : σ z <;> cases ha : evalLit σ a <;> cases hb : evalLit σ b <;>
    simp [evalLit, hz]

/-- Binary Tseitin OR gate (`z ↔ a ∨ b`) exact equisatisfiability via 3 iterated RAT steps. -/
theorem extended_resolution_or_equisatisfiable {F : CNF} {z : Nat} {a b : Lit}
    (hFreshF : VarFreshIn z F) (ha : a.var ≠ z) (hb : b.var ≠ z) :
    Satisfiable (tseitinOrClauses z a b ++ F) ↔ Satisfiable F := by
  have h1 : IsRAT F [⟨z, true⟩, b.neg] ⟨z, true⟩ := by
    apply isRAT_of_fresh_pivot (List.mem_cons_self ..)
    intro D hD hMem
    exact hFreshF D hD ⟨z, false⟩ hMem rfl
  let F1 := [⟨z, true⟩, b.neg] :: F
  have h2 : IsRAT F1 [⟨z, true⟩, a.neg] ⟨z, true⟩ := by
    apply isRAT_of_fresh_pivot (List.mem_cons_self ..)
    intro D hD hMem
    rcases List.mem_cons.1 hD with rfl | hDF
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with hEq | hEq
      · cases hEq
      · exact hb (by simpa [Lit.neg] using congrArg Lit.var hEq.symm)
    · exact hFreshF D hDF ⟨z, false⟩ hMem rfl
  let F2 := [⟨z, true⟩, a.neg] :: F1
  have h3 : IsRAT F2 [⟨z, false⟩, a, b] ⟨z, false⟩ := by
    refine ⟨List.mem_cons_self .., ?_⟩
    intro D hD hMem
    rcases List.mem_cons.1 hD with rfl | hRest
    · have haNe : a.neg ≠ ⟨z, true⟩ := fun hEq => ha (by simpa [Lit.neg] using congrArg Lit.var hEq)
      have hm1 : a ∈ [⟨z, false⟩, a, b] ++ ([⟨z, true⟩, a.neg].filter (fun x => x != ⟨z, true⟩)) :=
        List.mem_append.2 (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      have hm2 : a.neg ∈ [⟨z, false⟩, a, b] ++ ([⟨z, true⟩, a.neg].filter (fun x => x != ⟨z, true⟩)) :=
        List.mem_append.2 (Or.inr (List.mem_filter.2
          ⟨List.mem_cons_of_mem _ (List.mem_cons_self ..), bne_iff_ne.2 haNe⟩))
      exact isRUP_of_tautology F2 hm1 hm2
    · rcases List.mem_cons.1 hRest with rfl | hDF
      · have hbNe : b.neg ≠ ⟨z, true⟩ := fun hEq => hb (by simpa [Lit.neg] using congrArg Lit.var hEq)
        have hm1 : b ∈ [⟨z, false⟩, a, b] ++ ([⟨z, true⟩, b.neg].filter (fun x => x != ⟨z, true⟩)) :=
          List.mem_append.2 (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
        have hm2 : b.neg ∈ [⟨z, false⟩, a, b] ++ ([⟨z, true⟩, b.neg].filter (fun x => x != ⟨z, true⟩)) :=
          List.mem_append.2 (Or.inr (List.mem_filter.2
            ⟨List.mem_cons_of_mem _ (List.mem_cons_self ..), bne_iff_ne.2 hbNe⟩))
        exact isRUP_of_tautology F2 hm1 hm2
      · exact False.elim (hFreshF D hDF ⟨z, true⟩ hMem rfl)
  change Satisfiable ([⟨z, false⟩, a, b] :: F2) ↔ Satisfiable F
  exact (isRAT_equisatisfiable h3).trans ((isRAT_equisatisfiable h2).trans (isRAT_equisatisfiable h1))

/-- Binary Tseitin XOR definition clauses (`z ↔ xor a b`). -/
def tseitinXorClauses (z : Nat) (a b : Lit) : CNF :=
  [ [⟨z, true⟩, a, b.neg],
    [⟨z, true⟩, a.neg, b],
    [⟨z, false⟩, a.neg, b.neg],
    [⟨z, false⟩, a, b] ]

theorem tseitinXorClauses_eval_iff (σ : Assign) (z : Nat) (a b : Lit) :
    evalCNF σ (tseitinXorClauses z a b) = true ↔ σ z = xor (evalLit σ a) (evalLit σ b) := by
  simp only [tseitinXorClauses, evalCNF, evalClause, List.all_cons, List.all_nil, List.any_cons,
    List.any_nil, evalLit_neg, Bool.or_false, Bool.and_true]
  cases hz : σ z <;> cases ha : evalLit σ a <;> cases hb : evalLit σ b <;>
    simp [evalLit, hz]

/--
Binary Tseitin XOR gate (`z ↔ a ⊕ b`) exact equisatisfiability via 4 iterated RAT steps.
-/
theorem extended_resolution_xor_equisatisfiable {F : CNF} {z : Nat} {a b : Lit}
    (hFreshF : VarFreshIn z F) (ha : a.var ≠ z) (hb : b.var ≠ z) :
    Satisfiable (tseitinXorClauses z a b ++ F) ↔ Satisfiable F := by
  have haNegNe : a.neg ≠ ⟨z, false⟩ := fun hEq => ha (by simpa [Lit.neg] using congrArg Lit.var hEq)
  have hbNegNe : b.neg ≠ ⟨z, false⟩ := fun hEq => hb (by simpa [Lit.neg] using congrArg Lit.var hEq)
  have haPosNe : a ≠ ⟨z, false⟩ := fun hEq => ha (congrArg Lit.var hEq)
  have hbPosNe : b ≠ ⟨z, false⟩ := fun hEq => hb (congrArg Lit.var hEq)
  have h1 : IsRAT F [⟨z, false⟩, a, b] ⟨z, false⟩ := by
    apply isRAT_of_fresh_pivot (List.mem_cons_self ..)
    intro D hD hMem
    exact hFreshF D hD ⟨z, true⟩ hMem rfl
  let F1 := [⟨z, false⟩, a, b] :: F
  have h2 : IsRAT F1 [⟨z, false⟩, a.neg, b.neg] ⟨z, false⟩ := by
    apply isRAT_of_fresh_pivot (List.mem_cons_self ..)
    intro D hD hMem
    rcases List.mem_cons.1 hD with rfl | hDF
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with hEq | hEq | hEq
      · cases hEq
      · exact ha (congrArg Lit.var hEq.symm)
      · exact hb (congrArg Lit.var hEq.symm)
    · exact hFreshF D hDF ⟨z, true⟩ hMem rfl
  let F2 := [⟨z, false⟩, a.neg, b.neg] :: F1
  have h3 : IsRAT F2 [⟨z, true⟩, a.neg, b] ⟨z, true⟩ := by
    refine ⟨List.mem_cons_self .., ?_⟩
    intro D hD hMem
    rcases List.mem_cons.1 hD with rfl | hRest
    · have hm1 : b ∈ [⟨z, true⟩, a.neg, b] ++ ([⟨z, false⟩, a.neg, b.neg].filter (fun x => x != ⟨z, false⟩)) :=
        List.mem_append.2 (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      have hm2 : b.neg ∈ [⟨z, true⟩, a.neg, b] ++ ([⟨z, false⟩, a.neg, b.neg].filter (fun x => x != ⟨z, false⟩)) :=
        List.mem_append.2 (Or.inr (List.mem_filter.2
          ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), bne_iff_ne.2 hbNegNe⟩))
      exact isRUP_of_tautology F2 hm1 hm2
    · rcases List.mem_cons.1 hRest with rfl | hDF
      · have hm1 : a ∈ [⟨z, true⟩, a.neg, b] ++ ([⟨z, false⟩, a, b].filter (fun x => x != ⟨z, false⟩)) :=
          List.mem_append.2 (Or.inr (List.mem_filter.2
            ⟨List.mem_cons_of_mem _ (List.mem_cons_self ..), bne_iff_ne.2 haPosNe⟩))
        have hm2 : a.neg ∈ [⟨z, true⟩, a.neg, b] ++ ([⟨z, false⟩, a, b].filter (fun x => x != ⟨z, false⟩)) :=
          List.mem_append.2 (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        exact isRUP_of_tautology F2 hm1 hm2
      · exact False.elim (hFreshF D hDF ⟨z, false⟩ hMem rfl)
  let F3 := [⟨z, true⟩, a.neg, b] :: F2
  have h4 : IsRAT F3 [⟨z, true⟩, a, b.neg] ⟨z, true⟩ := by
    refine ⟨List.mem_cons_self .., ?_⟩
    intro D hD hMem
    rcases List.mem_cons.1 hD with rfl | hRest1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with hEq | hEq | hEq
      · cases hEq
      · exact False.elim (ha (by simpa [Lit.neg] using congrArg Lit.var hEq.symm))
      · exact False.elim (hb (congrArg Lit.var hEq.symm))
    · rcases List.mem_cons.1 hRest1 with rfl | hRest2
      · have hm1 : a ∈ [⟨z, true⟩, a, b.neg] ++ ([⟨z, false⟩, a.neg, b.neg].filter (fun x => x != ⟨z, false⟩)) :=
          List.mem_append.2 (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        have hm2 : a.neg ∈ [⟨z, true⟩, a, b.neg] ++ ([⟨z, false⟩, a.neg, b.neg].filter (fun x => x != ⟨z, false⟩)) :=
          List.mem_append.2 (Or.inr (List.mem_filter.2
            ⟨List.mem_cons_of_mem _ (List.mem_cons_self ..), bne_iff_ne.2 haNegNe⟩))
        exact isRUP_of_tautology F3 hm1 hm2
      · rcases List.mem_cons.1 hRest2 with rfl | hDF
        · have hm1 : b ∈ [⟨z, true⟩, a, b.neg] ++ ([⟨z, false⟩, a, b].filter (fun x => x != ⟨z, false⟩)) :=
            List.mem_append.2 (Or.inr (List.mem_filter.2
              ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), bne_iff_ne.2 hbPosNe⟩))
          have hm2 : b.neg ∈ [⟨z, true⟩, a, b.neg] ++ ([⟨z, false⟩, a, b].filter (fun x => x != ⟨z, false⟩)) :=
            List.mem_append.2 (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
          exact isRUP_of_tautology F3 hm1 hm2
        · exact False.elim (hFreshF D hDF ⟨z, false⟩ hMem rfl)
  change Satisfiable ([⟨z, true⟩, a, b.neg] :: F3) ↔ Satisfiable F
  exact (isRAT_equisatisfiable h4).trans
    ((isRAT_equisatisfiable h3).trans
      ((isRAT_equisatisfiable h2).trans (isRAT_equisatisfiable h1)))

/-! ## 4. Full DRAT Proof System Soundness (RUP + RAT + Clause Deletion) -/

/-- A single step in a DRAT proof: RUP addition, RAT addition with explicit pivot, or clause deletion. -/
inductive DRATStep where
  | addRUP (C : Clause)
  | addRAT (C : Clause) (p : Lit)
  | delete (C : Clause)
  deriving DecidableEq, Repr

/-- Removing clauses from a satisfiable CNF formula always preserves satisfiability. -/
theorem subset_preserves_satisfiable {F F' : CNF}
    (hSub : ∀ C ∈ F', C ∈ F) (hSat : Satisfiable F) : Satisfiable F' := by
  rcases hSat with ⟨σ, hF⟩
  refine ⟨σ, (evalCNF_eq_true_iff σ F').2 ?_⟩
  intro C hC
  exact (evalCNF_eq_true_iff σ F).1 hF C (hSub C hC)

/-- A DRAT derivation from initial formula `F` to resulting clause database `F'`. -/
inductive ValidDRATProof : CNF → List DRATStep → CNF → Prop where
  | nil (F : CNF) : ValidDRATProof F [] F
  | addRUP {F F' : CNF} {C : Clause} {rest : List DRATStep}
      (hRUP : IsRUP F C)
      (hRest : ValidDRATProof (C :: F) rest F') :
      ValidDRATProof F (.addRUP C :: rest) F'
  | addRAT {F F' : CNF} {C : Clause} {p : Lit} {rest : List DRATStep}
      (hRAT : IsRAT F C p)
      (hRest : ValidDRATProof (C :: F) rest F') :
      ValidDRATProof F (.addRAT C p :: rest) F'
  | delete {F F' : CNF} {C : Clause} {rest : List DRATStep}
      (hRest : ValidDRATProof (F.filter (fun D => D != C)) rest F') :
      ValidDRATProof F (.delete C :: rest) F'

/-- Every valid DRAT derivation preserves satisfiability from initial formula `F` to final database `F'`. -/
theorem validDRATProof_preserves_satisfiable {F F' : CNF} {steps : List DRATStep}
    (hProof : ValidDRATProof F steps F') (hSat : Satisfiable F) :
    Satisfiable F' := by
  induction hProof with
  | nil _ => exact hSat
  | addRUP hRUP _ ih =>
      rcases hSat with ⟨σ, hF⟩
      apply ih
      refine ⟨σ, (evalCNF_eq_true_iff σ _).2 ?_⟩
      intro D hD
      rcases List.mem_cons.1 hD with rfl | hDF
      · exact isRUP_sound hRUP σ hF
      · exact (evalCNF_eq_true_iff σ _).1 hF D hDF
  | addRAT hRAT _ ih =>
      exact ih (isRAT_preserves_satisfiable hRAT hSat)
  | delete _ ih =>
      apply ih
      exact subset_preserves_satisfiable (fun D hD => (List.mem_filter.1 hD).1) hSat

/--
Master DRAT UNSAT Soundness Theorem:
If a valid DRAT proof (combining RUP, RAT, and clause deletions) reaches a database `F'`
containing the empty clause `[]`, then the original formula `F` is unsatisfiable.
-/
theorem drat_proof_unsat_sound {F F' : CNF} {steps : List DRATStep}
    (hProof : ValidDRATProof F steps F') (hEmpty : [] ∈ F') :
    ¬ Satisfiable F := by
  intro hSat
  rcases validDRATProof_preserves_satisfiable hProof hSat with ⟨σ, hF'⟩
  have hFalse : evalClause σ [] = true := (evalCNF_eq_true_iff σ F').1 hF' [] hEmpty
  rw [evalClause_nil] at hFalse
  cases hFalse

/-! ## 5. Executable, Fail-Closed, Hint-Indexed LRAT Proof Checker -/

/-- ID-indexed clause database mirroring standard LRAT clause tables. -/
abbrev ClauseDB := List (Nat × Clause)

/-- Canonical CNF semantics of a `ClauseDB`. -/
def dbToCNF (db : ClauseDB) : CNF :=
  db.map Prod.snd

/-- Look up a clause by its LRAT clause ID. -/
def dbLookup : ClauseDB → Nat → Option Clause
  | [], _ => none
  | (cid, C) :: rest, target => if cid == target then some C else dbLookup rest target

theorem dbLookup_mem_toCNF {db : ClauseDB} {cid : Nat} {C : Clause}
    (h : dbLookup db cid = some C) : C ∈ dbToCNF db := by
  induction db with
  | nil => cases h
  | cons entry rest ih =>
      rcases entry with ⟨eid, E⟩
      unfold dbLookup at h
      cases hEq : (eid == cid) with
      | true =>
          rw [hEq] at h
          simp only [ite_true, Option.some.injEq] at h
          subst h
          exact List.mem_cons_self ..
      | false =>
          rw [hEq] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          exact List.mem_cons_of_mem E (ih h)

/-- Computable Boolean membership test for natural numbers. -/
def natMem (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if y == x then true else natMem x ys

/-- Delete every clause whose ID appears in `ids`. -/
def dbDeleteIds (db : ClauseDB) (ids : List Nat) : ClauseDB :=
  db.filter (fun entry => !natMem entry.1 ids)

theorem dbDeleteIds_subset_toCNF (db : ClauseDB) (ids : List Nat) :
    ∀ C ∈ dbToCNF (dbDeleteIds db ids), C ∈ dbToCNF db := by
  intro C hC
  rcases List.mem_map.1 hC with ⟨entry, hEntry, rfl⟩
  have hInDb : entry ∈ db := (List.mem_filter.1 hEntry).1
  exact List.mem_map.2 ⟨entry, hInDb, rfl⟩

/-- Check whether active literal list `A` directly contains a complementary pair `l` and `l.neg`. -/
def hasContradiction : List Lit → Bool
  | [] => false
  | l :: rest => litMem l.neg rest || hasContradiction rest

theorem hasContradiction_sound {F : CNF} {A : List Lit}
    (h : hasContradiction A = true) : UPConflict F A := by
  induction A with
  | nil => cases h
  | cons l rest ih =>
      unfold hasContradiction at h
      cases h1 : litMem l.neg rest with
      | true =>
          exact UPConflict.contradictoryAssumptions (l :: rest) l
            (List.mem_cons_self ..) (List.mem_cons_of_mem l (litMem_sound h1))
      | false =>
          rw [h1] at h
          exact upConflict_mono (fun _ hC => hC) (fun _ hx => List.mem_cons_of_mem l hx) (ih h)

/-- Result of scanning a hinted clause under active assignment `A`. -/
inductive UnitResult where
  | conflict
  | unit (u : Lit)
  | nonUnit
  deriving DecidableEq, Repr

/-- Scan clause `C` under `A`, inferring whether it is falsified (`.conflict`), unit (`.unit u`), or non-unit. -/
def findUnitAux (A : List Lit) : Option Lit → Clause → UnitResult
  | none, [] => .conflict
  | some u, [] => .unit u
  | acc, l :: rest =>
      if litMem l.neg A then
        findUnitAux A acc rest
      else
        match acc with
        | none => findUnitAux A (some l) rest
        | some u =>
            if l == u then
              findUnitAux A (some u) rest
            else
              .nonUnit

def findUnitOrConflict (A : List Lit) (C : Clause) : UnitResult :=
  findUnitAux A none C

private theorem findUnitAux_some_ne_conflict (A : List Lit) (w : Lit) (C : Clause) :
    findUnitAux A (some w) C ≠ .conflict := by
  induction C with
  | nil => intro h; cases h
  | cons l rest ih =>
      unfold findUnitAux
      cases litMem l.neg A with
      | true => simpa using ih
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases (l == w) with
          | true => simpa using ih
          | false => intro h; cases h

private theorem findUnitAux_some_unit (A : List Lit) (w u : Lit) (C : Clause)
    (h : findUnitAux A (some w) C = .unit u) :
    u = w ∧ ∀ l ∈ C, l ≠ w → l.neg ∈ A := by
  induction C with
  | nil =>
      unfold findUnitAux at h
      cases h
      exact ⟨rfl, fun _ hl => by cases hl⟩
  | cons x rest ih =>
      unfold findUnitAux at h
      cases hx : litMem x.neg A with
      | true =>
          rw [hx] at h
          simp only [ite_true] at h
          rcases ih h with ⟨hu, hRest⟩
          refine ⟨hu, ?_⟩
          intro l hl hNe
          rcases List.mem_cons.1 hl with rfl | hMem
          · exact litMem_sound hx
          · exact hRest l hMem hNe
      | false =>
          rw [hx] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases hEq : (x == w) with
          | true =>
              rw [hEq] at h
              simp only [ite_true] at h
              have hxw : x = w := eq_of_beq hEq
              rcases ih h with ⟨hu, hRest⟩
              refine ⟨hu, ?_⟩
              intro l hl hNe
              rcases List.mem_cons.1 hl with rfl | hMem
              · exact absurd hxw hNe
              · exact hRest l hMem hNe
          | false =>
              rw [hEq] at h
              cases h

theorem findUnitOrConflict_conflict_sound {A : List Lit} {C : Clause}
    (h : findUnitOrConflict A C = .conflict) :
    ∀ l ∈ C, l.neg ∈ A := by
  unfold findUnitOrConflict at h
  induction C with
  | nil =>
      intro l hl; cases hl
  | cons x rest ih =>
      unfold findUnitAux at h
      cases hx : litMem x.neg A with
      | true =>
          rw [hx] at h
          simp only [ite_true] at h
          intro l hl
          rcases List.mem_cons.1 hl with rfl | hMem
          · exact litMem_sound hx
          · exact ih h l hMem
      | false =>
          rw [hx] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          exact False.elim (findUnitAux_some_ne_conflict A x rest h)

theorem findUnitOrConflict_unit_sound {A : List Lit} {C : Clause} {u : Lit}
    (h : findUnitOrConflict A C = .unit u) :
    u ∈ C ∧ ∀ l ∈ C, l ≠ u → l.neg ∈ A := by
  unfold findUnitOrConflict at h
  induction C with
  | nil =>
      unfold findUnitAux at h
      cases h
  | cons x rest ih =>
      unfold findUnitAux at h
      cases hx : litMem x.neg A with
      | true =>
          rw [hx] at h
          simp only [ite_true] at h
          rcases ih h with ⟨huRest, hOthers⟩
          refine ⟨List.mem_cons_of_mem x huRest, ?_⟩
          intro l hl hNe
          rcases List.mem_cons.1 hl with rfl | hMem
          · exact litMem_sound hx
          · exact hOthers l hMem hNe
      | false =>
          rw [hx] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          rcases findUnitAux_some_unit A x u rest h with ⟨rfl, hRest⟩
          refine ⟨List.mem_cons_self .., ?_⟩
          intro l hl hNe
          rcases List.mem_cons.1 hl with rfl | hMem
          · exact absurd rfl hNe
          · exact hRest l hMem hNe

/-- Result of propagating a clause-ID-only LRAT hint list under active assignment `A`. -/
inductive PropResult where
  | conflict
  | partialAssign (A : List Lit)
  | failed
  deriving DecidableEq, Repr

/--
Propagate an LRAT clause-ID hint list starting from `A`.
- Detects immediate contradiction in `A` when `hints = []` (tautology / blocked resolvent).
- On each clause ID `cid`, requires `cid` to exist in `db` and be either:
  - `.conflict` (must be the final hint, else fails closed), or
  - `.unit u` (extends `A` with `u` and continues).
- Fails closed on missing clause IDs, non-unit clauses, or trailing hints after conflict.
-/
def propagateLRATHints (db : ClauseDB) (A : List Lit) : List Nat → PropResult
  | [] =>
      if hasContradiction A then .conflict else .partialAssign A
  | cid :: rest =>
      if hasContradiction A then
        .failed
      else
        match dbLookup db cid with
        | none => .failed
        | some D =>
            match findUnitOrConflict A D with
            | .conflict => if rest.isEmpty then .conflict else .failed
            | .unit u => propagateLRATHints db (u :: A) rest
            | .nonUnit => .failed

theorem propagateLRATHints_conflict_sound {db : ClauseDB} {A : List Lit} {hints : List Nat}
    (h : propagateLRATHints db A hints = .conflict) :
    UPConflict (dbToCNF db) A := by
  induction hints generalizing A with
  | nil =>
      unfold propagateLRATHints at h
      cases hc : hasContradiction A with
      | true => exact hasContradiction_sound hc
      | false => rw [hc] at h; cases h
  | cons cid rest ih =>
      unfold propagateLRATHints at h
      cases hc : hasContradiction A with
      | true => rw [hc] at h; cases h
      | false =>
          rw [hc] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases hLook : dbLookup db cid with
          | none => rw [hLook] at h; cases h
          | some D =>
              rw [hLook] at h
              dsimp only at h
              cases hUnit : findUnitOrConflict A D with
              | nonUnit => rw [hUnit] at h; cases h
              | conflict =>
                  exact UPConflict.directConflict A D
                    (dbLookup_mem_toCNF hLook)
                    (findUnitOrConflict_conflict_sound hUnit)
              | unit u =>
                  rw [hUnit] at h
                  rcases findUnitOrConflict_unit_sound hUnit with ⟨hu, hOthers⟩
                  exact UPConflict.unitProp A D u
                    (dbLookup_mem_toCNF hLook) hu hOthers (ih h)

theorem propagateLRATHints_partial_sound {db : ClauseDB} {A A' : List Lit} {hints : List Nat}
    (h : propagateLRATHints db A hints = .partialAssign A') :
    UPChain (dbToCNF db) A A' := by
  induction hints generalizing A with
  | nil =>
      unfold propagateLRATHints at h
      cases hc : hasContradiction A with
      | true => rw [hc] at h; cases h
      | false =>
          rw [hc] at h
          simp only [Bool.false_eq_true, ↓reduceIte, PropResult.partialAssign.injEq] at h
          subst h
          exact UPChain.refl A
  | cons cid rest ih =>
      unfold propagateLRATHints at h
      cases hc : hasContradiction A with
      | true => rw [hc] at h; cases h
      | false =>
          rw [hc] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases hLook : dbLookup db cid with
          | none => rw [hLook] at h; cases h
          | some D =>
              rw [hLook] at h
              dsimp only at h
              cases hUnit : findUnitOrConflict A D with
              | nonUnit => rw [hUnit] at h; cases h
              | conflict =>
                  rw [hUnit] at h
                  cases hEmp : rest.isEmpty <;> simp [hEmp] at h
              | unit u =>
                  rw [hUnit] at h
                  rcases findUnitOrConflict_unit_sound hUnit with ⟨hu, hOthers⟩
                  exact UPChain.step A A' D u
                    (dbLookup_mem_toCNF hLook) hu hOthers (ih h)

/-- Look up the RAT resolution-check hints attached to a specific active clause ID `target`. -/
def lookupRatHints : List (Nat × List Nat) → Nat → Option (List Nat)
  | [], _ => none
  | (cid, hs) :: rest, target => if cid == target then some hs else lookupRatHints rest target

/--
Verify every clause `(did, D)` in `scan` that contains `p.neg`:
either the resolvent under `A1` is already contradictory (blocked by `A1` or tautological),
or `ratHints` provides a valid clause-ID propagation chain for `did` deriving conflict.
-/
def checkAllRATClauses (db : ClauseDB) (A1 : List Lit) (p : Lit)
    (ratHints : List (Nat × List Nat)) : ClauseDB → Bool
  | [] => true
  | (did, D) :: rest =>
      let okHead :=
        if litMem p.neg D then
          let D' := D.filter (fun l => l != p.neg)
          let ARes := A1 ++ D'.map Lit.neg
          if hasContradiction ARes then
            true
          else
            match lookupRatHints ratHints did with
            | none => false
            | some dHints =>
                match propagateLRATHints db ARes dHints with
                | .conflict => true
                | _ => false
        else
          true
      okHead && checkAllRATClauses db A1 p ratHints rest

private theorem checkAllRATClauses_sound {db scan : ClauseDB} {C : Clause} {A1 : List Lit}
    {p : Lit} {ratHints : List (Nat × List Nat)}
    (hChain : UPChain (dbToCNF db) (C.map Lit.neg) A1)
    (hCheck : checkAllRATClauses db A1 p ratHints scan = true) :
    ∀ D ∈ dbToCNF scan, p.neg ∈ D → IsRUP (dbToCNF db) (C ++ D.filter (fun l => l != p.neg)) := by
  induction scan with
  | nil =>
      intro D hD; cases hD
  | cons entry rest ih =>
      rcases entry with ⟨did, E⟩
      unfold checkAllRATClauses at hCheck
      dsimp only at hCheck
      cases hHead : (if litMem p.neg E then
          let D' := E.filter (fun l => l != p.neg)
          let ARes := A1 ++ D'.map Lit.neg
          if hasContradiction ARes then true
          else
            match lookupRatHints ratHints did with
            | none => false
            | some dHints =>
                match propagateLRATHints db ARes dHints with
                | .conflict => true
                | _ => false
        else true) with
      | false =>
          rw [hHead] at hCheck
          cases hCheck
      | true =>
          rw [hHead] at hCheck
          intro D hD hNegInD
          rcases List.mem_cons.1 hD with rfl | hInRest
          · have hLitTrue : litMem p.neg D = true := litMem_complete hNegInD
            rw [hLitTrue] at hHead
            simp only [ite_true] at hHead
            let D' := D.filter (fun l => l != p.neg)
            let ARes := A1 ++ D'.map Lit.neg
            have hConfRes : UPConflict (dbToCNF db) ARes := by
              cases hContra : hasContradiction ARes with
              | true => exact hasContradiction_sound hContra
              | false =>
                  rw [hContra] at hHead
                  simp only [Bool.false_eq_true, ↓reduceIte] at hHead
                  cases hRatLook : lookupRatHints ratHints did with
                  | none => rw [hRatLook] at hHead; cases hHead
                  | some dHints =>
                      rw [hRatLook] at hHead
                      dsimp only at hHead
                      cases hProp : propagateLRATHints db ARes dHints with
                      | conflict => exact propagateLRATHints_conflict_sound hProp
                      | partialAssign _ => rw [hProp] at hHead; cases hHead
                      | failed => rw [hProp] at hHead; cases hHead
            unfold IsRUP
            rw [List.map_append]
            exact hChain.compose_conflict hConfRes
          · exact ih hCheck D hInRest hNegInD

/-- One step in an executable LRAT proof trace (addition with RUP+RAT hints, or batch deletion). -/
inductive LRATStep where
  | add (id : Nat) (C : Clause) (rupHints : List Nat) (ratHints : List (Nat × List Nat))
  | delete (ids : List Nat)
  deriving DecidableEq, Repr

/--
Executable, fail-closed LRAT proof checker supporting:
- Clause-ID-only RUP hints (`propagateLRATHints`),
- Two-phase RAT checking across all active clauses (`checkAllRATClauses`),
- Explicit clause deletions (`LRATStep.delete`),
- Strict termination on empty-clause derivation `[]` (no trailing steps allowed).
-/
def checkLRAT (db : ClauseDB) : List LRATStep → Bool
  | [] => false
  | .delete ids :: rest =>
      checkLRAT (dbDeleteIds db ids) rest
  | .add id C rupHints ratHints :: rest =>
      match propagateLRATHints db (C.map Lit.neg) rupHints with
      | .failed => false
      | .conflict =>
          match C with
          | [] => ratHints.isEmpty && rest.isEmpty
          | _ =>
              if ratHints.isEmpty then
                checkLRAT ((id, C) :: db) rest
              else
                false
      | .partialAssign A1 =>
          match C with
          | [] => false
          | p :: _ =>
              if checkAllRATClauses db A1 p ratHints db then
                checkLRAT ((id, C) :: db) rest
              else
                false

/--
Master Executable LRAT Soundness Theorem:
Any initial clause database `db` and LRAT proof trace `steps` passing `checkLRAT db steps = true`
(verified by pure Lean 4 kernel reduction `rfl`) certifies `¬ Satisfiable (dbToCNF db)`.
Zero `sorry`, zero `native_decide`, zero custom axioms.
-/
theorem checkLRAT_unsat_sound {db : ClauseDB} {steps : List LRATStep}
    (h : checkLRAT db steps = true) :
    ¬ Satisfiable (dbToCNF db) := by
  induction steps generalizing db with
  | nil => cases h
  | cons step rest ih =>
      cases step with
      | delete ids =>
          unfold checkLRAT at h
          intro hSat
          exact ih h (subset_preserves_satisfiable (dbDeleteIds_subset_toCNF db ids) hSat)
      | add id C rupHints ratHints =>
          unfold checkLRAT at h
          cases hProp : propagateLRATHints db (C.map Lit.neg) rupHints with
          | failed => rw [hProp] at h; cases h
          | conflict =>
              rw [hProp] at h
              have hRUP : IsRUP (dbToCNF db) C := propagateLRATHints_conflict_sound hProp
              cases C with
              | nil =>
                  rintro ⟨σ, hSat⟩
                  have hFalse : evalClause σ [] = true := isRUP_sound hRUP σ hSat
                  rw [evalClause_nil] at hFalse
                  cases hFalse
              | cons l ls =>
                  cases hEmptyRat : ratHints.isEmpty with
                  | false => rw [hEmptyRat] at h; cases h
                  | true =>
                      rw [hEmptyRat] at h
                      simp only [ite_true] at h
                      rintro ⟨σ, hSat⟩
                      apply ih h
                      refine ⟨σ, (evalCNF_eq_true_iff σ ((l :: ls) :: dbToCNF db)).2 ?_⟩
                      intro D hD
                      rcases List.mem_cons.1 hD with rfl | hDF
                      · exact isRUP_sound hRUP σ hSat
                      · exact (evalCNF_eq_true_iff σ (dbToCNF db)).1 hSat D hDF
          | partialAssign A1 =>
              rw [hProp] at h
              dsimp only at h
              cases C with
              | nil => cases h
              | cons p ls =>
                  dsimp only at h
                  cases hAll : checkAllRATClauses db A1 p ratHints db with
                  | false => rw [hAll] at h; cases h
                  | true =>
                      rw [hAll] at h
                      simp only [ite_true] at h
                      have hChain : UPChain (dbToCNF db) ((p :: ls).map Lit.neg) A1 :=
                        propagateLRATHints_partial_sound hProp
                      have hRAT : IsRAT (dbToCNF db) (p :: ls) p :=
                        ⟨List.mem_cons_self .., checkAllRATClauses_sound hChain hAll⟩
                      intro hSat
                      exact ih h (isRAT_preserves_satisfiable hRAT hSat)

end LRATExtendedResolution

end VLMath
