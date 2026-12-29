import VLMath.Core.LRATExtendedResolution

/-!
# Examples & Kernel-Checked Certificates for DRAT / Extended Resolution / LRAT Soundness

Demonstrates non-vacuity, strict separation over RUP, positive kernel-checked LRAT proofs,
and negative fail-closed tamper-rejection checks (all proved constructively / by pure `rfl`,
zero `sorry`, zero `native_decide`, zero custom axioms):

1. `rat_strictly_stronger_than_rup`:
   Explicit non-pure RAT witness (`F = [[¬z, a], [¬z, b]]`, `C = [z, ¬a, ¬b]`, pivot `z` whose
   negation `¬z` occurs in EVERY clause of `F`) proving:
   `Satisfiable F ∧ IsRAT F C ⟨2, true⟩ ∧ ¬ IsRUP F C ∧ Satisfiable (C :: F)`.
2. `non_rup_rat_propagated_unsat`:
   Explicit 5-clause UNSAT formula where `[x₀]` is **provably NOT RUP** (`¬ IsRUP`), yet IS a
   genuine non-tautological RAT clause requiring multi-step unit propagation `ratHints = [(1, [2, 3])]`,
   followed by `LRATStep.delete [2, 3]` and empty-clause derivation — certified by `checkLRAT_unsat_sound rfl`.
3. `php32_lrat_rup_delete_unsat`:
   Real Pigeonhole Principle `PHP(3, 2)` (6 variables, 9 clauses) certified UNSAT via clause-ID-only
   LRAT hints and explicit clause deletion steps by `checkLRAT_unsat_sound rfl`.
4. `tseitin_er_lrat_unsat`:
   Real UNSAT proof exercising Cook's Extended Resolution (`z ↔ x₀ ∧ x₁` introduced via RAT inside
   `checkLRAT`, followed by clause deletion and RUP refutation) certified by `checkLRAT_unsat_sound rfl`.
5. Negative fail-closed tamper-rejection theorems (`rfl`):
   missing RAT hint, missing empty clause, bogus refutation of a satisfiable formula, reuse of a
   deleted clause ID, and trailing garbage hints after conflict all return `checkLRAT = false`.
-/

namespace VLMath.Examples.LRATExtendedResolution

open VLMath.Stage30ComputationSoundness
open VLMath.LRATExtendedResolution

private abbrev posLit (v : Nat) : Lit := ⟨v, true⟩
private abbrev negLit (v : Nat) : Lit := ⟨v, false⟩

/-! ## 1. Strict Expressiveness Separation: Non-Pure RAT vs. RUP -/

/-- `F_sep = [[¬x₂, x₀], [¬x₂, x₁]]` (every clause contains `¬x₂`). -/
def sepFormula : CNF :=
  [[negLit 2, posLit 0], [negLit 2, posLit 1]]

/-- `C_sep = [x₂, ¬x₀, ¬x₁]` (the 3rd Tseitin AND clause for `x₂ ↔ x₀ ∧ x₁`). -/
def sepClause : Clause :=
  [posLit 2, negLit 0, negLit 1]

/-- Model satisfying `sepFormula` (`x₀ = true, x₁ = true, x₂ = false`) while falsifying `sepClause`. -/
def sepModel : Assign
  | 0 => true
  | 1 => true
  | _ => false

/--
Strict Separation Theorem (`RAT ⊋ RUP`, non-pure witness):
`sepClause` is RAT on `sepFormula` with pivot `x₂` (even though `¬x₂` appears in EVERY clause
of `sepFormula`), `sepFormula` and `sepClause :: sepFormula` are both satisfiable, yet
`sepClause` is NOT RUP (`¬ IsRUP sepFormula sepClause`) because `sepModel` satisfies `sepFormula`
while falsifying `sepClause`.
-/
theorem rat_strictly_stronger_than_rup :
    Satisfiable sepFormula ∧
    IsRAT sepFormula sepClause (posLit 2) ∧
    ¬ IsRUP sepFormula sepClause ∧
    Satisfiable (sepClause :: sepFormula) := by
  have hSatF : Satisfiable sepFormula := ⟨sepModel, by decide⟩
  have hRAT : IsRAT sepFormula sepClause (posLit 2) := by
    refine ⟨List.mem_cons_self .., ?_⟩
    intro D hD _
    simp only [sepFormula, List.mem_cons, List.not_mem_nil, or_false] at hD
    rcases hD with rfl | rfl
    · exact isRUP_of_tautology sepFormula (l := posLit 0) (by decide) (by decide)
    · exact isRUP_of_tautology sepFormula (l := posLit 1) (by decide) (by decide)
  have hNotRUP : ¬ IsRUP sepFormula sepClause := by
    intro hRUP
    have hTrue : evalClause sepModel sepClause = true :=
      isRUP_sound hRUP sepModel (by decide)
    have hFalse : evalClause sepModel sepClause = false := by decide
    rw [hFalse] at hTrue
    cases hTrue
  have hSatExt : Satisfiable (sepClause :: sepFormula) :=
    isRAT_preserves_satisfiable hRAT hSatF
  exact ⟨hSatF, hRAT, hNotRUP, hSatExt⟩

/-! ## 2. Non-Tautological LRAT-RAT + Deletion Certificate (Provably Not RUP!) -/

/--
5-clause UNSAT database:
- (1) `[¬x₀, x₁]`
- (2) `[x₀, x₁, x₂]`
- (3) `[x₀, x₁, ¬x₂]`
- (4) `[¬x₁, x₃]`
- (5) `[¬x₁, ¬x₃]`

Clause `[x₀]` is NOT RUP (zero clauses become unit under `[¬x₀]`), yet IS RAT on pivot `x₀`
with non-tautological propagation hint `(1, [2, 3])`.
-/
def nonRupRatDB : ClauseDB :=
  [ (1, [negLit 0, posLit 1]),
    (2, [posLit 0, posLit 1, posLit 2]),
    (3, [posLit 0, posLit 1, negLit 2]),
    (4, [negLit 1, posLit 3]),
    (5, [negLit 1, negLit 3]) ]

/-- Proof that `[x₀]` is strictly NOT RUP on `nonRupRatDB`: no unit propagation step can fire from `[¬x₀]`. -/
theorem nonRupRat_unit_not_rup : ¬ IsRUP (dbToCNF nonRupRatDB) [posLit 0] := by
  intro hRUP
  cases hRUP with
  | directConflict _ C hC hAll =>
      simp only [dbToCNF, nonRupRatDB, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl | rfl | rfl | rfl
      · have h := hAll (posLit 1) (by decide); simp [Lit.neg] at h
      · have h := hAll (posLit 1) (by decide); simp [Lit.neg] at h
      · have h := hAll (posLit 1) (by decide); simp [Lit.neg] at h
      · have h := hAll (negLit 1) (by decide); simp [Lit.neg] at h
      · have h := hAll (negLit 1) (by decide); simp [Lit.neg] at h
  | contradictoryAssumptions _ l h1 h2 =>
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      subst h1
      cases h2
  | unitProp _ C u hC hu hOthers _ =>
      simp only [dbToCNF, nonRupRatDB, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl | rfl | rfl | rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · have h := hOthers (posLit 1) (by decide) (by decide); simp [Lit.neg] at h
        · have h := hOthers (negLit 0) (by decide) (by decide); simp [Lit.neg] at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · have h := hOthers (posLit 1) (by decide) (by decide); simp [Lit.neg] at h
        · have h := hOthers (posLit 2) (by decide) (by decide); simp [Lit.neg] at h
        · have h := hOthers (posLit 1) (by decide) (by decide); simp [Lit.neg] at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · have h := hOthers (posLit 1) (by decide) (by decide); simp [Lit.neg] at h
        · have h := hOthers (negLit 2) (by decide) (by decide); simp [Lit.neg] at h
        · have h := hOthers (posLit 1) (by decide) (by decide); simp [Lit.neg] at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · have h := hOthers (posLit 3) (by decide) (by decide); simp [Lit.neg] at h
        · have h := hOthers (negLit 1) (by decide) (by decide); simp [Lit.neg] at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · have h := hOthers (negLit 3) (by decide) (by decide); simp [Lit.neg] at h
        · have h := hOthers (negLit 1) (by decide) (by decide); simp [Lit.neg] at h

/-- Full LRAT proof: (6) RAT addition `[x₀]` with `ratHints = [(1, [2, 3])]`, delete `[2, 3]`, then derive `[]`. -/
def nonRupRatProof : List LRATStep :=
  [ .add 6 [posLit 0] [] [(1, [2, 3])],
    .delete [2, 3],
    .add 7 [] [6, 1, 4, 5] [] ]

theorem nonRupRat_lrat_unsat : ¬ Satisfiable (dbToCNF nonRupRatDB) :=
  checkLRAT_unsat_sound (db := nonRupRatDB) (steps := nonRupRatProof) rfl

/-! ## 3. Pigeonhole Principle `PHP(3, 2)` Certified by LRAT-RUP + Clause Deletion -/

/--
Pigeonhole Principle `PHP(3, 2)` (3 pigeons into 2 holes):
Variables `2*i + j` encode "pigeon `i` is in hole `j`".
-/
def php32DB : ClauseDB :=
  [ (1, [posLit 0, posLit 1]),
    (2, [posLit 2, posLit 3]),
    (3, [posLit 4, posLit 5]),
    (4, [negLit 0, negLit 2]),
    (5, [negLit 0, negLit 4]),
    (6, [negLit 2, negLit 4]),
    (7, [negLit 1, negLit 3]),
    (8, [negLit 1, negLit 5]),
    (9, [negLit 3, negLit 5]) ]

/--
LRAT proof of `PHP(3, 2)` UNSAT using clause-ID-only hints AND explicit deletion of clauses `[1, 7, 8]`:
- (10) `[x₀]` by RUP `[1, 7, 8, 2, 3, 6]`
- Delete clauses `[1, 7, 8]` (no longer needed once `x₀` is forced)
- (11) `[]` by RUP `[10, 4, 5, 2, 3, 9]`
-/
def php32LRATProof : List LRATStep :=
  [ .add 10 [posLit 0] [1, 7, 8, 2, 3, 6] [],
    .delete [1, 7, 8],
    .add 11 [] [10, 4, 5, 2, 3, 9] [] ]

theorem php32_lrat_rup_delete_unsat : ¬ Satisfiable (dbToCNF php32DB) :=
  checkLRAT_unsat_sound (db := php32DB) (steps := php32LRATProof) rfl

/-! ## 4. Cook Extended-Resolution (`z ↔ x₀ ∧ x₃`) + Deletion LRAT Proof of `PHP(3, 2)` -/

/--
Extended-Resolution LRAT proof of `PHP(3, 2)`:
1. Introduce fresh Tseitin variable `x₆ ↔ x₀ ∧ x₃` via three RAT steps:
   - (10) `[¬x₆, x₀]` (pure-pivot RAT)
   - (11) `[¬x₆, x₃]` (pure-pivot RAT)
   - (12) `[x₆, ¬x₀, ¬x₃]` (blocked-resolvent RAT against clauses 10 and 11)
2. Derive (13) `[¬x₆]` by RUP `[10, 11, 5, 9, 3]` (pigeon 0 in hole 0 & pigeon 1 in hole 1 blocks pigeon 2!)
3. Delete auxiliary definitions `[10, 11]`
4. Derive (14) `[¬x₀]` by RUP `[13, 12, 4, 2]` (if pigeon 0 in hole 0, pigeon 1 must be in hole 1, forcing `x₆`!)
5. Derive (15) `[]` by RUP `[14, 1, 7, 8, 2, 3, 6]`
-/
def php32ExtendedResProof : List LRATStep :=
  [ .add 10 [negLit 6, posLit 0] [] [],
    .add 11 [negLit 6, posLit 3] [] [],
    .add 12 [posLit 6, negLit 0, negLit 3] [] [],
    .add 13 [negLit 6] [10, 11, 5, 9, 3] [],
    .delete [10, 11],
    .add 14 [negLit 0] [13, 12, 4, 2] [],
    .add 15 [] [14, 1, 7, 8, 2, 3, 6] [] ]

theorem php32_extended_resolution_lrat_unsat : ¬ Satisfiable (dbToCNF php32DB) :=
  checkLRAT_unsat_sound (db := php32DB) (steps := php32ExtendedResProof) rfl

/-! ## 4b. Odd-Cycle Tseitin Parity (`K₃` XOR) Certified via Tseitin XOR Extended Resolution + Deletion -/

/-- Odd-cycle parity formula: `x₀ ≠ x₁`, `x₁ ≠ x₂`, `x₀ ≠ x₂`. -/
def oddParityCycleDB : ClauseDB :=
  [ (1, [posLit 0, posLit 1]),
    (2, [negLit 0, negLit 1]),
    (3, [posLit 1, posLit 2]),
    (4, [negLit 1, negLit 2]),
    (5, [posLit 0, posLit 2]),
    (6, [negLit 0, negLit 2]) ]

/--
Extended-Resolution LRAT proof introducing `x₃ ↔ x₀ ⊕ x₁` via all 4 Tseitin XOR RAT clauses
(7–10), compressing original clauses `[1, 2]` into `[x₃]`, deleting `[1, 2, 9, 10, 11]`, and
deriving `[]` strictly through the extended variable `x₃`.
-/
def oddParityCycleXorProof : List LRATStep :=
  [ .add 7 [negLit 3, posLit 0, posLit 1] [] [],
    .add 8 [negLit 3, negLit 0, negLit 1] [] [],
    .add 9 [posLit 3, negLit 0, posLit 1] [] [],
    .add 10 [posLit 3, posLit 0, negLit 1] [] [],
    .add 11 [posLit 3, posLit 1] [1, 9] [],
    .add 12 [posLit 3] [11, 2, 10] [],
    .delete [1, 2, 9, 10, 11],
    .add 13 [posLit 2] [12, 3, 5, 8] [],
    .add 14 [] [13, 12, 4, 6, 7] [] ]

theorem oddParityCycle_tseitin_xor_lrat_unsat : ¬ Satisfiable (dbToCNF oddParityCycleDB) :=
  checkLRAT_unsat_sound (db := oddParityCycleDB) (steps := oddParityCycleXorProof) rfl

/-! ## 4c. Two-Phase LRAT-RAT (Non-Empty Phase-1 RUP + Blocked & Propagated Phase-2 RAT) -/

/--
7-clause UNSAT database exercising BOTH non-empty Phase-1 RUP hints AND Phase-2 RAT hints
in a single `LRATStep.add`:
- Phase 1 (`rupHints = [0]`): clause `(0) [x₀, x₄]` propagates unit `x₄` into `A₁ = [x₄, ¬x₀]`.
- Phase 2 on pivot `x₀`:
  - clause `(4) [¬x₀, x₄]` is automatically blocked by Phase-1 literal `x₄ ∈ A₁` (`hasContradiction`);
  - clause `(1) [¬x₀, x₁]` requires `(1, [2, 3])`, consuming BOTH Phase-1 `x₄` and `¬x₁` to reach conflict.
-/
def twoPhaseRatDB : ClauseDB :=
  [ (0, [posLit 0, posLit 4]),
    (1, [negLit 0, posLit 1]),
    (2, [negLit 4, posLit 1, posLit 2]),
    (3, [negLit 4, posLit 1, negLit 2]),
    (4, [negLit 0, posLit 4]),
    (5, [negLit 1, posLit 3]),
    (6, [negLit 1, negLit 3]) ]

def twoPhaseRatProof : List LRATStep :=
  [ .add 7 [posLit 0] [0] [(1, [2, 3])],
    .delete [0, 2, 3, 4],
    .add 8 [] [7, 1, 5, 6] [] ]

theorem twoPhaseRat_lrat_unsat : ¬ Satisfiable (dbToCNF twoPhaseRatDB) :=
  checkLRAT_unsat_sound (db := twoPhaseRatDB) (steps := twoPhaseRatProof) rfl

/-! ## 4d. Pigeonhole Principle `PHP(4, 3)` (12 Variables, 22 Clauses) LRAT-RUP + Deletion -/

/-- Full Pigeonhole Principle `PHP(4, 3)` (4 pigeons, 3 holes; 12 variables, 22 clauses). -/
def php43DB : ClauseDB :=
  [ (1, [posLit 0, posLit 1, posLit 2]),
    (2, [posLit 3, posLit 4, posLit 5]),
    (3, [posLit 6, posLit 7, posLit 8]),
    (4, [posLit 9, posLit 10, posLit 11]),
    (5, [negLit 0, negLit 3]),
    (6, [negLit 0, negLit 6]),
    (7, [negLit 0, negLit 9]),
    (8, [negLit 3, negLit 6]),
    (9, [negLit 3, negLit 9]),
    (10, [negLit 6, negLit 9]),
    (11, [negLit 1, negLit 4]),
    (12, [negLit 1, negLit 7]),
    (13, [negLit 1, negLit 10]),
    (14, [negLit 4, negLit 7]),
    (15, [negLit 4, negLit 10]),
    (16, [negLit 7, negLit 10]),
    (17, [negLit 2, negLit 5]),
    (18, [negLit 2, negLit 8]),
    (19, [negLit 2, negLit 11]),
    (20, [negLit 5, negLit 8]),
    (21, [negLit 5, negLit 11]),
    (22, [negLit 8, negLit 11]) ]

/--
Clause-ID-only LRAT proof of `PHP(4, 3)` UNSAT with 7 derived clauses and 13 clause deletions.
-/
def php43LRATProof : List LRATStep :=
  [ .add 23 [negLit 4, posLit 8, posLit 11] [14, 15, 3, 4, 10] [],
    .add 24 [negLit 2] [17, 18, 19, 23, 2, 8, 9, 3, 4, 16] [],
    .add 25 [posLit 4, negLit 7] [24, 12, 16, 1, 5, 7, 2, 4, 21] [],
    .add 26 [posLit 4, negLit 11] [25, 21, 22, 3, 2, 8] [],
    .add 27 [negLit 3, posLit 11] [24, 5, 9, 1, 4, 13] [],
    .add 28 [posLit 4] [24, 25, 26, 27, 2, 20, 3, 6, 10, 1, 4, 13] [],
    .delete [23, 25, 26, 27, 2, 5, 8, 9, 17, 18, 19, 20, 21],
    .add 29 [] [24, 28, 11, 14, 15, 1, 6, 7, 3, 4, 22] [] ]

theorem php43_lrat_rup_delete_unsat : ¬ Satisfiable (dbToCNF php43DB) :=
  checkLRAT_unsat_sound (db := php43DB) (steps := php43LRATProof) rfl

/-! ## 5. Fail-Closed Adversarial Tamper-Rejection Checks -/

/-- Tampered two-phase RAT proof omitting Phase-1 RUP hint `[0]` is strictly rejected (`false`). -/
theorem tampered_missing_phase1_rup_hint_rejected :
    checkLRAT twoPhaseRatDB
      [ .add 7 [posLit 0] [] [(1, [2, 3])],
        .delete [0, 2, 3, 4],
        .add 8 [] [7, 1, 5, 6] [] ] = false := rfl

/-- Tampered proof omitting the required RAT hint `(1, [2, 3])` is strictly rejected (`false`). -/
theorem tampered_missing_rat_hint_rejected :
    checkLRAT nonRupRatDB
      [ .add 6 [posLit 0] [] [],
        .add 7 [] [6, 1, 4, 5] [] ] = false := rfl

/-- Tampered proof with valid steps that never derives the empty clause `[]` is strictly rejected. -/
theorem tampered_missing_empty_clause_rejected :
    checkLRAT php32DB
      [ .add 10 [posLit 0] [1, 7, 8, 2, 3, 6] [] ] = false := rfl

/-- Tampered proof attempting to reuse a deleted clause ID (`1`) in a later hint is strictly rejected. -/
theorem tampered_deleted_clause_reuse_rejected :
    checkLRAT php32DB
      [ .delete [1],
        .add 10 [posLit 0] [1, 7, 8, 2, 3, 6] [],
        .add 11 [] [10, 4, 5, 2, 3, 9] [] ] = false := rfl

/-- Tampered proof with trailing garbage hint IDs after reaching conflict is strictly rejected. -/
theorem tampered_trailing_hint_rejected :
    checkLRAT php32DB
      [ .add 10 [posLit 0] [1, 7, 8, 2, 3, 6, 9] [],
        .add 11 [] [10, 4, 5, 2, 3, 9] [] ] = false := rfl

/-- Bogus refutation attempt on a satisfiable formula (`sepFormula`) is strictly rejected. -/
theorem tampered_satisfiable_formula_rejected :
    checkLRAT [(1, [negLit 2, posLit 0]), (2, [negLit 2, posLit 1])]
      [ .add 3 [] [1, 2] [] ] = false := rfl

end VLMath.Examples.LRATExtendedResolution
