/-!
# Stage 30 — Computation Soundness: RUP Proof Verification, Zero-SGD Q16 Automaton Handwriting, and m-Adic Busy Beaver Shortcuts

Zero-import-overhead pure Lean 4.36.0 formalization certifying the three computational pillars
built in Stage 30 across `The Virtual Layer` (Rust `vl-core` + 0-import `vl_wasm.wasm`),
`algosolve`, and `temp-main`:

1. **Zero-Trust RUP (Reverse Unit Propagation) UNSAT Proof Soundness (`rup_proof_unsat_sound`):**
   Certifies that if a CNF proof list `P` derives the empty clause `[]` via valid RUP steps
   (unit propagation deriving a conflict under negated clause assumptions), then `F` is
   provably unsatisfiable (`¬ Satisfiable F`).
2. **Analytic Zero-SGD Q16.16 ReLU Automaton Handwriting Soundness (`q16_relu_bilinear_exact`):**
   Certifies that `max 0 (Q * δ_{s,q} + Q * δ_{a,b} - Q) = Q * 1[s = q ∧ a = b]` for every
   non-negative integer scale `Q` (e.g. `Q = 65536`), proving exact 0-error transition and
   observation realization for procedurally handwritten `Q16Network` circuits.
3. **Generalized m-Adic Piecewise-Affine (Antihydra / BB(6)) Shortcut Soundness
   (`m_adic_affine_shortcut_sound`, `m_adic_residue_shift_sound`, `antihydra_counter_conservation`):**
   Generalizes Stage 28's Collatz 2-adic shortcut to arbitrary exact-divisibility integer
   piecewise-affine recurrences `d_t * x_{t+1} = a_t * x_t + b_t`, plus proves the exact
   Antihydra counter conservation identity `b_final - b_0 = 2 * steps - 3 * odd_steps`.
-/

namespace VLMath

namespace Stage30ComputationSoundness

/-! ## 1. Zero-Trust RUP Proof Soundness (`vl-core` Rust + 0-Import `vl_wasm.wasm` + Python) -/

/-- Boolean literal: variable index paired with polarity (`true` = positive, `false` = negated). -/
structure Lit where
  var : Nat
  pos : Bool
  deriving DecidableEq, Repr

/-- Logical negation of a literal. -/
def Lit.neg (l : Lit) : Lit :=
  { var := l.var, pos := !l.pos }

@[simp]
theorem Lit.neg_neg (l : Lit) : l.neg.neg = l := by
  cases l with
  | mk v p => cases p <;> rfl

abbrev Clause := List Lit
abbrev CNF := List Clause
abbrev Assign := Nat → Bool

/-- Evaluate a single literal under truth assignment `σ`. -/
def evalLit (σ : Assign) (l : Lit) : Bool :=
  if l.pos then σ l.var else !σ l.var

@[simp]
theorem evalLit_neg (σ : Assign) (l : Lit) : evalLit σ l.neg = !evalLit σ l := by
  cases l with
  | mk v p =>
    cases p <;> cases h : σ v <;> simp [Lit.neg, evalLit, h]

/-- A clause is satisfied iff at least one of its literals evaluates to `true`. -/
def evalClause (σ : Assign) (C : Clause) : Bool :=
  C.any (evalLit σ)

theorem evalClause_nil (σ : Assign) : evalClause σ [] = false := rfl

theorem evalClause_eq_true_iff (σ : Assign) (C : Clause) :
    evalClause σ C = true ↔ ∃ l ∈ C, evalLit σ l = true := by
  simp [evalClause]

/-- A CNF formula is satisfied iff every clause in it evaluates to `true`. -/
def evalCNF (σ : Assign) (F : CNF) : Bool :=
  F.all (evalClause σ)

theorem evalCNF_eq_true_iff (σ : Assign) (F : CNF) :
    evalCNF σ F = true ↔ ∀ C ∈ F, evalClause σ C = true := by
  simp [evalCNF]

/-- A CNF formula is satisfiable if there exists a satisfying truth assignment. -/
def Satisfiable (F : CNF) : Prop :=
  ∃ σ : Assign, evalCNF σ F = true

/--
Inductive unit-propagation conflict derivation from formula `F` and active literal set `A`:
- `directConflict`: a clause `C ∈ F` has every literal falsified by `A` (`l.neg ∈ A`).
- `contradictoryAssumptions`: both `l` and `l.neg` belong to `A`.
- `unitProp`: a clause `C ∈ F` has one un-falsified literal `u ∈ C` while every other literal
  `l ∈ C` (`l ≠ u`) has `l.neg ∈ A`; extending `A` with `u` derives conflict.
-/
inductive UPConflict (F : CNF) : List Lit → Prop where
  | directConflict (A : List Lit) (C : Clause)
      (hC : C ∈ F)
      (hAllFalse : ∀ l ∈ C, l.neg ∈ A) :
      UPConflict F A
  | contradictoryAssumptions (A : List Lit) (l : Lit)
      (h1 : l ∈ A) (h2 : l.neg ∈ A) :
      UPConflict F A
  | unitProp (A : List Lit) (C : Clause) (u : Lit)
      (hC : C ∈ F) (hu : u ∈ C)
      (hOthersFalse : ∀ l ∈ C, l ≠ u → l.neg ∈ A)
      (hNext : UPConflict F (u :: A)) :
      UPConflict F A

/--
Soundness of Unit Propagation Conflict: if `UPConflict F A` holds and `σ` satisfies `F`,
then `σ` cannot satisfy every literal in `A`.
-/
theorem upConflict_sound {F : CNF} {A : List Lit}
    (hConf : UPConflict F A) (σ : Assign) (hF : evalCNF σ F = true) :
    ¬ (∀ l ∈ A, evalLit σ l = true) := by
  induction hConf with
  | directConflict A C hC hAllFalse =>
      intro hA
      have hCsat : evalClause σ C = true := (evalCNF_eq_true_iff σ F).1 hF C hC
      rcases (evalClause_eq_true_iff σ C).1 hCsat with ⟨l, hlC, hlTrue⟩
      have hNegTrue : evalLit σ l.neg = true := hA l.neg (hAllFalse l hlC)
      rw [evalLit_neg, hlTrue] at hNegTrue
      cases hNegTrue
  | contradictoryAssumptions A l h1 h2 =>
      intro hA
      have ht1 : evalLit σ l = true := hA l h1
      have ht2 : evalLit σ l.neg = true := hA l.neg h2
      rw [evalLit_neg, ht1] at ht2
      cases ht2
  | unitProp A C u hC hu hOthersFalse _ ih =>
      intro hA
      -- Every satisfying assignment of `F` satisfying `A` must also satisfy unit literal `u`!
      have huTrue : evalLit σ u = true := by
        have hCsat : evalClause σ C = true := (evalCNF_eq_true_iff σ F).1 hF C hC
        rcases (evalClause_eq_true_iff σ C).1 hCsat with ⟨l, hlC, hlTrue⟩
        by_cases hlu : l = u
        · rw [← hlu]
          exact hlTrue
        · have hNegTrue : evalLit σ l.neg = true := hA l.neg (hOthersFalse l hlC hlu)
          rw [evalLit_neg, hlTrue] at hNegTrue
          cases hNegTrue
      apply ih
      intro l hl
      rcases List.mem_cons.1 hl with rfl | hMem
      · exact huTrue
      · exact hA l hMem

/-- Clause `C` is a Reverse Unit Propagation (RUP) consequence of `F`. -/
def IsRUP (F : CNF) (C : Clause) : Prop :=
  UPConflict F (C.map Lit.neg)

/--
Single-step RUP Soundness: every RUP consequence `C` of `F` is semantically entailed by `F`.
-/
theorem isRUP_sound {F : CNF} {C : Clause} (hRUP : IsRUP F C)
    (σ : Assign) (hF : evalCNF σ F = true) :
    evalClause σ C = true := by
  cases hEval : evalClause σ C with
  | true => rfl
  | false =>
      exfalso
      apply upConflict_sound hRUP σ hF
      intro l hl
      rcases List.mem_map.1 hl with ⟨x, hxC, rfl⟩
      have hxFalse : evalLit σ x = false := by
        cases hxv : evalLit σ x with
        | false => rfl
        | true =>
            have hSat : evalClause σ C = true :=
              (evalClause_eq_true_iff σ C).2 ⟨x, hxC, hxv⟩
            rw [hEval] at hSat
            cases hSat
      rw [evalLit_neg, hxFalse]
      rfl

/-- A list of proof clauses `P` is a valid RUP proof relative to base formula `F`. -/
inductive ValidRUPProof : CNF → List Clause → Prop where
  | nil (F : CNF) : ValidRUPProof F []
  | cons (F : CNF) (C : Clause) (rest : List Clause)
      (hStep : IsRUP F C)
      (hRest : ValidRUPProof (C :: F) rest) :
      ValidRUPProof F (C :: rest)

/--
Every assignment satisfying `F` satisfies every clause in a valid RUP proof `P`.
-/
theorem validRUPProof_all_entailed {F : CNF} {P : List Clause}
    (hProof : ValidRUPProof F P) (σ : Assign) (hF : evalCNF σ F = true) :
    ∀ C ∈ P, evalClause σ C = true := by
  induction hProof with
  | nil _ =>
      intro C hC
      cases hC
  | cons F C rest hStep _ ih =>
      have hCTrue : evalClause σ C = true := isRUP_sound hStep σ hF
      have hCF : evalCNF σ (C :: F) = true := by
        rw [evalCNF_eq_true_iff] at hF ⊢
        intro D hD
        rcases List.mem_cons.1 hD with rfl | hDF
        · exact hCTrue
        · exact hF D hDF
      intro D hD
      rcases List.mem_cons.1 hD with rfl | hDRest
      · exact hCTrue
      · exact ih hCF D hDRest

/--
Master RUP Refutation Soundness Theorem:
If a valid RUP proof `P` from `F` derives the empty clause `[]`, then `F` is unsatisfiable.
-/
theorem rup_proof_unsat_sound {F : CNF} {P : List Clause}
    (hProof : ValidRUPProof F P) (hEmpty : [] ∈ P) :
    ¬ Satisfiable F := by
  rintro ⟨σ, hF⟩
  have hFalse : evalClause σ [] = true :=
    validRUPProof_all_entailed hProof σ hF [] hEmpty
  rw [evalClause_nil] at hFalse
  cases hFalse

/-! ## 2. Analytic Zero-SGD Q16.16 ReLU Automaton Handwriting Soundness -/

/-- Exact Q16.16 indicator for equality at scale `Q`. -/
def q16Indicator {α : Type} [DecidableEq α] (Q : Int) (x y : α) : Int :=
  if x = y then Q else 0

/--
Zero-SGD Bilinear ReLU Conjunction Identity:
For any non-negative fixed-point scale `Q ≥ 0` (in particular `Q = 65536`),
`max 0 (Q · 1[s = q] + Q · 1[a = b] - Q) = Q · 1[s = q ∧ a = b]`.
-/
theorem q16_relu_bilinear_exact
    {State Action : Type} [DecidableEq State] [DecidableEq Action]
    (Q : Int) (hQ : 0 ≤ Q) (s q : State) (a b : Action) :
    max 0 (q16Indicator Q s q + q16Indicator Q a b - Q) =
      if s = q ∧ a = b then Q else 0 := by
  unfold q16Indicator
  by_cases hs : s = q <;> by_cases ha : a = b <;> simp [hs, ha] <;> omega

/-- Sum of an integer readout function weighted by Layer-1 bilinear ReLU conjunction units. -/
def q16ReadoutSum {State Action : Type} [DecidableEq State] [DecidableEq Action]
    (Q : Int) (readout : State → Action → Int) (s : State) (a : Action) :
    List (State × Action) → Int
  | [] => 0
  | (q, b) :: rest =>
      readout q b * max 0 (q16Indicator Q s q + q16Indicator Q a b - Q) +
        q16ReadoutSum Q readout s a rest

private theorem q16ReadoutSum_zero_of_not_mem
    {State Action : Type} [DecidableEq State] [DecidableEq Action]
    (Q : Int) (hQ : 0 ≤ Q) (readout : State → Action → Int) (s : State) (a : Action)
    (pairs : List (State × Action)) (hNotMem : (s, a) ∉ pairs) :
    q16ReadoutSum Q readout s a pairs = 0 := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨q, b⟩
      unfold q16ReadoutSum
      have hNe : ¬ (s = q ∧ a = b) := by
        rintro ⟨rfl, rfl⟩
        exact hNotMem (List.mem_cons_self ..)
      have hNotRest : (s, a) ∉ rest := fun h => hNotMem (List.mem_cons_of_mem _ h)
      rw [q16_relu_bilinear_exact Q hQ s q a b, ih hNotRest]
      simp [hNe]

/--
Full 2-Layer Analytic Zero-SGD Q16 Automaton Readout Theorem:
Over any duplicate-free enumeration `pairs` containing `(s, a)`, the Layer-2 linear
readout weighted by the Layer-1 ReLU conjunction activations recovers `readout s a * Q`
with ZERO approximation error.
-/
theorem q16_handwritten_automaton_readout_exact
    {State Action : Type} [DecidableEq State] [DecidableEq Action]
    (Q : Int) (hQ : 0 ≤ Q) (readout : State → Action → Int) (s : State) (a : Action)
    (pairs : List (State × Action)) (hNodup : pairs.Nodup) (hMem : (s, a) ∈ pairs) :
    q16ReadoutSum Q readout s a pairs = readout s a * Q := by
  induction pairs with
  | nil => cases hMem
  | cons p rest ih =>
      rcases p with ⟨q, b⟩
      rcases List.nodup_cons.1 hNodup with ⟨hNotInRest, hRestNodup⟩
      unfold q16ReadoutSum
      rcases List.mem_cons.1 hMem with hEq | hInRest
      · cases hEq
        have hZero := q16ReadoutSum_zero_of_not_mem Q hQ readout s a rest hNotInRest
        rw [q16_relu_bilinear_exact Q hQ s s a a, hZero]
        simp
      · have hNe : ¬ (s = q ∧ a = b) := by
          rintro ⟨rfl, rfl⟩
          exact hNotInRest hInRest
        rw [q16_relu_bilinear_exact Q hQ s q a b, ih hRestNodup hInRest]
        simp [hNe]

/-! ## 3. Generalized m-Adic Piecewise-Affine (Antihydra / BB(6)) Shortcut Soundness -/

/-- One exact integer affine transition step `d * x' = a * x + b` (`d > 0`). -/
structure AffineDivStep where
  mul : Int
  add : Int
  div : Int
  div_pos : 0 < div

/-- Exact validity of a sequence of affine division steps from `x0` to `xEnd`. -/
inductive ValidAffineTrace : List AffineDivStep → Int → Int → Prop where
  | nil (x : Int) : ValidAffineTrace [] x x
  | cons (s : AffineDivStep) (rest : List AffineDivStep) (x xMid xEnd : Int)
      (hStep : s.div * xMid = s.mul * x + s.add)
      (hRest : ValidAffineTrace rest xMid xEnd) :
      ValidAffineTrace (s :: rest) x xEnd

/-- Composed numerator multiplier `A(w) = ∏ a_t`. -/
def composedMul : List AffineDivStep → Int
  | [] => 1
  | s :: rest => composedMul rest * s.mul

/-- Composed denominator `D(w) = ∏ d_t`. -/
def composedDiv : List AffineDivStep → Int
  | [] => 1
  | s :: rest => composedDiv rest * s.div

/-- Composed affine constant `B(w)` satisfying `D(w) * x_end = A(w) * x_0 + B(w)`. -/
def composedAdd : List AffineDivStep → Int
  | [] => 0
  | s :: rest => composedMul rest * s.add + composedAdd rest * s.div

theorem composedDiv_pos (w : List AffineDivStep) : 0 < composedDiv w := by
  induction w with
  | nil => decide
  | cons s rest ih =>
      unfold composedDiv
      exact Int.mul_pos ih s.div_pos

/--
Generalized m-Adic Affine Shortcut Theorem:
Along any valid exact-division trace `w` from `x0` to `xEnd`,
`D(w) * xEnd = A(w) * x0 + B(w)`.
-/
theorem m_adic_affine_shortcut_sound {w : List AffineDivStep} {x0 xEnd : Int}
    (h : ValidAffineTrace w x0 xEnd) :
    composedDiv w * xEnd = composedMul w * x0 + composedAdd w := by
  induction h with
  | nil x =>
      simp [composedDiv, composedMul, composedAdd]
  | cons s rest x xMid xEnd hStep _ ih =>
      unfold composedDiv composedMul composedAdd
      have h1 : composedDiv rest * xEnd * s.div =
          (composedMul rest * xMid + composedAdd rest) * s.div :=
        congrArg (fun t => t * s.div) ih
      have h2 : composedDiv rest * s.div * xEnd = composedDiv rest * xEnd * s.div := by
        rw [Int.mul_right_comm]
      have h3 : composedMul rest * xMid * s.div = composedMul rest * (s.div * xMid) := by
        rw [Int.mul_assoc, Int.mul_comm xMid s.div]
      calc
        composedDiv rest * s.div * xEnd
            = composedDiv rest * xEnd * s.div := h2
        _   = (composedMul rest * xMid + composedAdd rest) * s.div := h1
        _   = composedMul rest * xMid * s.div + composedAdd rest * s.div := Int.add_mul _ _ _
        _   = composedMul rest * (s.div * xMid) + composedAdd rest * s.div := by rw [h3]
        _   = composedMul rest * (s.mul * x + s.add) + composedAdd rest * s.div := by rw [hStep]
        _   = composedMul rest * (s.mul * x) + composedMul rest * s.add + composedAdd rest * s.div := by
                rw [Int.mul_add]
        _   = composedMul rest * s.mul * x + (composedMul rest * s.add + composedAdd rest * s.div) := by
                rw [Int.mul_assoc, Int.add_assoc]

/--
Exact Residue-Class Shift Invariance:
If `x0` and `x0 + k * D(w)` both follow the same cylinder trace `w`, then
`xEnd' = xEnd + k * A(w)`.
-/
theorem m_adic_residue_shift_sound {w : List AffineDivStep} {x0 xEnd xEnd' k : Int}
    (h1 : ValidAffineTrace w x0 xEnd)
    (h2 : ValidAffineTrace w (x0 + k * composedDiv w) xEnd') :
    xEnd' = xEnd + k * composedMul w := by
  have e1 := m_adic_affine_shortcut_sound h1
  have e2 := m_adic_affine_shortcut_sound h2
  have hDiff : composedDiv w * xEnd' = composedDiv w * (xEnd + k * composedMul w) := by
    calc
      composedDiv w * xEnd'
          = composedMul w * (x0 + k * composedDiv w) + composedAdd w := e2
      _   = composedMul w * x0 + composedMul w * (k * composedDiv w) + composedAdd w := by
              rw [Int.mul_add]
      _   = (composedMul w * x0 + composedAdd w) + composedMul w * (k * composedDiv w) := by
              rw [Int.add_right_comm]
      _   = composedDiv w * xEnd + composedMul w * (k * composedDiv w) := by rw [← e1]
      _   = composedDiv w * xEnd + composedDiv w * (k * composedMul w) := by
              have hswap : composedMul w * (k * composedDiv w) = composedDiv w * (k * composedMul w) := by
                rw [← Int.mul_assoc, Int.mul_comm (composedMul w) k, Int.mul_assoc,
                    Int.mul_comm (composedMul w) (composedDiv w), ← Int.mul_assoc,
                    Int.mul_comm k (composedDiv w), Int.mul_assoc]
              rw [hswap]
      _   = composedDiv w * (xEnd + k * composedMul w) := (Int.mul_add _ _ _).symm
  have hPos : composedDiv w ≠ 0 := Int.ne_of_gt (composedDiv_pos w)
  exact Int.eq_of_mul_eq_mul_left hPos hDiff

/--
Antihydra Counter Conservation Identity:
For any parity vector `w : List Bool` (`false` = even step `+2`, `true` = odd step `-1`),
the net counter delta `Δb(w)` satisfies `Δb(w) = 2 * w.length - 3 * oddCount(w)`.
-/
def antihydraDeltaB : List Bool → Int
  | [] => 0
  | false :: rest => 2 + antihydraDeltaB rest
  | true :: rest => -1 + antihydraDeltaB rest

def antihydraOddCount : List Bool → Nat
  | [] => 0
  | false :: rest => antihydraOddCount rest
  | true :: rest => 1 + antihydraOddCount rest

theorem antihydra_counter_conservation (w : List Bool) :
    antihydraDeltaB w = 2 * (w.length : Int) - 3 * (antihydraOddCount w : Int) := by
  induction w with
  | nil => rfl
  | cons b rest ih =>
      cases b <;> simp [antihydraDeltaB, antihydraOddCount, ih] <;> omega

/-! ## 4. Exact Soundness of Modular Closed-Invariant Non-Halting Certificates -/

/--
Generalized modulus-`d` counter machine matching `vl.busy_beaver_2adic.GeneralizedCollatzMachine`.
-/
structure ModCounterMachine where
  divisor : Int
  divisor_pos : 0 < divisor
  mul : Int → Int
  add : Int → Int
  deltaB : Int → Int
  isHalt : Int → Bool
  exactDiv : ∀ a : Int, (mul (a % divisor) * a + add (a % divisor)) % divisor = 0

def ModCounterMachine.nextA (m : ModCounterMachine) (a : Int) : Int :=
  (m.mul (a % m.divisor) * a + m.add (a % m.divisor)) / m.divisor

def ModCounterMachine.nextB (m : ModCounterMachine) (a b : Int) : Int :=
  b + m.deltaB (a % m.divisor)

def ModCounterMachine.iterState (m : ModCounterMachine) : Nat → Int × Int → Int × Int
  | 0, st => st
  | n + 1, (a, b) => m.iterState n (m.nextA a, m.nextB a b)

/--
Exhaustive modular closed-invariant certificate (mirrors `verify_modular_non_halting_certificate`):
`d ∣ M`, and for every `r ∈ S` and every lift `val = r + j * M` (`0 ≤ j < d`),
the branch is non-halting with `deltaB ≥ 0` and maps back into `S (mod M)`.
-/
def ModCounterMachine.IsClosedSafeInvariant (m : ModCounterMachine) (M : Int) (S : Int → Prop) : Prop :=
  0 < M ∧
  m.divisor ∣ M ∧
  ∀ r, 0 ≤ r → r < M → S r →
    m.isHalt (r % m.divisor) = false ∧
    0 ≤ m.deltaB (r % m.divisor) ∧
    ∀ j : Int, 0 ≤ j → j < m.divisor →
      S (m.nextA (r + j * M) % M)

private theorem nextA_mod_eq_of_lift (m : ModCounterMachine) {M : Int}
    (hDivM : m.divisor ∣ M) (a : Int) :
    let r := a % M
    let k := a / M
    let j := k % m.divisor
    m.nextA a % M = m.nextA (r + j * M) % M := by
  intro r k j
  rcases hDivM with ⟨qM, hM⟩
  have ha1 : M * k + r = a := Int.mul_ediv_add_emod a M
  have hk : m.divisor * (k / m.divisor) + j = k := Int.mul_ediv_add_emod k m.divisor
  have hMk : M * k = m.divisor * ((k / m.divisor) * M) + j * M := by
    calc
      M * k = M * (m.divisor * (k / m.divisor) + j) := by rw [hk]
      _ = M * (m.divisor * (k / m.divisor)) + M * j := Int.mul_add _ _ _
      _ = m.divisor * ((k / m.divisor) * M) + j * M := by
            rw [Int.mul_comm M j, Int.mul_comm M (m.divisor * (k / m.divisor)),
                Int.mul_assoc, Int.mul_comm (k / m.divisor) M]
  have haDecomp : a = (r + j * M) + m.divisor * ((k / m.divisor) * M) := by
    omega
  have hModD : a % m.divisor = (r + j * M) % m.divisor := by
    rw [haDecomp, Int.add_mul_emod_self_left]
  unfold ModCounterMachine.nextA
  rw [← hModD]
  let p := m.mul (a % m.divisor)
  let c := m.add (a % m.divisor)
  change (p * a + c) / m.divisor % M = (p * (r + j * M) + c) / m.divisor % M
  have hPa : p * a = p * (r + j * M) + m.divisor * (p * (k / m.divisor) * M) := by
    calc
      p * a = p * ((r + j * M) + m.divisor * ((k / m.divisor) * M)) := by rw [haDecomp]
      _ = p * (r + j * M) + p * (m.divisor * ((k / m.divisor) * M)) := Int.mul_add _ _ _
      _ = p * (r + j * M) + m.divisor * (p * (k / m.divisor) * M) := by
            rw [← Int.mul_assoc p m.divisor, Int.mul_comm p m.divisor,
                Int.mul_assoc m.divisor p, Int.mul_assoc p (k / m.divisor) M]
  have hNum : p * a + c = (p * (r + j * M) + c) + m.divisor * (p * (k / m.divisor) * M) := by
    omega
  have hDivNe : m.divisor ≠ 0 := Int.ne_of_gt m.divisor_pos
  have hEd :
      (p * a + c) / m.divisor =
        (p * (r + j * M) + c) / m.divisor + p * (k / m.divisor) * M := by
    rw [hNum, Int.add_mul_ediv_left _ _ hDivNe]
  rw [hEd]
  have hMulM : p * (k / m.divisor) * M = M * (p * (k / m.divisor)) := Int.mul_comm _ M
  rw [hMulM, Int.add_mul_emod_self_left]

/--
Master Modular Non-Halting Certificate Soundness Theorem:
If `S` is a closed safe modular invariant modulo `M` (`d ∣ M`), and `(a0, b0)` enters `S`
with `b0 ≥ 0`, then for EVERY step `n : Nat`, the trajectory stays inside `S (mod M)`,
never triggers a halting rule, and maintains `b_n ≥ b0 ≥ 0` forever!
-/
theorem modular_closed_invariant_non_halting
    (m : ModCounterMachine) (M : Int) (S : Int → Prop)
    (hInv : m.IsClosedSafeInvariant M S)
    (a0 b0 : Int) (hEnter : S (a0 % M)) (hB0 : 0 ≤ b0) :
    ∀ n : Nat,
      let st := m.iterState n (a0, b0)
      S (st.1 % M) ∧
      m.isHalt (st.1 % m.divisor) = false ∧
      0 ≤ st.2 := by
  rcases hInv with ⟨hMpos, hDivM, hClosed⟩
  have hStep : ∀ a b, S (a % M) → 0 ≤ b →
      m.isHalt (a % m.divisor) = false ∧ S (m.nextA a % M) ∧ 0 ≤ m.nextB a b := by
    intro a b ha hb
    have hr0 : 0 ≤ a % M := Int.emod_nonneg a (Int.ne_of_gt hMpos)
    have hrLt : a % M < M := Int.emod_lt_of_pos a hMpos
    have hModD : a % m.divisor = (a % M) % m.divisor := by
      rcases hDivM with ⟨qM, hM⟩
      have h1 : M * (a / M) + a % M = a := Int.mul_ediv_add_emod a M
      have h2 : M * (a / M) = m.divisor * (qM * (a / M)) := by
        rw [hM, Int.mul_assoc]
      have haEq : a = (a % M) + m.divisor * (qM * (a / M)) := by omega
      calc
        a % m.divisor = ((a % M) + m.divisor * (qM * (a / M))) % m.divisor :=
          congrArg (· % m.divisor) haEq
        _ = (a % M) % m.divisor := Int.add_mul_emod_self_left _ _ _
    rcases hClosed (a % M) hr0 hrLt ha with ⟨hNoHalt, hDbNonneg, hLifts⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hModD]; exact hNoHalt
    · rw [nextA_mod_eq_of_lift m hDivM a]
      have hj0 : 0 ≤ (a / M) % m.divisor := Int.emod_nonneg _ (Int.ne_of_gt m.divisor_pos)
      have hjLt : (a / M) % m.divisor < m.divisor := Int.emod_lt_of_pos _ m.divisor_pos
      exact hLifts ((a / M) % m.divisor) hj0 hjLt
    · unfold ModCounterMachine.nextB
      rw [hModD]
      omega
  have hMain : ∀ n a b, S (a % M) → 0 ≤ b →
      let st := m.iterState n (a, b)
      S (st.1 % M) ∧ m.isHalt (st.1 % m.divisor) = false ∧ 0 ≤ st.2 := by
    intro n
    induction n with
    | zero =>
        intro a b ha hb
        have hS := hStep a b ha hb
        exact ⟨ha, hS.1, hb⟩
    | succ n ih =>
        intro a b ha hb
        have hS := hStep a b ha hb
        exact ih (m.nextA a) (m.nextB a b) hS.2.1 hS.2.2
  intro n
  exact hMain n a0 b0 hEnter hB0

end Stage30ComputationSoundness

end VLMath
