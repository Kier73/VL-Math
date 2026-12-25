import VLMath.Core.Stage30ComputationSoundness

/-!
# Stage 30 — Executable Witness-to-Lean-4 Kernel Bridge (`Stage30WitnessBridge`)

Connects concrete computational witnesses produced by:
1. `vl.rup_proof` (trimmed RUP cores from `vl-core` Rust CDCL + 0-import `vl_wasm.wasm`)
2. `vl.busy_beaver_2adic` (modular closed-invariant non-halting certificates with arbitrary
   safe prefix length `entryStep`)

directly to kernel-checked theorems built on `VLMath.Core.Stage30ComputationSoundness`
(`rup_proof_unsat_sound` and `modular_closed_invariant_non_halting`), using pure kernel
reduction (`rfl`) — ZERO `sorry`, ZERO `native_decide` (`Lean.ofReduceBool`), ZERO custom axioms.
-/

namespace VLMath

namespace Stage30WitnessBridge

open Stage30ComputationSoundness

/-! ## 1. Linear-Time Hinted RUP Kernel Checker (`vl.rup_proof` → `¬ Satisfiable F`) -/

/-- Explicit unit-propagation hint step for linear-time Lean 4 kernel RUP verification. -/
inductive UPHint where
  | unit (cid : Nat) (u : Lit)
  | conflict (cid : Nat)
  | contra (l : Lit)
  deriving DecidableEq, Repr

/-- Zero-dependency indexed lookup on a list. -/
def listGet? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGet? xs n

theorem listGet?_mem {α : Type} :
    ∀ {xs : List α} {n : Nat} {x : α}, listGet? xs n = some x → x ∈ xs
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: xs, n + 1, _, h => List.mem_cons_of_mem _ (listGet?_mem h)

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
      | false =>
          rw [hEq] at h
          exact List.mem_cons_of_mem x (ih h)
      | true =>
          have hx : x = l := eq_of_beq hEq
          subst hx
          exact List.mem_cons_self ..

/-- Check that every literal in `C` is falsified by active assignment list `A`. -/
def allFalseUnder (A : List Lit) : Clause → Bool
  | [] => true
  | l :: rest => litMem l.neg A && allFalseUnder A rest

theorem allFalseUnder_sound {A : List Lit} {C : Clause}
    (h : allFalseUnder A C = true) : ∀ l ∈ C, l.neg ∈ A := by
  induction C with
  | nil =>
      intro l hl
      cases hl
  | cons x rest ih =>
      unfold allFalseUnder at h
      cases h1 : litMem x.neg A with
      | false => rw [h1] at h; cases h
      | true =>
          rw [h1] at h
          intro l hl
          rcases List.mem_cons.1 hl with rfl | hMem
          · exact litMem_sound h1
          · exact ih h l hMem

/-- Check that every literal in `C` distinct from `u` is falsified by `A`. -/
def allOthersFalseUnder (A : List Lit) (u : Lit) : Clause → Bool
  | [] => true
  | l :: rest => ((l == u) || litMem l.neg A) && allOthersFalseUnder A u rest

theorem allOthersFalseUnder_sound {A : List Lit} {u : Lit} {C : Clause}
    (h : allOthersFalseUnder A u C = true) : ∀ l ∈ C, l ≠ u → l.neg ∈ A := by
  induction C with
  | nil =>
      intro l hl
      cases hl
  | cons x rest ih =>
      unfold allOthersFalseUnder at h
      cases h1 : ((x == u) || litMem x.neg A) with
      | false => rw [h1] at h; cases h
      | true =>
          rw [h1] at h
          intro l hl hNe
          rcases List.mem_cons.1 hl with hEqL | hMem
          · subst hEqL
            cases hEq : (l == u) with
            | true => exact absurd (eq_of_beq hEq) hNe
            | false =>
                rw [hEq] at h1
                exact litMem_sound h1
          · exact ih h l hMem hNe

/-- Verify a linear unit-propagation conflict derivation guided by explicit `UPHint`s. -/
def checkUPHints (F : CNF) (A : List Lit) : List UPHint → Bool
  | [] => false
  | UPHint.conflict cid :: _ =>
      match listGet? F cid with
      | some C => allFalseUnder A C
      | none => false
  | UPHint.contra l :: _ =>
      litMem l A && litMem l.neg A
  | UPHint.unit cid u :: rest =>
      match listGet? F cid with
      | some C =>
          litMem u C && allOthersFalseUnder A u C && checkUPHints F (u :: A) rest
      | none => false

theorem checkUPHints_sound {F : CNF} {A : List Lit} {hints : List UPHint}
    (h : checkUPHints F A hints = true) : UPConflict F A := by
  induction hints generalizing A with
  | nil => cases h
  | cons hd rest ih =>
      cases hd with
      | conflict cid =>
          unfold checkUPHints at h
          cases hGet : listGet? F cid with
          | none => rw [hGet] at h; cases h
          | some C =>
              rw [hGet] at h
              exact UPConflict.directConflict A C (listGet?_mem hGet) (allFalseUnder_sound h)
      | contra l =>
          unfold checkUPHints at h
          cases h1 : litMem l A with
          | false => rw [h1] at h; cases h
          | true =>
              rw [h1] at h
              exact UPConflict.contradictoryAssumptions A l (litMem_sound h1) (litMem_sound h)
      | unit cid u =>
          unfold checkUPHints at h
          cases hGet : listGet? F cid with
          | none => rw [hGet] at h; cases h
          | some C =>
              rw [hGet] at h
              dsimp only at h
              cases hu : litMem u C with
              | false => rw [hu] at h; cases h
              | true =>
                  rw [hu] at h
                  cases ho : allOthersFalseUnder A u C with
                  | false => rw [ho] at h; cases h
                  | true =>
                      rw [ho] at h
                      exact UPConflict.unitProp A C u (listGet?_mem hGet) (litMem_sound hu)
                        (allOthersFalseUnder_sound ho) (ih h)

/--
Verify a complete hinted RUP proof sequence against formula `F`.
At each step `(C, hints)`:
- `hints` must justify `IsRUP F C` against the current clause database `F` (where each derived
  clause is prepended to `F`, so `cid = 0` refers to the most recently derived clause).
- The proof terminates validly once the empty clause `[]` is derived as the final step.
-/
def checkHintedRUPSteps (F : CNF) : List (Clause × List UPHint) → Bool
  | [] => false
  | (C, hints) :: rest =>
      if checkUPHints F (C.map Lit.neg) hints then
        match C with
        | [] => rest.isEmpty
        | _ => checkHintedRUPSteps (C :: F) rest
      else
        false

theorem checkHintedRUPSteps_sound {F : CNF} {steps : List (Clause × List UPHint)}
    (h : checkHintedRUPSteps F steps = true) :
    ∃ P : List Clause, ValidRUPProof F P ∧ [] ∈ P := by
  induction steps generalizing F with
  | nil => cases h
  | cons hd rest ih =>
      rcases hd with ⟨C, hints⟩
      unfold checkHintedRUPSteps at h
      cases hStep : checkUPHints F (C.map Lit.neg) hints with
      | false => rw [hStep] at h; cases h
      | true =>
          rw [hStep] at h
          have hRUP : IsRUP F C := checkUPHints_sound hStep
          cases C with
          | nil =>
              exact ⟨[[]], ValidRUPProof.cons F [] [] hRUP (ValidRUPProof.nil _), List.mem_cons_self ..⟩
          | cons l ls =>
              rcases ih h with ⟨P, hP, hEmpty⟩
              exact ⟨(l :: ls) :: P, ValidRUPProof.cons F (l :: ls) P hRUP hP, List.mem_cons_of_mem _ hEmpty⟩

/--
Master Executable-to-Formal RUP Soundness Bridge:
Any concrete CNF `F` and hinted RUP trace `steps` passing `checkHintedRUPSteps F steps = true`
(checked by pure kernel `rfl`) is provably unsatisfiable (`¬ Satisfiable F`).
-/
theorem checkHintedRUP_unsat_sound {F : CNF} {steps : List (Clause × List UPHint)}
    (h : checkHintedRUPSteps F steps = true) :
    ¬ Satisfiable F := by
  rcases checkHintedRUPSteps_sound h with ⟨P, hP, hEmpty⟩
  exact rup_proof_unsat_sound hP hEmpty

/-! ## 2. Executable Modular Closed-Invariant Non-Halting Kernel Checker (`vl.busy_beaver_2adic` → `∀ n, ¬ Halt`) -/

/-- One residue branch of a finite modulus-`d` counter machine (`GeneralizedCollatzMachine`). -/
structure ModRule where
  mul : Int
  add : Int
  deltaB : Int
  isHalt : Bool
  deriving DecidableEq, Repr

/-- Concrete finite modulus-`d` counter machine matching `vl.busy_beaver_2adic.GeneralizedCollatzMachine`. -/
structure FiniteModMachine where
  divisor : Nat
  rules : List ModRule
  deriving DecidableEq, Repr

def defaultModRule : ModRule :=
  { mul := 0, add := 0, deltaB := 0, isHalt := true }

def ruleAt : List ModRule → Nat → ModRule
  | [], _ => defaultModRule
  | r :: _, 0 => r
  | _ :: rs, n + 1 => ruleAt rs n

def fmRule (fm : FiniteModMachine) (a : Int) : ModRule :=
  ruleAt fm.rules (a % (fm.divisor : Int)).toNat

def fmNextA (fm : FiniteModMachine) (a : Int) : Int :=
  let rl := fmRule fm a
  (rl.mul * a + rl.add) / (fm.divisor : Int)

def fmNextB (fm : FiniteModMachine) (a b : Int) : Int :=
  b + (fmRule fm a).deltaB

def fmIsHalt (fm : FiniteModMachine) (a : Int) : Bool :=
  (fmRule fm a).isHalt

def fmIterState (fm : FiniteModMachine) : Nat → Int × Int → Int × Int
  | 0, st => st
  | n + 1, (a, b) => fmIterState fm n (fmNextA fm a, fmNextB fm a b)

theorem fmIterState_add (fm : FiniteModMachine) (k n : Nat) (st : Int × Int) :
    fmIterState fm (k + n) st = fmIterState fm n (fmIterState fm k st) := by
  induction k generalizing st with
  | zero =>
      simp [fmIterState]
  | succ k ih =>
      rcases st with ⟨a, b⟩
      have hEq : k + 1 + n = (k + n) + 1 := by omega
      rw [hEq]
      simp only [fmIterState]
      exact ih (fmNextA fm a, fmNextB fm a b)

/-- Universal bounded Nat predicate check over `0 .. n-1`. -/
def allNatLt : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && allNatLt n p

theorem allNatLt_sound {n : Nat} {p : Nat → Bool} (h : allNatLt n p = true) :
    ∀ k : Nat, k < n → p k = true := by
  induction n with
  | zero =>
      intro k hk
      omega
  | succ n ih =>
      unfold allNatLt at h
      cases h1 : p n with
      | false => rw [h1] at h; cases h
      | true =>
          rw [h1] at h
          intro k hk
          by_cases hkn : k = n
          · subst hkn; exact h1
          · exact ih h k (by omega)

/-- Computable Boolean membership test for `Int`. -/
def intMem (x : Int) : List Int → Bool
  | [] => false
  | y :: ys => if y == x then true else intMem x ys

theorem intMem_sound {x : Int} {xs : List Int} (h : intMem x xs = true) : x ∈ xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
      unfold intMem at h
      cases hEq : (y == x) with
      | false =>
          rw [hEq] at h
          exact List.mem_cons_of_mem y (ih h)
      | true =>
          have hy : y = x := eq_of_beq hEq
          subst hy
          exact List.mem_cons_self ..

/-- Check exact divisibility `(mul * r + add) % d == 0` for every residue `0 ≤ r < d`. -/
def checkRulesDivisible (d : Nat) (rules : List ModRule) : Bool :=
  decide (0 < d) && (rules.length == d) &&
    allNatLt d (fun r =>
      let rl := ruleAt rules r
      (rl.mul * (r : Int) + rl.add) % (d : Int) == 0)

/-- Check that `entryStep` prefix steps are non-halting with `b ≥ 0`, landing inside `inv (mod M)`. -/
def checkSafePrefix (fm : FiniteModMachine) (M : Nat) (inv : List Int) : Nat → Int → Int → Bool
  | 0, a, b => decide (0 ≤ b) && intMem (a % (M : Int)) inv
  | k + 1, a, b =>
      decide (0 ≤ b) && !fmIsHalt fm a && checkSafePrefix fm M inv k (fmNextA fm a) (fmNextB fm a b)

/-- Check that residue `r ∈ inv` is in `[0, M)`, non-halting, has `deltaB ≥ 0`, and all `d` lifts stay in `inv`. -/
def checkInvResidue (fm : FiniteModMachine) (M : Nat) (inv : List Int) (r : Int) : Bool :=
  let d := fm.divisor
  let dInt : Int := (d : Int)
  let MInt : Int := (M : Int)
  let rl := ruleAt fm.rules (r % dInt).toNat
  decide (0 ≤ r) && decide (r < MInt) && !rl.isHalt && decide (0 ≤ rl.deltaB) &&
    allNatLt d (fun j => intMem (fmNextA fm (r + (j : Int) * MInt) % MInt) inv)

def checkAllInv (fm : FiniteModMachine) (M : Nat) (inv : List Int) : List Int → Bool
  | [] => true
  | r :: rest => checkInvResidue fm M inv r && checkAllInv fm M inv rest

theorem checkAllInv_sound {fm : FiniteModMachine} {M : Nat} {inv xs : List Int}
    (h : checkAllInv fm M inv xs = true) :
    ∀ r ∈ xs, checkInvResidue fm M inv r = true := by
  induction xs with
  | nil =>
      intro r hr
      cases hr
  | cons x rest ih =>
      unfold checkAllInv at h
      cases h1 : checkInvResidue fm M inv x with
      | false => rw [h1] at h; cases h
      | true =>
          rw [h1] at h
          intro r hr
          rcases List.mem_cons.1 hr with rfl | hMem
          · exact h1
          · exact ih h r hMem

/--
Complete executable checker mirroring `vl.busy_beaver_2adic.verify_modular_non_halting_certificate`:
checks `d > 0`, `M > 0`, `d ∣ M`, exact divisibility on all residues, non-halting prefix of length
`entryStep`, and exhaustive lift closure of `inv (mod M)`.
-/
def checkModNonHaltingCert
    (fm : FiniteModMachine) (M : Nat) (a0 b0 : Int) (entryStep : Nat) (inv : List Int) : Bool :=
  decide (0 < fm.divisor) &&
  decide (0 < M) &&
  (M % fm.divisor == 0) &&
  checkRulesDivisible fm.divisor fm.rules &&
  checkSafePrefix fm M inv entryStep a0 b0 &&
  checkAllInv fm M inv inv

private theorem checkRulesDivisible_exactDiv
    {d : Nat} {rules : List ModRule}
    (hDiv : checkRulesDivisible d rules = true) :
    ∀ a : Int,
      let rl := ruleAt rules (a % (d : Int)).toNat
      (rl.mul * a + rl.add) % (d : Int) = 0 := by
  unfold checkRulesDivisible at hDiv
  cases hPos : decide (0 < d) with
  | false => rw [hPos] at hDiv; cases hDiv
  | true =>
      rw [hPos] at hDiv
      cases hLen : (rules.length == d) with
      | false => rw [hLen] at hDiv; cases hDiv
      | true =>
          rw [hLen] at hDiv
          have hdPos : 0 < d := of_decide_eq_true hPos
          have hdIntPos : (0 : Int) < (d : Int) := by omega
          intro a
          have hModNonneg : 0 ≤ a % (d : Int) := Int.emod_nonneg a (Int.ne_of_gt hdIntPos)
          have hModLt : a % (d : Int) < (d : Int) := Int.emod_lt_of_pos a hdIntPos
          let rNat : Nat := (a % (d : Int)).toNat
          have hrInt : (rNat : Int) = a % (d : Int) := Int.toNat_of_nonneg hModNonneg
          have hrLt : rNat < d := by omega
          have hRuleZero :
              ((ruleAt rules rNat).mul * (rNat : Int) + (ruleAt rules rNat).add) % (d : Int) = 0 :=
            eq_of_beq (allNatLt_sound hDiv rNat hrLt)
          let rl := ruleAt rules rNat
          let q : Int := a / (d : Int)
          have haDecomp : a = (rNat : Int) + (d : Int) * q := by
            have h1 : (d : Int) * q + a % (d : Int) = a := Int.mul_ediv_add_emod a (d : Int)
            omega
          have hNum : rl.mul * a + rl.add = (rl.mul * (rNat : Int) + rl.add) + (d : Int) * (rl.mul * q) := by
            calc
              rl.mul * a + rl.add
                  = rl.mul * ((rNat : Int) + (d : Int) * q) + rl.add := by rw [haDecomp]
              _   = rl.mul * (rNat : Int) + rl.mul * ((d : Int) * q) + rl.add := by
                      rw [Int.mul_add]
              _   = rl.mul * (rNat : Int) + rl.add + rl.mul * ((d : Int) * q) := by
                      omega
              _   = (rl.mul * (rNat : Int) + rl.add) + (d : Int) * (rl.mul * q) := by
                      rw [← Int.mul_assoc rl.mul (d : Int), Int.mul_comm rl.mul (d : Int), Int.mul_assoc]
          change (rl.mul * a + rl.add) % (d : Int) = 0
          rw [hNum, Int.add_mul_emod_self_left]
          exact hRuleZero

private def toModCounterMachine (fm : FiniteModMachine)
    (hdPos : 0 < fm.divisor)
    (hDiv : checkRulesDivisible fm.divisor fm.rules = true) :
    ModCounterMachine where
  divisor := (fm.divisor : Int)
  divisor_pos := by omega
  mul := fun r => (ruleAt fm.rules r.toNat).mul
  add := fun r => (ruleAt fm.rules r.toNat).add
  deltaB := fun r => (ruleAt fm.rules r.toNat).deltaB
  isHalt := fun r => (ruleAt fm.rules r.toNat).isHalt
  exactDiv := checkRulesDivisible_exactDiv hDiv

private theorem fmIterState_eq_modCounter_iterState
    (fm : FiniteModMachine)
    (hdPos : 0 < fm.divisor)
    (hDiv : checkRulesDivisible fm.divisor fm.rules = true) :
    ∀ n st, fmIterState fm n st = (toModCounterMachine fm hdPos hDiv).iterState n st := by
  intro n
  induction n with
  | zero =>
      intro st; rfl
  | succ n ih =>
      intro st
      rcases st with ⟨a, b⟩
      exact ih (fmNextA fm a, fmNextB fm a b)

private theorem checkSafePrefix_sound
    (fm : FiniteModMachine) (M : Nat) (inv : List Int) :
    ∀ k a b, checkSafePrefix fm M inv k a b = true →
      (∀ t : Nat, t < k →
        let st := fmIterState fm t (a, b)
        fmIsHalt fm st.1 = false ∧ 0 ≤ st.2) ∧
      (let endSt := fmIterState fm k (a, b)
       0 ≤ endSt.2 ∧ endSt.1 % (M : Int) ∈ inv) := by
  intro k
  induction k with
  | zero =>
      intro a b h
      unfold checkSafePrefix at h
      cases hb : decide (0 ≤ b) with
      | false => rw [hb] at h; cases h
      | true =>
          rw [hb] at h
          refine ⟨?_, ?_⟩
          · intro t ht; omega
          · exact ⟨of_decide_eq_true hb, intMem_sound h⟩
  | succ k ih =>
      intro a b h
      unfold checkSafePrefix at h
      cases hb : decide (0 ≤ b) with
      | false => rw [hb] at h; cases h
      | true =>
          rw [hb] at h
          cases hh : fmIsHalt fm a with
          | true => rw [hh] at h; cases h
          | false =>
              rw [hh] at h
              rcases ih (fmNextA fm a) (fmNextB fm a b) h with ⟨hTail, hEnd⟩
              refine ⟨?_, hEnd⟩
              intro t ht
              cases t with
              | zero =>
                  exact ⟨hh, of_decide_eq_true hb⟩
              | succ t' =>
                  exact hTail t' (by omega)

/--
Master Executable-to-Formal Modular Non-Halting Soundness Bridge:
If a concrete `FiniteModMachine` certificate passes `checkModNonHaltingCert ... = true`
(checked by pure kernel `rfl`), then for EVERY `n : Nat` (across both the initial prefix
`0 .. entryStep - 1` and the infinite closed modular attractor `n ≥ entryStep`), the machine
NEVER triggers a halting rule and ALWAYS maintains `b_n ≥ 0`!
-/
theorem checkModNonHaltingCert_sound
    (fm : FiniteModMachine) (M : Nat) (a0 b0 : Int) (entryStep : Nat) (inv : List Int)
    (hCert : checkModNonHaltingCert fm M a0 b0 entryStep inv = true) :
    ∀ n : Nat,
      let st := fmIterState fm n (a0, b0)
      fmIsHalt fm st.1 = false ∧ 0 ≤ st.2 := by
  unfold checkModNonHaltingCert at hCert
  cases hdB : decide (0 < fm.divisor) with
  | false => rw [hdB] at hCert; cases hCert
  | true =>
      rw [hdB] at hCert
      cases hMB : decide (0 < M) with
      | false => rw [hMB] at hCert; cases hCert
      | true =>
          rw [hMB] at hCert
          cases hModB : (M % fm.divisor == 0) with
          | false => rw [hModB] at hCert; cases hCert
          | true =>
              rw [hModB] at hCert
              cases hDivB : checkRulesDivisible fm.divisor fm.rules with
              | false => rw [hDivB] at hCert; cases hCert
              | true =>
                  rw [hDivB] at hCert
                  cases hPrefB : checkSafePrefix fm M inv entryStep a0 b0 with
                  | false => rw [hPrefB] at hCert; cases hCert
                  | true =>
                      rw [hPrefB] at hCert
                      have hdPos : 0 < fm.divisor := of_decide_eq_true hdB
                      have hMPos : 0 < M := of_decide_eq_true hMB
                      have hModZero : M % fm.divisor = 0 := eq_of_beq hModB
                      have hDivM : (fm.divisor : Int) ∣ (M : Int) := by
                        refine ⟨((M / fm.divisor : Nat) : Int), ?_⟩
                        have hNat : M = fm.divisor * (M / fm.divisor) := by
                          have h1 := Nat.div_add_mod M fm.divisor
                          omega
                        exact_mod_cast hNat
                      let mc := toModCounterMachine fm hdPos hDivB
                      have hInvAll := checkAllInv_sound hCert
                      have hClosed : mc.IsClosedSafeInvariant (M : Int) (fun r => r ∈ inv) := by
                        refine ⟨by omega, hDivM, ?_⟩
                        intro r _ _ hrMem
                        have hRes := hInvAll r hrMem
                        unfold checkInvResidue at hRes
                        dsimp only at hRes
                        cases h1 : decide (0 ≤ r) with
                        | false => rw [h1] at hRes; cases hRes
                        | true =>
                            rw [h1] at hRes
                            cases h2 : decide (r < (M : Int)) with
                            | false => rw [h2] at hRes; cases hRes
                            | true =>
                                rw [h2] at hRes
                                cases h3 : (ruleAt fm.rules (r % (fm.divisor : Int)).toNat).isHalt with
                                | true => rw [h3] at hRes; cases hRes
                                | false =>
                                    rw [h3] at hRes
                                    cases h4 : decide (0 ≤ (ruleAt fm.rules (r % (fm.divisor : Int)).toNat).deltaB) with
                                    | false => rw [h4] at hRes; cases hRes
                                    | true =>
                                        rw [h4] at hRes
                                        refine ⟨h3, of_decide_eq_true h4, ?_⟩
                                        intro j hj0 hjLt
                                        have hjLtD : j < (fm.divisor : Int) := hjLt
                                        let jNat : Nat := j.toNat
                                        have hjEq : (jNat : Int) = j := Int.toNat_of_nonneg hj0
                                        have hjNatLt : jNat < fm.divisor := by omega
                                        have hLift := allNatLt_sound hRes jNat hjNatLt
                                        have hMem := intMem_sound hLift
                                        rw [hjEq] at hMem
                                        exact hMem
                      rcases checkSafePrefix_sound fm M inv entryStep a0 b0 hPrefB with ⟨hPrefOk, hEntryOk⟩
                      intro n
                      by_cases hLt : n < entryStep
                      · exact hPrefOk n hLt
                      · let k := n - entryStep
                        have hnEq : n = entryStep + k := by omega
                        rw [hnEq, fmIterState_add]
                        let entrySt := fmIterState fm entryStep (a0, b0)
                        have hEntryB : 0 ≤ entrySt.2 := hEntryOk.1
                        have hEntryS : entrySt.1 % (M : Int) ∈ inv := hEntryOk.2
                        have hInf := modular_closed_invariant_non_halting mc (M : Int)
                          (fun r => r ∈ inv) hClosed entrySt.1 entrySt.2 hEntryS hEntryB k
                        have hEqSt : fmIterState fm k entrySt = mc.iterState k entrySt :=
                          fmIterState_eq_modCounter_iterState fm hdPos hDivB k entrySt
                        change fmIsHalt fm (fmIterState fm k entrySt).1 = false ∧
                          0 ≤ (fmIterState fm k entrySt).2
                        rw [hEqSt]
                        exact ⟨hInf.2.1, hInf.2.2⟩

end Stage30WitnessBridge

end VLMath
