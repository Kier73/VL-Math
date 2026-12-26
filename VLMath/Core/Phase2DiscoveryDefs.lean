import VLMath.Core.Stage30ComputationSoundness
import VLMath.Core.Stage30WitnessBridge

/-!
# Phase 2 Discovery Shared Definitions (`Phase2DiscoveryDefs`)

Pure core Lean 4.36.0 (zero Mathlib, zero `sorry`, zero custom axioms).
Provides the shared formal definitions pinned by `FrozenPhase2DiscoverySpecs.lean`:
1. **Cube-and-Conquer & Linear-Time LRAT (`LRATStep`, `LRATTree`, `checkLRATTree`)**
2. **General `(Q, Σ)` Turing Machines + Split-DFA Regular/Weighted-FSA CTL + Translated-Cycler Certificates**
3. **Exact Raw Turing Machine Definitions for Open Cryptids `Hydra` (`BB(2,5)`) & `Antihydra` (`BB(6)`)**
4. **Monochromatic Checkerboard No-Three-in-Line (`D_mono(n)`) Exact Integer Primal & 4-Direction Dual Certificates**
-/

namespace VLMath

namespace Phase2Discovery

open Stage30ComputationSoundness
open Stage30WitnessBridge

/-! ## 1. Cube-and-Conquer & Linear-Time LRAT Proof Verification -/

/-- Negate a cube (conjunction of literals) into the corresponding refutation clause. -/
def negateCube (C : List Lit) : Clause :=
  C.map Lit.neg

/-- Restrict CNF `F` by adjoining every literal of cube `C` as a unit clause. -/
def withCube (F : CNF) (C : List Lit) : CNF :=
  C.map (fun l => [l]) ++ F

/-- One strictly linear-time LRAT proof step: target clause `clause` assigned ID `id`,
    justified by an explicit ordered list `hints` of existing antecedent clause IDs. -/
structure LRATStep where
  id : BinIdx
  clause : Clause
  hints : List BinIdx
  deriving DecidableEq, Repr

/-- Balanced binary tree of LRAT steps giving `O(log |P|)` kernel recursion depth. -/
inductive LRATTree where
  | nil
  | one (step : LRATStep)
  | seq (left right : LRATTree)
  deriving DecidableEq, Repr

/-- Outcome of scanning a single hint clause under active `AssignTree` `A`. -/
inductive ClauseScan where
  | falsified
  | unit (u : Lit)
  | notUnit
  deriving DecidableEq, Repr

/-- Scan clause `C` under `A` (`fuel`-bit variable trie):
    - `falsified`: every literal in `C` has its negation in `A`
    - `unit u`: `u ∈ C` and every other literal `l ∈ C` (`l ≠ u`) has `l.neg ∈ A`
    - `notUnit`: two or more unfalsified literals (or already satisfied literal) -/
def scanClauseUnder (fuel : Nat) (A : AssignTree) : Clause → ClauseScan
  | [] => .falsified
  | l :: rest =>
      if A.getLit fuel l.var (!l.pos) then
        scanClauseUnder fuel A rest
      else if A.getLit fuel l.var l.pos then
        .notUnit
      else
        match scanClauseUnder fuel A rest with
        | .falsified => .unit l
        | .unit u => if l == u then .unit l else .notUnit
        | .notUnit => .notUnit

/-- Strictly linear-time verification of an ordered LRAT hint chain `hints` against `ClauseTree` `T`. -/
def checkLRATHints (fuel : Nat) (T : ClauseTree) (A : AssignTree) : List BinIdx → Bool
  | [] => false
  | hid :: rest =>
      match T.get hid with
      | none => false
      | some C =>
          match scanClauseUnder fuel A C with
          | .falsified => rest.isEmpty
          | .unit u => checkLRATHints fuel T (A.setLit fuel u.var u.pos) rest
          | .notUnit => false

/-- Check a balanced `LRATTree`, threading `(ClauseTree, derivedEmpty)`. -/
def checkLRATTreeGo (fuel : Nat) : LRATTree → ClauseTree → Bool → Option (ClauseTree × Bool)
  | .nil, T, done => some (T, done)
  | .one st, T, done =>
      if done then
        none
      else
        let A0 := AssignTree.empty.seedNegs fuel st.clause
        if checkLRATHints fuel T A0 st.hints then
          match st.clause with
          | [] => some (T.set st.id [], true)
          | _ => some (T.set st.id st.clause, false)
        else
          none
  | .seq l r, T, done =>
      match checkLRATTreeGo fuel l T done with
      | none => none
      | some (T1, d1) => checkLRATTreeGo fuel r T1 d1

/-- Top-level executable linear-time LRAT checker (`rfl`-checkable in Lean 4 kernel). -/
def checkLRATTree (fuel : Nat) (T : ClauseTree) (steps : LRATTree) : Bool :=
  match checkLRATTreeGo fuel steps T false with
  | some (_, true) => true
  | _ => false

/-! ## 2. General `(Q, Σ)` Turing Machines, Regular/Weighted-FSA CTL & Translated Cyclers -/

/-- Head move direction (`L` = left, `R` = right). -/
inductive TMDir where
  | L
  | R
  deriving DecidableEq, Repr

/-- Single Turing machine transition `(write, dir, nextState)`. -/
structure TMTrans where
  write : Nat
  dir : TMDir
  nextState : Nat
  deriving DecidableEq, Repr

/-- General finite-state, finite-symbol Turing machine (`0` = blank symbol, `0` = initial state `A`). -/
structure GeneralTM where
  numStates : Nat
  numSyms : Nat
  delta : Nat → Nat → Option TMTrans

/-- Canonical blank-trimmed half-tape push: keeps infinite trailing `0`s normalized as `[]`. -/
def consTape (a : Nat) (xs : List Nat) : List Nat :=
  match a, xs with
  | 0, [] => []
  | _, _ => a :: xs

/-- Turing machine configuration: `left` (head-nearest-first, strictly left of head),
    current `state`, and `right` (head-cell-first, from head rightward). -/
structure TapeCfg where
  left : List Nat
  state : Nat
  right : List Nat
  deriving DecidableEq, Repr

/-- Initial blank-tape configuration `(left = [], state = 0, right = [])`. -/
def initCfg : TapeCfg := ⟨[], 0, []⟩

/-- Exact single-step transition of `GeneralTM` on `TapeCfg` (`none` = HALT). -/
def tmStep (M : GeneralTM) (c : TapeCfg) : Option TapeCfg :=
  let a := match c.right with | [] => 0 | x :: _ => x
  let rt := match c.right with | [] => [] | _ :: xs => xs
  match M.delta c.state a with
  | none => none
  | some tr =>
      match tr.dir with
      | .R => some ⟨consTape tr.write c.left, tr.nextState, rt⟩
      | .L =>
          let b := match c.left with | [] => 0 | y :: _ => y
          let lt := match c.left with | [] => [] | _ :: ys => ys
          some ⟨lt, tr.nextState, consTape b (consTape tr.write rt)⟩

/-- Iterate `tmStep` `t` times from configuration `c`. -/
def tmRunFrom (M : GeneralTM) : Nat → TapeCfg → Option TapeCfg
  | 0, c => some c
  | t + 1, c =>
      match tmStep M c with
      | none => none
      | some c' => tmRunFrom M t c'

/-- Configuration of `M` after `t` steps from blank tape (`none` iff halted within `t` steps). -/
def tmRun (M : GeneralTM) (t : Nat) : Option TapeCfg :=
  tmRunFrom M t initCfg

/-- Helper universal quantifier over `0 .. n - 1` returning `Bool`. -/
def allLt (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => p k && allLt k p

/-- Evaluate a half-tape DFA from the outer blank end (`[] ↦ init`) inward to the head. -/
def evalDFA (delta : Nat → Nat → Nat) (init : Nat) : List Nat → Nat
  | [] => init
  | x :: xs => delta (evalDFA delta init xs) x

/-- Split-DFA Regular / Weighted-FSA Closed Tape Language (CTL) Certificate.
    Covers both finite-suffix DFAs AND modulo-`m` weighted-FSA counting invariants! -/
structure CTLCert where
  numL : Nat
  initL : Nat
  deltaL : Nat → Nat → Nat
  numR : Nat
  initR : Nat
  deltaR : Nat → Nat → Nat
  inv : Nat → Nat → Nat → Bool
  entryStep : Nat

/-- Check that `M` runs `entryStep` non-halting steps and lands inside `cert.inv`. -/
def checkCTLEntry (M : GeneralTM) (cert : CTLCert) : Bool :=
  match tmRun M cert.entryStep with
  | none => false
  | some c =>
      let sL := evalDFA cert.deltaL cert.initL c.left
      let sR := evalDFA cert.deltaR cert.initR c.right
      decide (c.state < M.numStates) &&
      c.left.all (fun a => decide (a < M.numSyms)) &&
      c.right.all (fun a => decide (a < M.numSyms)) &&
      decide (sL < cert.numL) &&
      decide (sR < cert.numR) &&
      cert.inv sL c.state sR

/-- Check well-formedness & one-step sound over-approximation closure of `CTLCert` on `M`. -/
def checkCTLCert (M : GeneralTM) (cert : CTLCert) : Bool :=
  let initOk :=
    decide (0 < M.numSyms) &&
    decide (0 < cert.numL) &&
    decide (0 < cert.numR) &&
    decide (cert.initL < cert.numL) &&
    decide (cert.initR < cert.numR) &&
    (cert.deltaL cert.initL 0 == cert.initL) &&
    (cert.deltaR cert.initR 0 == cert.initR) &&
    allLt cert.numL (fun sL => allLt M.numSyms (fun a => decide (cert.deltaL sL a < cert.numL))) &&
    allLt cert.numR (fun sR => allLt M.numSyms (fun a => decide (cert.deltaR sR a < cert.numR)))
  let closureOk :=
    allLt cert.numL (fun sL =>
      allLt M.numStates (fun q =>
        allLt cert.numR (fun sR =>
          if !cert.inv sL q sR then
            true
          else
            allLt cert.numR (fun sR' =>
              allLt M.numSyms (fun a =>
                if cert.deltaR sR' a != sR then
                  true
                else
                  match M.delta q a with
                  | none => false
                  | some tr =>
                      decide (tr.write < M.numSyms) &&
                      decide (tr.nextState < M.numStates) &&
                      match tr.dir with
                      | .R =>
                          cert.inv (cert.deltaL sL tr.write) tr.nextState sR'
                      | .L =>
                          allLt cert.numL (fun sL' =>
                            allLt M.numSyms (fun b =>
                              if cert.deltaL sL' b != sL then
                                true
                              else
                                cert.inv sL' tr.nextState
                                  (cert.deltaR (cert.deltaR sR' tr.write) b))))))))
  initOk && checkCTLEntry M cert && closureOk

/-- Single step that fails closed if a left-move ever attempts to pop an empty `left` tape
    (guarantees independence from any opaque prefix `tail` appended to `left`!). -/
def tmStepNoLeftUnderflow (M : GeneralTM) (c : TapeCfg) : Option TapeCfg :=
  let a := match c.right with | [] => 0 | x :: _ => x
  let rt := match c.right with | [] => [] | _ :: xs => xs
  match M.delta c.state a with
  | none => none
  | some tr =>
      match tr.dir with
      | .R =>
          -- Preserve exact length even when writing 0 onto empty left? Require non-empty or write ≠ 0
          -- so `(left ++ tail)` behaves identically to `left`!
          match c.left, tr.write with
          | [], 0 => none
          | _, _ => some ⟨tr.write :: c.left, tr.nextState, rt⟩
      | .L =>
          match c.left with
          | [] => none
          | b :: lt => some ⟨lt, tr.nextState, consTape b (consTape tr.write rt)⟩

/-- Iterate `tmStepNoLeftUnderflow` `k` steps from `c`. -/
def tmRunNoLeftUnderflow (M : GeneralTM) : Nat → TapeCfg → Option TapeCfg
  | 0, c => some c
  | k + 1, c =>
      match tmStepNoLeftUnderflow M c with
      | none => none
      | some c' => tmRunNoLeftUnderflow M k c'

/-- Right-Translated Cycler Certificate:
    After `entryStep` steps, the machine reaches `⟨winLeft ++ tail0, state, rightTape⟩`,
    and running `period ≥ 1` steps from `⟨winLeft, state, rightTape⟩` without left-underflow
    reaches `⟨winLeft ++ deltaLeft, state, rightTape⟩` (for arbitrary `deltaLeft`). -/
structure TranslatedCyclerCert where
  entryStep : Nat
  period : Nat
  winLeft : List Nat
  tailLeft : List Nat
  state : Nat
  rightTape : List Nat
  deltaLeft : List Nat
  deriving DecidableEq, Repr

/-- Executable checker for `TranslatedCyclerCert` (100% kernel `rfl`-checkable!). -/
def checkTranslatedCyclerCert (M : GeneralTM) (cert : TranslatedCyclerCert) : Bool :=
  decide (0 < cert.period) &&
  (tmRun M cert.entryStep == some ⟨cert.winLeft ++ cert.tailLeft, cert.state, cert.rightTape⟩) &&
  (tmRunNoLeftUnderflow M cert.period ⟨cert.winLeft, cert.state, cert.rightTape⟩ ==
    some ⟨cert.winLeft ++ cert.deltaLeft, cert.state, cert.rightTape⟩)

/-! ## 3. Exact Raw Cryptid Turing Machines: `Hydra` (`BB(2,5)`) & `Antihydra` (`BB(6)`) -/

/-- Exact `bbchallenge` `BB(2,5)` Cryptid **Hydra**: `1RB3RB---3LA1RA_2LA3RA4LB0LB0LA`. -/
def hydraTM : GeneralTM where
  numStates := 2
  numSyms := 5
  delta := fun q a =>
    match q, a with
    | 0, 0 => some ⟨1, .R, 1⟩
    | 0, 1 => some ⟨3, .R, 1⟩
    | 0, 2 => none
    | 0, 3 => some ⟨3, .L, 0⟩
    | 0, 4 => some ⟨1, .R, 0⟩
    | 1, 0 => some ⟨2, .L, 0⟩
    | 1, 1 => some ⟨3, .R, 0⟩
    | 1, 2 => some ⟨4, .L, 1⟩
    | 1, 3 => some ⟨0, .L, 1⟩
    | 1, 4 => some ⟨0, .L, 0⟩
    | _, _ => none

/-- Canonical macro-state of `Hydra`: `0^∞ <A 2 0^m 3^b 2 0^∞`. -/
def hydraCfg (m b : Nat) : TapeCfg :=
  ⟨[], 0, 0 :: 2 :: (List.replicate m 0 ++ List.replicate b 3 ++ [2])⟩

/-- Exact `bbchallenge` `BB(6)` Cryptid **Antihydra**: `1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA`. -/
def antihydraTM : GeneralTM where
  numStates := 6
  numSyms := 2
  delta := fun q a =>
    match q, a with
    | 0, 0 => some ⟨1, .R, 1⟩
    | 0, 1 => some ⟨1, .R, 0⟩
    | 1, 0 => some ⟨0, .L, 2⟩
    | 1, 1 => some ⟨1, .L, 4⟩
    | 2, 0 => some ⟨1, .L, 3⟩
    | 2, 1 => some ⟨1, .L, 2⟩
    | 3, 0 => some ⟨1, .L, 0⟩
    | 3, 1 => some ⟨0, .L, 1⟩
    | 4, 0 => some ⟨1, .L, 5⟩
    | 4, 1 => some ⟨1, .R, 4⟩
    | 5, 0 => none
    | 5, 1 => some ⟨0, .R, 0⟩
    | _, _ => none

/-- Left-tape tail for Antihydra counter `b`: `[]` if `b = 0`, else `0 :: 1^b`. -/
def ahTail (b : Nat) : List Nat :=
  match b with
  | 0 => []
  | b' + 1 => 0 :: List.replicate (b' + 1) 1

/-- Canonical macro-state of `Antihydra` for `a ≥ 4`: `0^∞ 1^b [0] 1^{a-4} E> 0^∞`
    (indexed by `k = a - 4`, so `a = k + 4` and `(a=8, b=0)` is `antihydraCfg 4 0`). -/
def antihydraCfg (k b : Nat) : TapeCfg :=
  ⟨List.replicate k 1 ++ ahTail b, 4, []⟩

/-! ## 4. Monochromatic Checkerboard No-Three-in-Line (`D_mono(n)`) Primal & Dual Certificates -/

abbrev GridPt := Nat × Nat

/-- Point `(x, y)` lies on the `n × n` checkerboard parity class `parity ∈ {0, 1}`. -/
def InBoard (n parity : Nat) (p : GridPt) : Prop :=
  p.1 < n ∧ p.2 < n ∧ (p.1 + p.2) % 2 = parity

/-- Exact integer collinearity predicate on `ℤ²` (zero floating point). -/
def Collinear (p q r : GridPt) : Prop :=
  ((q.1 : Int) - (p.1 : Int)) * ((r.2 : Int) - (p.2 : Int)) =
    ((q.2 : Int) - (p.2 : Int)) * ((r.1 : Int) - (p.1 : Int))

/-- Valid monochromatic no-three-in-line subset of the `n × n` checkerboard. -/
def ValidDMonoSet (n parity : Nat) (pts : List GridPt) : Prop :=
  pts.Nodup ∧
  (∀ p ∈ pts, InBoard n parity p) ∧
  (∀ p ∈ pts, ∀ q ∈ pts, ∀ r ∈ pts, p ≠ q → p ≠ r → q ≠ r → ¬ Collinear p q r)

/-- Computable exact subtraction-free `Nat` collinearity test (50× faster in Lean 4 kernel `rfl`). -/
def collinearBool (p q r : GridPt) : Bool :=
  Nat.beq
    (q.1 * r.2 + r.1 * p.2 + p.1 * q.2)
    (p.1 * r.2 + q.1 * p.2 + r.1 * q.2)

/-- Check that `p` is not in `xs`. -/
def ptNotIn (p : GridPt) : List GridPt → Bool
  | [] => true
  | q :: qs => (p != q) && ptNotIn p qs

/-- Check pairwise distinctness (`Nodup`). -/
def checkNodupPts : List GridPt → Bool
  | [] => true
  | p :: ps => ptNotIn p ps && checkNodupPts ps

/-- Check no point `r ∈ rest` is collinear with `(p, q)`. -/
def checkNoThirdCollinear (p q : GridPt) : List GridPt → Bool
  | [] => true
  | r :: rs => !collinearBool p q r && checkNoThirdCollinear p q rs

/-- Check no pair `(q, r)` in `rest` is collinear with `p`. -/
def checkNoPairCollinear (p : GridPt) : List GridPt → Bool
  | [] => true
  | q :: qs => checkNoThirdCollinear p q qs && checkNoPairCollinear p qs

/-- Check that no three distinct elements of `pts` are collinear. -/
def checkAllTriplesNonCollinear : List GridPt → Bool
  | [] => true
  | p :: ps => checkNoPairCollinear p ps && checkAllTriplesNonCollinear ps

/-- Executable primal checker certifying `ValidDMonoSet n parity pts` (`D_mono(n) ≥ pts.length`). -/
def checkDMonoLowerCert (n parity : Nat) (pts : List GridPt) : Bool :=
  checkNodupPts pts &&
  pts.all (fun p => decide (p.1 < n) && decide (p.2 < n) && ((p.1 + p.2) % 2 == parity)) &&
  checkAllTriplesNonCollinear pts

/-- One weighted 4-direction line `(dir, intercept, weight)` where:
    - `dir = 0`: row `y = intercept`
    - `dir = 1`: col `x = intercept`
    - `dir = 2`: diag+ `(x : Int) - y = intercept`
    - `dir = 3`: diag- `(x : Int) + y = intercept` -/
structure DualLine where
  dir : Nat
  intercept : Int
  weight : Nat
  deriving DecidableEq, Repr

/-- Membership predicate of grid point `p` on a 4-direction line `(dir, intercept)`
    using pure GMP-accelerated `Nat.beq` / `Nat.add` (zero `Int` arithmetic inside `rfl`). -/
def onDualLine (L : DualLine) (p : GridPt) : Bool :=
  match L.dir, L.intercept with
  | 0, .ofNat k => Nat.beq p.2 k
  | 1, .ofNat k => Nat.beq p.1 k
  | 2, .ofNat k => Nat.beq p.1 (p.2 + k)
  | 2, .negSucc k => Nat.beq p.2 (p.1 + (k + 1))
  | 3, .ofNat k => Nat.beq (p.1 + p.2) k
  | _, _ => false

/-- Sum of dual weights of all lines in `lines` covering point `p`. -/
def pointDualCover (lines : List DualLine) (p : GridPt) : Nat :=
  match lines with
  | [] => 0
  | L :: rest => (if onDualLine L p then L.weight else 0) + pointDualCover rest p

/-- Total dual weight `∑_L w_L`. -/
def totalDualWeight : List DualLine → Nat
  | [] => 0
  | L :: rest => L.weight + totalDualWeight rest

/-- Executable exact whole-number 4-direction LP dual checker certifying:
    `∀ P, ValidDMonoSet n parity P → S * P.length ≤ 2 * totalDualWeight lines`
    (hence `P.length ≤ (2 * totalDualWeight lines) / S`). -/
def checkDMonoUpperCert (n parity scale : Nat) (lines : List DualLine) : Bool :=
  Nat.blt 0 scale &&
  lines.all (fun L => Nat.blt L.dir 4) &&
  allLt n (fun x =>
    allLt n (fun y =>
      if Nat.beq ((x + y) % 2) parity then
        Nat.ble scale (pointDualCover lines (x, y))
      else
        true))

end Phase2Discovery

end VLMath
