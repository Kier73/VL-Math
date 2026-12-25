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

/-! ## 1b. Logarithmic-Depth Binary-Trie Hinted RUP Kernel Checker (`O(log |F| + log V)` depth) -/

/-- Binary trie address providing `O(log N)` clause lookup and insertion without linear list recursion. -/
inductive BinIdx where
  | root
  | bit0 (p : BinIdx)
  | bit1 (p : BinIdx)
  deriving DecidableEq, Repr

/-- Binary-indexed clause database supporting `O(log |F|)` kernel lookup and update. -/
inductive ClauseTree where
  | empty
  | node (val : Option Clause) (left right : ClauseTree)
  deriving DecidableEq, Repr

def ClauseTree.get : ClauseTree → BinIdx → Option Clause
  | .empty, _ => none
  | .node v _ _, .root => v
  | .node _ l _, .bit0 p => l.get p
  | .node _ _ r, .bit1 p => r.get p

def ClauseTree.set : ClauseTree → BinIdx → Clause → ClauseTree
  | .empty, .root, C => .node (some C) .empty .empty
  | .empty, .bit0 p, C => .node none (ClauseTree.set .empty p C) .empty
  | .empty, .bit1 p, C => .node none .empty (ClauseTree.set .empty p C)
  | .node _ l r, .root, C => .node (some C) l r
  | .node v l r, .bit0 p, C => .node v (l.set p C) r
  | .node v l r, .bit1 p, C => .node v l (r.set p C)

/-- Canonical CNF list semantics of a `ClauseTree` (never reduced during `rfl` checking!). -/
def ClauseTree.toCNF : ClauseTree → CNF
  | .empty => []
  | .node none l r => l.toCNF ++ r.toCNF
  | .node (some C) l r => C :: (l.toCNF ++ r.toCNF)

theorem ClauseTree.get_mem_toCNF :
    ∀ {T : ClauseTree} {idx : BinIdx} {C : Clause}, T.get idx = some C → C ∈ T.toCNF
  | .empty, _, _, h => by cases h
  | .node none _ _, .root, _, h => by cases h
  | .node (some D) _ _, .root, C, h => by
      cases h
      exact List.mem_cons_self ..
  | .node none l r, .bit0 p, C, h => by
      exact List.mem_append.2 (Or.inl (ClauseTree.get_mem_toCNF h))
  | .node (some _) l r, .bit0 p, C, h => by
      exact List.mem_cons_of_mem _ (List.mem_append.2 (Or.inl (ClauseTree.get_mem_toCNF h)))
  | .node none l r, .bit1 p, C, h => by
      exact List.mem_append.2 (Or.inr (ClauseTree.get_mem_toCNF h))
  | .node (some _) l r, .bit1 p, C, h => by
      exact List.mem_cons_of_mem _ (List.mem_append.2 (Or.inr (ClauseTree.get_mem_toCNF h)))

theorem ClauseTree.get_set_mem :
    ∀ {T : ClauseTree} {k idx : BinIdx} {C D : Clause},
      (T.set k C).get idx = some D → D = C ∨ T.get idx = some D
  | .empty, .root, .root, _, _, h => by cases h; exact Or.inl rfl
  | .empty, .root, .bit0 _, _, _, h => by cases h
  | .empty, .root, .bit1 _, _, _, h => by cases h
  | .empty, .bit0 _, .root, _, _, h => by cases h
  | .empty, .bit0 p, .bit0 q, C, D, h => ClauseTree.get_set_mem (T := .empty) (k := p) (idx := q) h
  | .empty, .bit0 _, .bit1 _, _, _, h => by cases h
  | .empty, .bit1 _, .root, _, _, h => by cases h
  | .empty, .bit1 _, .bit0 _, _, _, h => by cases h
  | .empty, .bit1 p, .bit1 q, C, D, h => ClauseTree.get_set_mem (T := .empty) (k := p) (idx := q) h
  | .node _ _ _, .root, .root, _, _, h => by cases h; exact Or.inl rfl
  | .node _ _ _, .root, .bit0 _, _, _, h => Or.inr h
  | .node _ _ _, .root, .bit1 _, _, _, h => Or.inr h
  | .node _ _ _, .bit0 _, .root, _, _, h => Or.inr h
  | .node _ l _, .bit0 p, .bit0 q, C, D, h => ClauseTree.get_set_mem (T := l) (k := p) (idx := q) h
  | .node _ _ _, .bit0 _, .bit1 _, _, _, h => Or.inr h
  | .node _ _ _, .bit1 _, .root, _, _, h => Or.inr h
  | .node _ _ _, .bit1 _, .bit0 _, _, _, h => Or.inr h
  | .node _ _ r, .bit1 p, .bit1 q, C, D, h => ClauseTree.get_set_mem (T := r) (k := p) (idx := q) h

/-- Invariant tying every clause stored in `T` to membership in formal `CNF` `F`. -/
def TreeCovers (T : ClauseTree) (F : CNF) : Prop :=
  ∀ idx C, T.get idx = some C → C ∈ F

theorem treeCovers_toCNF (T : ClauseTree) : TreeCovers T T.toCNF :=
  fun _ _ h => ClauseTree.get_mem_toCNF h

theorem treeCovers_set {T : ClauseTree} {F : CNF} (hCov : TreeCovers T F) (k : BinIdx) (C : Clause) :
    TreeCovers (T.set k C) (C :: F) := by
  intro idx D hGet
  rcases ClauseTree.get_set_mem hGet with rfl | hOld
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem C (hCov idx D hOld)

/-- Fixed-depth binary assignment trie mapping `var : Nat` to `(posSet, negSet)` in `O(fuel)` depth. -/
inductive AssignTree where
  | empty
  | node (pos neg : Bool) (left right : AssignTree)
  deriving DecidableEq, Repr

def AssignTree.getLit : Nat → AssignTree → Nat → Bool → Bool
  | _, .empty, _, _ => false
  | 0, .node p n _ _, v, isPos => (v == 0) && (if isPos then p else n)
  | fuel + 1, .node _ _ l r, v, isPos =>
      if v % 2 == 0 then
        l.getLit fuel (v / 2) isPos
      else
        r.getLit fuel (v / 2) isPos

def AssignTree.setLit : Nat → AssignTree → Nat → Bool → AssignTree
  | 0, .empty, v, isPos =>
      if v == 0 then .node isPos (!isPos) .empty .empty else .empty
  | 0, .node p n l r, v, isPos =>
      if v == 0 then .node (p || isPos) (n || !isPos) l r else .node p n l r
  | fuel + 1, .empty, v, isPos =>
      if v % 2 == 0 then
        .node false false (AssignTree.setLit fuel .empty (v / 2) isPos) .empty
      else
        .node false false .empty (AssignTree.setLit fuel .empty (v / 2) isPos)
  | fuel + 1, .node p n l r, v, isPos =>
      if v % 2 == 0 then
        .node p n (l.setLit fuel (v / 2) isPos) r
      else
        .node p n l (r.setLit fuel (v / 2) isPos)

private theorem AssignTree.getLit_empty (fuel v : Nat) (vp : Bool) :
    AssignTree.getLit fuel .empty v vp = false := by
  cases fuel <;> rfl

private theorem AssignTree.getLit_setLit_sound :
    ∀ (fuel : Nat) (T : AssignTree) (u v : Nat) (up vp : Bool),
      (T.setLit fuel u up).getLit fuel v vp = true →
      (v = u ∧ vp = up) ∨ T.getLit fuel v vp = true
  | 0, .empty, u, v, up, vp, h => by
      unfold AssignTree.setLit at h
      cases hu : (u == 0) with
      | false =>
          rw [hu] at h
          simp [AssignTree.getLit] at h
      | true =>
          rw [hu] at h
          simp only [ite_true] at h
          unfold AssignTree.getLit at h
          cases hv : (v == 0) with
          | false =>
              rw [hv] at h
              simp at h
          | true =>
              rw [hv] at h
              have huv : v = u := by
                have h1 := eq_of_beq hu
                have h2 := eq_of_beq hv
                omega
              cases vp <;> cases up <;> simp at h
              · exact Or.inl ⟨huv, rfl⟩
              · exact Or.inl ⟨huv, rfl⟩
  | 0, .node p n l r, u, v, up, vp, h => by
      unfold AssignTree.setLit at h
      cases hu : (u == 0) with
      | false =>
          rw [hu] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          exact Or.inr h
      | true =>
          rw [hu] at h
          simp only [ite_true] at h
          unfold AssignTree.getLit at h
          cases hv : (v == 0) with
          | false =>
              rw [hv] at h
              simp at h
          | true =>
              rw [hv] at h
              have huv : v = u := by
                have h1 := eq_of_beq hu
                have h2 := eq_of_beq hv
                omega
              cases vp <;> cases up <;> simp [AssignTree.getLit, hv] at h ⊢
              · exact Or.inl huv
              · exact h
              · exact h
              · exact Or.inl huv
  | fuel + 1, .empty, u, v, up, vp, h => by
      unfold AssignTree.setLit at h
      cases hu : (u % 2 == 0) with
      | true =>
          rw [hu] at h
          simp only [ite_true] at h
          unfold AssignTree.getLit at h
          cases hv : (v % 2 == 0) with
          | true =>
              rw [hv] at h
              simp only [ite_true] at h
              rcases AssignTree.getLit_setLit_sound fuel .empty (u / 2) (v / 2) up vp h with ⟨hdiv, hpol⟩ | hOld
              · have hmu : u % 2 = 0 := eq_of_beq hu
                have hmv : v % 2 = 0 := eq_of_beq hv
                exact Or.inl ⟨by omega, hpol⟩
              · rw [AssignTree.getLit_empty] at hOld; cases hOld
          | false =>
              rw [hv] at h
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              rw [AssignTree.getLit_empty] at h; cases h
      | false =>
          rw [hu] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          unfold AssignTree.getLit at h
          cases hv : (v % 2 == 0) with
          | true =>
              rw [hv] at h
              simp only [ite_true] at h
              rw [AssignTree.getLit_empty] at h; cases h
          | false =>
              rw [hv] at h
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              rcases AssignTree.getLit_setLit_sound fuel .empty (u / 2) (v / 2) up vp h with ⟨hdiv, hpol⟩ | hOld
              · have hmu : u % 2 ≠ 0 := fun heq => by simp [heq] at hu
                have hmv : v % 2 ≠ 0 := fun heq => by simp [heq] at hv
                exact Or.inl ⟨by omega, hpol⟩
              · rw [AssignTree.getLit_empty] at hOld; cases hOld
  | fuel + 1, .node p n l r, u, v, up, vp, h => by
      unfold AssignTree.setLit at h
      cases hu : (u % 2 == 0) with
      | true =>
          rw [hu] at h
          simp only [ite_true] at h
          unfold AssignTree.getLit at h
          cases hv : (v % 2 == 0) with
          | true =>
              rw [hv] at h
              simp only [ite_true] at h
              rcases AssignTree.getLit_setLit_sound fuel l (u / 2) (v / 2) up vp h with ⟨hdiv, hpol⟩ | hOld
              · have hmu : u % 2 = 0 := eq_of_beq hu
                have hmv : v % 2 = 0 := eq_of_beq hv
                exact Or.inl ⟨by omega, hpol⟩
              · exact Or.inr (by unfold AssignTree.getLit; simp [hv, hOld])
          | false =>
              rw [hv] at h
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              exact Or.inr (by unfold AssignTree.getLit; simp [hv, h])
      | false =>
          rw [hu] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          unfold AssignTree.getLit at h
          cases hv : (v % 2 == 0) with
          | true =>
              rw [hv] at h
              simp only [ite_true] at h
              exact Or.inr (by unfold AssignTree.getLit; simp [hv, h])
          | false =>
              rw [hv] at h
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              rcases AssignTree.getLit_setLit_sound fuel r (u / 2) (v / 2) up vp h with ⟨hdiv, hpol⟩ | hOld
              · have hmu : u % 2 ≠ 0 := fun heq => by simp [heq] at hu
                have hmv : v % 2 ≠ 0 := fun heq => by simp [heq] at hv
                exact Or.inl ⟨by omega, hpol⟩
              · exact Or.inr (by unfold AssignTree.getLit; simp [hv, hOld])

/-- Soundness invariant: every literal marked true in `AssignTree` belongs to formal list `A`. -/
def AssignCovers (fuel : Nat) (T : AssignTree) (A : List Lit) : Prop :=
  ∀ l : Lit, T.getLit fuel l.var l.pos = true → l ∈ A

theorem assignCovers_empty (fuel : Nat) (A : List Lit) : AssignCovers fuel .empty A := by
  intro l h
  rw [AssignTree.getLit_empty] at h
  cases h

theorem assignCovers_setLit {fuel : Nat} {T : AssignTree} {A : List Lit}
    (hCov : AssignCovers fuel T A) (u : Lit) :
    AssignCovers fuel (T.setLit fuel u.var u.pos) (u :: A) := by
  intro l h
  rcases AssignTree.getLit_setLit_sound fuel T u.var l.var u.pos l.pos h with ⟨hv, hp⟩ | hOld
  · cases l with
    | mk lv lp =>
        cases u with
        | mk uv up =>
            simp only at hv hp
            subst hv
            subst hp
            exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem u (hCov l hOld)

/-- Seed negated literals of `C` into an `AssignTree`. -/
def AssignTree.seedNegs (fuel : Nat) : AssignTree → Clause → AssignTree
  | T, [] => T
  | T, l :: rest => (T.setLit fuel l.neg.var l.neg.pos).seedNegs fuel rest

theorem assignCovers_seedNegs (fuel : Nat) :
    ∀ (C : Clause) (T : AssignTree) (A : List Lit),
      AssignCovers fuel T A →
      AssignCovers fuel (T.seedNegs fuel C) (C.map Lit.neg ++ A)
  | [], T, A, hCov => hCov
  | l :: rest, T, A, hCov => by
      intro x hx
      have h1 : AssignCovers fuel (T.setLit fuel l.neg.var l.neg.pos) (l.neg :: A) :=
        assignCovers_setLit hCov l.neg
      have hMem := assignCovers_seedNegs fuel rest (T.setLit fuel l.neg.var l.neg.pos) (l.neg :: A) h1 x hx
      rcases List.mem_append.1 hMem with hInRest | hInTail
      · exact List.mem_cons_of_mem l.neg (List.mem_append.2 (Or.inl hInRest))
      · rcases List.mem_cons.1 hInTail with rfl | hInA
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem l.neg (List.mem_append.2 (Or.inr hInA))

def allFalseTree (fuel : Nat) (A : AssignTree) : Clause → Bool
  | [] => true
  | l :: rest => A.getLit fuel l.neg.var l.neg.pos && allFalseTree fuel A rest

theorem allFalseTree_sound {fuel : Nat} {AT : AssignTree} {A : List Lit} {C : Clause}
    (hCov : AssignCovers fuel AT A) (h : allFalseTree fuel AT C = true) :
    ∀ l ∈ C, l.neg ∈ A := by
  induction C with
  | nil =>
      intro l hl; cases hl
  | cons x rest ih =>
      unfold allFalseTree at h
      cases h1 : AT.getLit fuel x.neg.var x.neg.pos with
      | false => rw [h1] at h; cases h
      | true =>
          rw [h1] at h
          intro l hl
          rcases List.mem_cons.1 hl with rfl | hMem
          · exact hCov l.neg h1
          · exact ih h l hMem

def allOthersFalseTree (fuel : Nat) (A : AssignTree) (u : Lit) : Clause → Bool
  | [] => true
  | l :: rest => ((l == u) || A.getLit fuel l.neg.var l.neg.pos) && allOthersFalseTree fuel A u rest

theorem allOthersFalseTree_sound {fuel : Nat} {AT : AssignTree} {A : List Lit} {u : Lit} {C : Clause}
    (hCov : AssignCovers fuel AT A) (h : allOthersFalseTree fuel AT u C = true) :
    ∀ l ∈ C, l ≠ u → l.neg ∈ A := by
  induction C with
  | nil =>
      intro l hl; cases hl
  | cons x rest ih =>
      unfold allOthersFalseTree at h
      cases h1 : ((x == u) || AT.getLit fuel x.neg.var x.neg.pos) with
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
                exact hCov l.neg h1
          · exact ih h l hMem hNe

/-- Explicit unit-propagation hint using `O(log |F|)` binary clause addresses. -/
inductive TreeUPHint where
  | unit (cid : BinIdx) (u : Lit)
  | conflict (cid : BinIdx)
  | contra (l : Lit)
  deriving DecidableEq, Repr

def checkTreeUPHints (fuel : Nat) (T : ClauseTree) (AT : AssignTree) : List TreeUPHint → Bool
  | [] => false
  | TreeUPHint.conflict cid :: _ =>
      match T.get cid with
      | some C => allFalseTree fuel AT C
      | none => false
  | TreeUPHint.contra l :: _ =>
      AT.getLit fuel l.var l.pos && AT.getLit fuel l.neg.var l.neg.pos
  | TreeUPHint.unit cid u :: rest =>
      match T.get cid with
      | some C =>
          litMem u C && allOthersFalseTree fuel AT u C &&
            checkTreeUPHints fuel T (AT.setLit fuel u.var u.pos) rest
      | none => false

theorem checkTreeUPHints_sound {fuel : Nat} {T : ClauseTree} {F : CNF} {AT : AssignTree} {A : List Lit}
    {hints : List TreeUPHint}
    (hTCov : TreeCovers T F) (hACov : AssignCovers fuel AT A)
    (h : checkTreeUPHints fuel T AT hints = true) : UPConflict F A := by
  induction hints generalizing AT A with
  | nil => cases h
  | cons hd rest ih =>
      cases hd with
      | conflict cid =>
          unfold checkTreeUPHints at h
          cases hGet : T.get cid with
          | none => rw [hGet] at h; cases h
          | some C =>
              rw [hGet] at h
              exact UPConflict.directConflict A C (hTCov cid C hGet) (allFalseTree_sound hACov h)
      | contra l =>
          unfold checkTreeUPHints at h
          cases h1 : AT.getLit fuel l.var l.pos with
          | false => rw [h1] at h; cases h
          | true =>
              rw [h1] at h
              exact UPConflict.contradictoryAssumptions A l (hACov l h1) (hACov l.neg h)
      | unit cid u =>
          unfold checkTreeUPHints at h
          cases hGet : T.get cid with
          | none => rw [hGet] at h; cases h
          | some C =>
              rw [hGet] at h
              dsimp only at h
              cases hu : litMem u C with
              | false => rw [hu] at h; cases h
              | true =>
                  rw [hu] at h
                  cases ho : allOthersFalseTree fuel AT u C with
                  | false => rw [ho] at h; cases h
                  | true =>
                      rw [ho] at h
                      exact UPConflict.unitProp A C u (hTCov cid C hGet) (litMem_sound hu)
                        (allOthersFalseTree_sound hACov ho) (ih (assignCovers_setLit hACov u) h)

/-- Balanced binary sequence of RUP proof steps achieving `O(log |P|)` kernel recursion depth. -/
inductive StepTree where
  | nil
  | one (C : Clause) (cid : BinIdx) (hints : List TreeUPHint)
  | seq (left right : StepTree)
  deriving DecidableEq, Repr

def evalStepTree (fuel : Nat) : ClauseTree → StepTree → Option (ClauseTree × Bool)
  | T, .nil => some (T, false)
  | T, .one C cid hints =>
      let at0 := AssignTree.seedNegs fuel .empty C
      if checkTreeUPHints fuel T at0 hints then
        match C with
        | [] => some (T, true)
        | _ => some (T.set cid C, false)
      else
        none
  | T, .seq left right =>
      match evalStepTree fuel T left with
      | some (T1, false) => evalStepTree fuel T1 right
      | _ => none

def checkTreeRUP (fuel : Nat) (T0 : ClauseTree) (steps : StepTree) : Bool :=
  match evalStepTree fuel T0 steps with
  | some (_, true) => true
  | _ => false

private theorem validRUPProof_append {F : CNF} {P1 P2 : List Clause}
    (h1 : ValidRUPProof F P1) (h2 : ValidRUPProof (P1.reverse ++ F) P2) :
    ValidRUPProof F (P1 ++ P2) := by
  induction h1 with
  | nil F =>
      simpa using h2
  | cons F C rest hStep _ ih =>
      have hRev : (C :: rest).reverse ++ F = rest.reverse ++ (C :: F) := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hRev] at h2
      exact ValidRUPProof.cons F C (rest ++ P2) hStep (ih h2)

theorem evalStepTree_sound {fuel : Nat} {steps : StepTree} {T T' : ClauseTree} {F : CNF} {done : Bool}
    (hCov : TreeCovers T F) (hEval : evalStepTree fuel T steps = some (T', done)) :
    ∃ P : List Clause, ValidRUPProof F P ∧
      TreeCovers T' (P.reverse ++ F) ∧
      (done = true → [] ∈ P) := by
  induction steps generalizing T T' F done with
  | nil =>
      unfold evalStepTree at hEval
      cases hEval
      exact ⟨[], ValidRUPProof.nil F, by simpa using hCov, fun h => by cases h⟩
  | one C cid hints =>
      unfold evalStepTree at hEval
      dsimp only at hEval
      cases hChk : checkTreeUPHints fuel T (AssignTree.seedNegs fuel .empty C) hints with
      | false => rw [hChk] at hEval; cases hEval
      | true =>
          rw [hChk] at hEval
          have hACov : AssignCovers fuel (AssignTree.seedNegs fuel .empty C) (C.map Lit.neg) := by
            have h0 := assignCovers_seedNegs fuel C .empty [] (assignCovers_empty fuel [])
            simpa using h0
          have hRUP : IsRUP F C := checkTreeUPHints_sound hCov hACov hChk
          cases C with
          | nil =>
              cases hEval
              refine ⟨[[]], ValidRUPProof.cons F [] [] hRUP (ValidRUPProof.nil _), ?_, ?_⟩
              · intro idx D hGet
                exact List.mem_cons_of_mem [] (hCov idx D hGet)
              · intro _
                exact List.mem_cons_self ..
          | cons l ls =>
              cases hEval
              refine ⟨[l :: ls], ValidRUPProof.cons F (l :: ls) [] hRUP (ValidRUPProof.nil _), ?_, fun h => by cases h⟩
              simpa using treeCovers_set hCov cid (l :: ls)
  | seq left right ihL ihR =>
      unfold evalStepTree at hEval
      cases hL : evalStepTree fuel T left with
      | none => rw [hL] at hEval; cases hEval
      | some resL =>
          rcases resL with ⟨T1, doneL⟩
          rw [hL] at hEval
          cases doneL with
          | true => cases hEval
          | false =>
              rcases ihL hCov hL with ⟨P1, hP1, hCov1, _⟩
              rcases ihR hCov1 hEval with ⟨P2, hP2, hCov2, hDone2⟩
              refine ⟨P1 ++ P2, validRUPProof_append hP1 hP2, ?_, ?_⟩
              · simpa [List.reverse_append, List.append_assoc] using hCov2
              · intro hDone
                exact List.mem_append.2 (Or.inr (hDone2 hDone))

/--
Master `O(log |F| + log V + log |P|)`-Depth Executable-to-Formal RUP Soundness Bridge:
Certifies `¬ Satisfiable T0.toCNF` directly via `Stage30ComputationSoundness.rup_proof_unsat_sound`
using pure kernel `rfl` without hitting `maxRecDepth` on medium-to-large combinatorial cores
(such as `W(2;3,5)=22` and `R(3,5)=14`). Zero `sorry`, zero `Lean.ofReduceBool`, zero custom axioms.
-/
theorem checkTreeRUP_unsat_sound {fuel : Nat} {T0 : ClauseTree} {steps : StepTree}
    (h : checkTreeRUP fuel T0 steps = true) :
    ¬ Satisfiable T0.toCNF := by
  unfold checkTreeRUP at h
  cases hEval : evalStepTree fuel T0 steps with
  | none => rw [hEval] at h; cases h
  | some res =>
      rcases res with ⟨T', done⟩
      rw [hEval] at h
      cases done with
      | false => cases h
      | true =>
          rcases evalStepTree_sound (treeCovers_toCNF T0) hEval with ⟨P, hP, _, hEmpty⟩
          exact rup_proof_unsat_sound hP (hEmpty rfl)

/-- UNSAT monotonicity: if an extracted UNSAT core `F_core ⊆ F` is unsatisfiable, then `F` is unsatisfiable. -/
theorem unsat_of_subset {F_core F : CNF} (hSub : ∀ C ∈ F_core, C ∈ F)
    (hUnsat : ¬ Satisfiable F_core) : ¬ Satisfiable F := by
  rintro ⟨σ, hF⟩
  apply hUnsat
  refine ⟨σ, (evalCNF_eq_true_iff σ F_core).2 ?_⟩
  intro C hC
  exact (evalCNF_eq_true_iff σ F).1 hF C (hSub C hC)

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
