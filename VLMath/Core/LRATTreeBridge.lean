import VLMath.Core.Stage30ComputationSoundness
import VLMath.Core.Stage30WitnessBridge
import VLMath.Core.Phase2DiscoveryDefs
import VLMath.Core.LRATExtendedResolution

/-!
# O(log |F| + log V + log |P|) Executable LRAT + Extended-Resolution + Deletion Kernel Bridge

Unifies the two formal verification pillars of `VL-Math`:
- `VLMath.Core.LRATExtendedResolution` (full DRAT/RAT flip-model equisatisfiability,
  Cook's Extended Resolution Tseitin AND/OR/XOR gates, and linear `checkLRAT`), and
- `VLMath.Core.Stage30WitnessBridge` / `VLMath.Core.Phase2DiscoveryDefs` (`O(log N)` binary
  `ClauseTree` and `AssignTree` tries avoiding linear recursion depth limits in pure `rfl`),

into a single, pure core Lean 4.36.0 (**zero Mathlib, zero `sorry`, zero `admit`,
zero `native_decide`, zero custom axioms**) executable kernel checker `checkLRATERTree`:

1. **Pruning Clause Deletion (`ClauseTree.erase`):**
   Deletes clauses in `O(log |F|)` depth while collapsing dead `.node none .empty .empty`
   subtrees back to `.empty`, shrinking active memory during pure kernel `rfl` reduction.
2. **Clause-ID-Only RUP (`LRATERAction.addRUP`)** in `O(log |F| + log V)` depth.
3. **Full Two-Phase LRAT-RAT / Extended Resolution (`LRATERAction.addRAT`)** in `O(log |F|)`
   stack depth over `ClauseTree`:
   - Phase 1 propagates optional RUP hints into `AssignTree` (`UPChain`),
   - Phase 2 traverses every active clause `D ∈ T.toCNF` containing `p.neg`, certifying
     blocked/tautological resolvents in `O(|D| log V)` via `hasBlockedLit` (handling all
     Cook Tseitin AND/OR/XOR Extended-Resolution gates with zero RAT hints) and checking
     non-blocked resolvents via explicit per-clause `BinIdx` propagation hints.
4. **Master Soundness Theorem (`checkLRATERTree_unsat_sound`):**
   `checkLRATERTree fuel T steps = true → ¬ Satisfiable T.toCNF`.
5. **Van der Waerden `W(2; k1, k2)` Symmetry-Breaking Soundness:**
   `vdw_reversal_preserves_ap_free` and `vdw_color_swap_preserves_ap_free`, complementing
   `Stage29FrontierSoundness`'s Ramsey (`S_n × ℤ_2`) and Schur (`S_k`) equisatisfiability theorems.
-/

namespace VLMath

namespace LRATTreeBridge

open Stage30ComputationSoundness
open Stage30WitnessBridge
open Phase2Discovery
open LRATExtendedResolution

/-! ## 1. Pruning `ClauseTree` Deletion & Exact `toCNF` Membership Lemmas -/

/-- Smart constructor pruning empty internal nodes back to `.empty`. -/
def mkClauseNode (v : Option Clause) (l r : ClauseTree) : ClauseTree :=
  match v, l, r with
  | none, .empty, .empty => .empty
  | _, _, _ => .node v l r

theorem mkClauseNode_toCNF (v : Option Clause) (l r : ClauseTree) :
    (mkClauseNode v l r).toCNF = (ClauseTree.node v l r).toCNF := by
  cases v <;> cases l <;> cases r <;> rfl

/-- Delete a clause at `BinIdx` in `O(log |F|)` depth, pruning empty leaves. -/
def clauseTreeErase : ClauseTree → BinIdx → ClauseTree
  | .empty, _ => .empty
  | .node _ l r, .root => mkClauseNode none l r
  | .node v l r, .bit0 p => mkClauseNode v (clauseTreeErase l p) r
  | .node v l r, .bit1 p => mkClauseNode v l (clauseTreeErase r p)

/-- Delete a batch of clause IDs from `ClauseTree`. -/
def clauseTreeEraseMany : ClauseTree → List BinIdx → ClauseTree
  | T, [] => T
  | T, k :: ks => clauseTreeEraseMany (clauseTreeErase T k) ks

theorem mem_toCNF_set {T : ClauseTree} {k : BinIdx} {C D : Clause}
    (hMem : D ∈ (T.set k C).toCNF) : D = C ∨ D ∈ T.toCNF := by
  induction k generalizing T with
  | root =>
      cases T with
      | empty =>
          simp only [ClauseTree.set, ClauseTree.toCNF, List.append_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hMem
          exact Or.inl hMem
      | node v l r =>
          cases v with
          | none =>
              simp only [ClauseTree.set, ClauseTree.toCNF, List.mem_cons] at hMem
              rcases hMem with rfl | hLR
              · exact Or.inl rfl
              · exact Or.inr hLR
          | some V =>
              simp only [ClauseTree.set, ClauseTree.toCNF, List.mem_cons] at hMem ⊢
              rcases hMem with rfl | hLR
              · exact Or.inl rfl
              · exact Or.inr (Or.inr hLR)
  | bit0 p ih =>
      cases T with
      | empty =>
          simp only [ClauseTree.set, ClauseTree.toCNF, List.append_nil] at hMem
          exact Or.inl ((ih hMem).resolve_right (fun h => by cases h))
      | node v l r =>
          cases v with
          | none =>
              simp only [ClauseTree.set, ClauseTree.toCNF, List.mem_append] at hMem ⊢
              rcases hMem with hL | hR
              · rcases ih hL with rfl | hOld
                · exact Or.inl rfl
                · exact Or.inr (Or.inl hOld)
              · exact Or.inr (Or.inr hR)
          | some V =>
              simp only [ClauseTree.set, ClauseTree.toCNF, List.mem_cons, List.mem_append] at hMem ⊢
              rcases hMem with rfl | hL | hR
              · exact Or.inr (Or.inl rfl)
              · rcases ih hL with rfl | hOld
                · exact Or.inl rfl
                · exact Or.inr (Or.inr (Or.inl hOld))
              · exact Or.inr (Or.inr (Or.inr hR))
  | bit1 p ih =>
      cases T with
      | empty =>
          simp only [ClauseTree.set, ClauseTree.toCNF, List.nil_append] at hMem
          exact Or.inl ((ih hMem).resolve_right (fun h => by cases h))
      | node v l r =>
          cases v with
          | none =>
              simp only [ClauseTree.set, ClauseTree.toCNF, List.mem_append] at hMem ⊢
              rcases hMem with hL | hR
              · exact Or.inr (Or.inl hL)
              · rcases ih hR with rfl | hOld
                · exact Or.inl rfl
                · exact Or.inr (Or.inr hOld)
          | some V =>
              simp only [ClauseTree.set, ClauseTree.toCNF, List.mem_cons, List.mem_append] at hMem ⊢
              rcases hMem with rfl | hL | hR
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl hL))
              · rcases ih hR with rfl | hOld
                · exact Or.inl rfl
                · exact Or.inr (Or.inr (Or.inr hOld))

theorem mem_toCNF_erase {T : ClauseTree} {k : BinIdx} {D : Clause}
    (hMem : D ∈ (clauseTreeErase T k).toCNF) : D ∈ T.toCNF := by
  induction T generalizing k with
  | empty =>
      cases hMem
  | node v l r ihL ihR =>
      cases k with
      | root =>
          unfold clauseTreeErase at hMem
          rw [mkClauseNode_toCNF] at hMem
          cases v with
          | none => exact hMem
          | some V => exact List.mem_cons_of_mem V hMem
      | bit0 p =>
          unfold clauseTreeErase at hMem
          rw [mkClauseNode_toCNF] at hMem
          cases v with
          | none =>
              simp only [ClauseTree.toCNF, List.mem_append] at hMem ⊢
              rcases hMem with hL | hR
              · exact Or.inl (ihL hL)
              · exact Or.inr hR
          | some V =>
              simp only [ClauseTree.toCNF, List.mem_cons, List.mem_append] at hMem ⊢
              rcases hMem with rfl | hL | hR
              · exact Or.inl rfl
              · exact Or.inr (Or.inl (ihL hL))
              · exact Or.inr (Or.inr hR)
      | bit1 p =>
          unfold clauseTreeErase at hMem
          rw [mkClauseNode_toCNF] at hMem
          cases v with
          | none =>
              simp only [ClauseTree.toCNF, List.mem_append] at hMem ⊢
              rcases hMem with hL | hR
              · exact Or.inl hL
              · exact Or.inr (ihR hR)
          | some V =>
              simp only [ClauseTree.toCNF, List.mem_cons, List.mem_append] at hMem ⊢
              rcases hMem with rfl | hL | hR
              · exact Or.inl rfl
              · exact Or.inr (Or.inl hL)
              · exact Or.inr (Or.inr (ihR hR))

theorem eraseMany_preserves_satisfiable (T : ClauseTree) (ids : List BinIdx)
    (hSat : Satisfiable T.toCNF) : Satisfiable (clauseTreeEraseMany T ids).toCNF := by
  induction ids generalizing T with
  | nil => exact hSat
  | cons k ks ih =>
      exact ih (clauseTreeErase T k)
        (subset_preserves_satisfiable (fun _ h => mem_toCNF_erase h) hSat)

/-! ## 2. Tree-Based Hint Propagation (`UPChain` + `UPConflict`) & Blocked-Resolvent Check -/

/-- Reuse `scanClauseUnder` soundness directly from `Phase2DiscoveryDefs`. -/
private theorem scanClauseUnder_sound_bridge {fuel : Nat} {AT : AssignTree} {A : List Lit}
    (hCov : AssignCovers fuel AT A) :
    ∀ {C : Clause},
      (scanClauseUnder fuel AT C = .falsified → ∀ l ∈ C, l.neg ∈ A) ∧
      (∀ u : Lit, scanClauseUnder fuel AT C = .unit u →
        u ∈ C ∧ ∀ l ∈ C, l ≠ u → l.neg ∈ A)
  | [] => ⟨(fun _ _ hl => by cases hl), (fun _ hu => by cases hu)⟩
  | x :: rest => by
      have ih := scanClauseUnder_sound_bridge hCov (C := rest)
      refine ⟨?_, ?_⟩
      · intro hF l hl
        unfold scanClauseUnder at hF
        cases hxNeg : AT.getLit fuel x.var (!x.pos) with
        | true =>
            rw [hxNeg] at hF
            simp only [ite_true] at hF
            rcases List.mem_cons.1 hl with rfl | hMem
            · exact hCov l.neg hxNeg
            · exact ih.1 hF l hMem
        | false =>
            rw [hxNeg] at hF
            simp only [Bool.false_eq_true, ↓reduceIte] at hF
            cases hxPos : AT.getLit fuel x.var x.pos with
            | true => rw [hxPos] at hF; simp at hF
            | false =>
                rw [hxPos] at hF
                simp only [Bool.false_eq_true, ↓reduceIte] at hF
                cases hRec : scanClauseUnder fuel AT rest with
                | falsified => rw [hRec] at hF; cases hF
                | unit u =>
                    rw [hRec] at hF
                    dsimp only at hF
                    cases hEq : (x == u) <;> simp [hEq] at hF
                | notUnit => rw [hRec] at hF; cases hF
      · intro u hu
        unfold scanClauseUnder at hu
        cases hxNeg : AT.getLit fuel x.var (!x.pos) with
        | true =>
            rw [hxNeg] at hu
            simp only [ite_true] at hu
            rcases ih.2 u hu with ⟨huRest, hOthers⟩
            refine ⟨List.mem_cons_of_mem x huRest, ?_⟩
            intro l hl hNe
            rcases List.mem_cons.1 hl with rfl | hMem
            · exact hCov l.neg hxNeg
            · exact hOthers l hMem hNe
        | false =>
            rw [hxNeg] at hu
            simp only [Bool.false_eq_true, ↓reduceIte] at hu
            cases hxPos : AT.getLit fuel x.var x.pos with
            | true => rw [hxPos] at hu; simp at hu
            | false =>
                rw [hxPos] at hu
                simp only [Bool.false_eq_true, ↓reduceIte] at hu
                cases hRec : scanClauseUnder fuel AT rest with
                | falsified =>
                    rw [hRec] at hu
                    injection hu with hEq
                    subst hEq
                    refine ⟨List.mem_cons_self .., ?_⟩
                    intro l hl hNe
                    rcases List.mem_cons.1 hl with rfl | hMem
                    · exact absurd rfl hNe
                    · exact ih.1 hRec l hMem
                | unit v =>
                    rw [hRec] at hu
                    dsimp only at hu
                    cases hEq : (x == v) with
                    | false => rw [hEq] at hu; simp at hu
                    | true =>
                        rw [hEq] at hu
                        simp only [ite_true] at hu
                        injection hu with hxu
                        subst hxu
                        have hxv : x = v := eq_of_beq hEq
                        subst hxv
                        rcases ih.2 x hRec with ⟨_, hOthers⟩
                        refine ⟨List.mem_cons_self .., ?_⟩
                        intro l hl hNe
                        rcases List.mem_cons.1 hl with rfl | hMem
                        · exact absurd rfl hNe
                        · exact hOthers l hMem hNe
                | notUnit => rw [hRec] at hu; cases hu

/-- Direct tree-based RUP conflict check (delegates to `Phase2Discovery.checkLRATHints`). -/
theorem checkLRATHints_tree_sound {fuel : Nat} {T : ClauseTree} {AT : AssignTree}
    {A : List Lit} {hints : List BinIdx}
    (hACov : AssignCovers fuel AT A)
    (h : checkLRATHints fuel T AT hints = true) :
    UPConflict T.toCNF A := by
  induction hints generalizing AT A with
  | nil => cases h
  | cons hid rest ih =>
      unfold checkLRATHints at h
      cases hGet : T.get hid with
      | none => rw [hGet] at h; cases h
      | some C =>
          rw [hGet] at h
          dsimp only at h
          cases hScan : scanClauseUnder fuel AT C with
          | notUnit => rw [hScan] at h; cases h
          | falsified =>
              exact UPConflict.directConflict A C (ClauseTree.get_mem_toCNF hGet)
                ((scanClauseUnder_sound_bridge hACov).1 hScan)
          | unit u =>
              rw [hScan] at h
              rcases (scanClauseUnder_sound_bridge hACov).2 u hScan with ⟨huC, hOthers⟩
              exact UPConflict.unitProp A C u (ClauseTree.get_mem_toCNF hGet) huC hOthers
                (ih (assignCovers_setLit hACov u) h)

/-- Phase-1 LRAT-RAT partial propagation on `AssignTree` (`none` = invalid or premature conflict). -/
def propagateTreePartial (fuel : Nat) (T : ClauseTree) (AT : AssignTree) :
    List BinIdx → Option AssignTree
  | [] => some AT
  | hid :: rest =>
      match T.get hid with
      | none => none
      | some C =>
          match scanClauseUnder fuel AT C with
          | .unit u => propagateTreePartial fuel T (AT.setLit fuel u.var u.pos) rest
          | _ => none

theorem propagateTreePartial_sound {fuel : Nat} {T : ClauseTree} {AT AT' : AssignTree}
    {A : List Lit} {hints : List BinIdx}
    (hACov : AssignCovers fuel AT A)
    (hProp : propagateTreePartial fuel T AT hints = some AT') :
    ∃ A' : List Lit, AssignCovers fuel AT' A' ∧ UPChain T.toCNF A A' := by
  induction hints generalizing AT A with
  | nil =>
      unfold propagateTreePartial at hProp
      injection hProp with hEq
      subst hEq
      exact ⟨A, hACov, UPChain.refl A⟩
  | cons hid rest ih =>
      unfold propagateTreePartial at hProp
      cases hGet : T.get hid with
      | none => rw [hGet] at hProp; cases hProp
      | some C =>
          rw [hGet] at hProp
          dsimp only at hProp
          cases hScan : scanClauseUnder fuel AT C with
          | falsified => rw [hScan] at hProp; cases hProp
          | notUnit => rw [hScan] at hProp; cases hProp
          | unit u =>
              rw [hScan] at hProp
              rcases (scanClauseUnder_sound_bridge hACov).2 u hScan with ⟨huC, hOthers⟩
              rcases ih (assignCovers_setLit hACov u) hProp with ⟨A', hCov', hChain'⟩
              exact ⟨A', hCov',
                UPChain.step A A' C u (ClauseTree.get_mem_toCNF hGet) huC hOthers hChain'⟩

/-- Fast-path check: does clause `D'` contain a literal `q` already satisfied in `AT`?
    If so, `q ∈ A1` and `q.neg ∈ D'.map Lit.neg`, giving immediate contradiction in `A1 ++ D'.map Lit.neg`! -/
def hasBlockedLit (fuel : Nat) (AT : AssignTree) : Clause → Bool
  | [] => false
  | q :: rest => AT.getLit fuel q.var q.pos || hasBlockedLit fuel AT rest

theorem hasBlockedLit_sound {fuel : Nat} {F : CNF} {AT : AssignTree} {A1 : List Lit} {D' : Clause}
    (hCov : AssignCovers fuel AT A1)
    (hBlk : hasBlockedLit fuel AT D' = true) :
    UPConflict F (A1 ++ D'.map Lit.neg) := by
  induction D' with
  | nil => cases hBlk
  | cons q rest ih =>
      unfold hasBlockedLit at hBlk
      cases hq : AT.getLit fuel q.var q.pos with
      | true =>
          have hqInA1 : q ∈ A1 := hCov q hq
          exact UPConflict.contradictoryAssumptions (A1 ++ (q :: rest).map Lit.neg) q
            (List.mem_append.2 (Or.inl hqInA1))
            (List.mem_append.2 (Or.inr (List.mem_cons_self ..)))
      | false =>
          rw [hq] at hBlk
          exact upConflict_mono (fun _ h => h)
            (fun x hx => by
              rcases List.mem_append.1 hx with h1 | h2
              · exact List.mem_append.2 (Or.inl h1)
              · exact List.mem_append.2 (Or.inr (List.mem_cons_of_mem q.neg h2)))
            (ih hBlk)

/-- Lookup per-clause RAT propagation hints keyed by `BinIdx`. -/
def lookupBinRatHints : List (BinIdx × List BinIdx) → BinIdx → Option (List BinIdx)
  | [], _ => none
  | (k, hs) :: rest, target => if k == target then some hs else lookupBinRatHints rest target

/-- Zero-closure fast-path Phase-2 RAT check when `ratHints = []` (pure-pivot / blocked Cook Tseitin ER). -/
def checkAllRATTreeBlocked (fuel : Nat) (AT1 : AssignTree) (p : Lit) : ClauseTree → Bool
  | .empty => true
  | .node optD l r =>
      let okHere :=
        match optD with
        | none => true
        | some D =>
            if LRATExtendedResolution.litMem p.neg D then
              let D' := D.filter (fun x => x != p.neg)
              hasBlockedLit fuel AT1 D' || hasContradiction (D'.map Lit.neg)
            else
              true
      okHere &&
        checkAllRATTreeBlocked fuel AT1 p l &&
        checkAllRATTreeBlocked fuel AT1 p r

private theorem checkAllRATTreeBlocked_sound {fuel : Nat} {T scan : ClauseTree}
    {C : Clause} {AT1 : AssignTree} {A1 : List Lit} {p : Lit}
    (hChain : UPChain T.toCNF (C.map Lit.neg) A1)
    (hCov : AssignCovers fuel AT1 A1)
    (hCheck : checkAllRATTreeBlocked fuel AT1 p scan = true) :
    ∀ D ∈ scan.toCNF, p.neg ∈ D → IsRUP T.toCNF (C ++ D.filter (fun x => x != p.neg)) := by
  induction scan with
  | empty => intro D hD; cases hD
  | node optD l r ihL ihR =>
      unfold checkAllRATTreeBlocked at hCheck
      dsimp only at hCheck
      simp only [Bool.and_eq_true] at hCheck
      rcases hCheck with ⟨⟨hHere, hL⟩, hR⟩
      have hNode : ∀ D, optD = some D → p.neg ∈ D →
          IsRUP T.toCNF (C ++ D.filter (fun x => x != p.neg)) := by
        intro D hOpt hNegInD
        rw [hOpt] at hHere
        dsimp only at hHere
        have hLitTrue : LRATExtendedResolution.litMem p.neg D = true :=
          LRATExtendedResolution.litMem_complete hNegInD
        rw [hLitTrue] at hHere
        simp only [ite_true, Bool.or_eq_true] at hHere
        let D' := D.filter (fun x => x != p.neg)
        have hConf : UPConflict T.toCNF (A1 ++ D'.map Lit.neg) := by
          rcases hHere with hBlk | hCon
          · exact hasBlockedLit_sound hCov hBlk
          · exact upConflict_mono (fun _ h => h)
              (fun x hx => List.mem_append.2 (Or.inr hx))
              (hasContradiction_sound hCon)
        unfold IsRUP
        rw [List.map_append]
        exact hChain.compose_conflict hConf
      cases optD with
      | none =>
          intro D hD hNeg
          simp only [ClauseTree.toCNF, List.mem_append] at hD
          rcases hD with hDL | hDR
          · exact ihL hL D hDL hNeg
          · exact ihR hR D hDR hNeg
      | some D0 =>
          intro D hD hNeg
          simp only [ClauseTree.toCNF, List.mem_cons, List.mem_append] at hD
          rcases hD with rfl | hDL | hDR
          · exact hNode D rfl hNeg
          · exact ihL hL D hDL hNeg
          · exact ihR hR D hDR hNeg

/--
O(log |T|)-stack-depth Phase-2 RAT verification across every clause stored in `scan : ClauseTree`.
- If `p.neg ∈ D`, let `D' = D.filter (· != p.neg)`.
- First checks `hasBlockedLit fuel AT1 D'` (zero-hint fast path for ALL Cook Tseitin gates!).
- Also checks `hasContradiction (D'.map Lit.neg)` (tautological clause `D'`).
- Otherwise requires an explicit hint chain in `ratHints` deriving conflict from `AT1.seedNegs D'`.
-/
def checkAllRATTree (fuel : Nat) (T : ClauseTree) (AT1 : AssignTree) (p : Lit)
    (ratHints : List (BinIdx × List BinIdx)) (mkIdx : BinIdx → BinIdx) : ClauseTree → Bool
  | .empty => true
  | .node optD l r =>
      let okHere :=
        match optD with
        | none => true
        | some D =>
            if LRATExtendedResolution.litMem p.neg D then
              let D' := D.filter (fun x => x != p.neg)
              if hasBlockedLit fuel AT1 D' then
                true
              else if hasContradiction (D'.map Lit.neg) then
                true
              else
                match lookupBinRatHints ratHints (mkIdx .root) with
                | none => false
                | some dHints =>
                    checkLRATHints fuel T (AT1.seedNegs fuel D') dHints
            else
              true
      okHere &&
        checkAllRATTree fuel T AT1 p ratHints (fun x => mkIdx (.bit0 x)) l &&
        checkAllRATTree fuel T AT1 p ratHints (fun x => mkIdx (.bit1 x)) r

private theorem checkAllRATTree_sound {fuel : Nat} {T scan : ClauseTree}
    {C : Clause} {AT1 : AssignTree} {A1 : List Lit} {p : Lit}
    {ratHints : List (BinIdx × List BinIdx)} {mkIdx : BinIdx → BinIdx}
    (hChain : UPChain T.toCNF (C.map Lit.neg) A1)
    (hCov : AssignCovers fuel AT1 A1)
    (hCheck : checkAllRATTree fuel T AT1 p ratHints mkIdx scan = true) :
    ∀ D ∈ scan.toCNF, p.neg ∈ D → IsRUP T.toCNF (C ++ D.filter (fun x => x != p.neg)) := by
  induction scan generalizing mkIdx with
  | empty =>
      intro D hD; cases hD
  | node optD l r ihL ihR =>
      unfold checkAllRATTree at hCheck
      dsimp only at hCheck
      simp only [Bool.and_eq_true] at hCheck
      rcases hCheck with ⟨⟨hHere, hL⟩, hR⟩
      have hNode : ∀ D, optD = some D → p.neg ∈ D →
          IsRUP T.toCNF (C ++ D.filter (fun x => x != p.neg)) := by
        intro D hOpt hNegInD
        rw [hOpt] at hHere
        dsimp only at hHere
        have hLitTrue : LRATExtendedResolution.litMem p.neg D = true :=
          LRATExtendedResolution.litMem_complete hNegInD
        rw [hLitTrue] at hHere
        simp only [ite_true] at hHere
        let D' := D.filter (fun x => x != p.neg)
        have hConf : UPConflict T.toCNF (A1 ++ D'.map Lit.neg) := by
          cases hBlk : hasBlockedLit fuel AT1 D' with
          | true => exact hasBlockedLit_sound hCov hBlk
          | false =>
              rw [hBlk] at hHere
              simp only [Bool.false_eq_true, ↓reduceIte] at hHere
              cases hCon : hasContradiction (D'.map Lit.neg) with
              | true =>
                  exact upConflict_mono (fun _ h => h)
                    (fun x hx => List.mem_append.2 (Or.inr hx))
                    (hasContradiction_sound hCon)
              | false =>
                  rw [hCon] at hHere
                  simp only [Bool.false_eq_true, ↓reduceIte] at hHere
                  cases hLook : lookupBinRatHints ratHints (mkIdx .root) with
                  | none => rw [hLook] at hHere; cases hHere
                  | some dHints =>
                      rw [hLook] at hHere
                      dsimp only at hHere
                      have hResCov : AssignCovers fuel (AT1.seedNegs fuel D') (D'.map Lit.neg ++ A1) :=
                        assignCovers_seedNegs fuel D' AT1 A1 hCov
                      have hConfSwap : UPConflict T.toCNF (D'.map Lit.neg ++ A1) :=
                        checkLRATHints_tree_sound hResCov hHere
                      exact upConflict_mono (fun _ h => h)
                        (fun x hx => by
                          rcases List.mem_append.1 hx with h1 | h2
                          · exact List.mem_append.2 (Or.inr h1)
                          · exact List.mem_append.2 (Or.inl h2))
                        hConfSwap
        unfold IsRUP
        rw [List.map_append]
        exact hChain.compose_conflict hConf
      cases optD with
      | none =>
          intro D hD hNeg
          simp only [ClauseTree.toCNF, List.mem_append] at hD
          rcases hD with hDL | hDR
          · exact ihL hL D hDL hNeg
          · exact ihR hR D hDR hNeg
      | some D0 =>
          intro D hD hNeg
          simp only [ClauseTree.toCNF, List.mem_cons, List.mem_append] at hD
          rcases hD with rfl | hDL | hDR
          · exact hNode D rfl hNeg
          · exact ihL hL D hDL hNeg
          · exact ihR hR D hDR hNeg

/-! ## 3. Balanced `O(log |P|)` LRAT + Extended-Resolution + Deletion Checker & Soundness -/

/-- Atomic action inside a balanced `LRATERTree`: RUP addition, RAT/ER addition, or batch deletion. -/
inductive LRATERAction where
  | addRUP (id : BinIdx) (clause : Clause) (hints : List BinIdx)
  | addRAT (id : BinIdx) (clause : Clause) (rupHints : List BinIdx)
      (ratHints : List (BinIdx × List BinIdx))
  | delete (ids : List BinIdx)
  deriving DecidableEq, Repr

/-- Balanced binary sequence of LRAT+ER+Deletion actions achieving `O(log |P|)` kernel depth. -/
inductive LRATERTree where
  | nil
  | one (act : LRATERAction)
  | seq (left right : LRATERTree)
  deriving DecidableEq, Repr

/-- Execute a single `LRATERAction` on `(T, done)`. -/
def execLRATERAction (fuel : Nat) (act : LRATERAction) (T : ClauseTree) (done : Bool) :
    Option (ClauseTree × Bool) :=
  if done then
    none
  else
    match act with
    | .delete ids =>
        some (clauseTreeEraseMany T ids, false)
    | .addRUP id C hints =>
        let A0 := AssignTree.empty.seedNegs fuel C
        if checkLRATHints fuel T A0 hints then
          match C with
          | [] => some (T.set id [], true)
          | _ => some (T.set id C, false)
        else
          none
    | .addRAT id C rupHints ratHints =>
        match C with
        | [] => none
        | p :: ls =>
            let A0 := AssignTree.empty.seedNegs fuel (p :: ls)
            match propagateTreePartial fuel T A0 rupHints with
            | none => none
            | some AT1 =>
                let ratOk :=
                  if ratHints.isEmpty then
                    checkAllRATTreeBlocked fuel AT1 p T
                  else
                    checkAllRATTree fuel T AT1 p ratHints (fun x => x) T
                if ratOk then
                  some (T.set id (p :: ls), false)
                else
                  none

/-- Traverse a balanced `LRATERTree`, threading `(ClauseTree, derivedEmpty)`. -/
def checkLRATERTreeGo (fuel : Nat) : LRATERTree → ClauseTree → Bool → Option (ClauseTree × Bool)
  | .nil, T, done => some (T, done)
  | .one act, T, done => execLRATERAction fuel act T done
  | .seq l r, T, done =>
      match checkLRATERTreeGo fuel l T done with
      | none => none
      | some (T1, d1) => checkLRATERTreeGo fuel r T1 d1

/-- Top-level executable `O(log |F| + log V + log |P|)` LRAT + Extended-Resolution + Deletion checker. -/
def checkLRATERTree (fuel : Nat) (T : ClauseTree) (steps : LRATERTree) : Bool :=
  match checkLRATERTreeGo fuel steps T false with
  | some (_, true) => true
  | _ => false

private theorem execLRATERAction_sound {fuel : Nat} {act : LRATERAction}
    {T T' : ClauseTree} {done done' : Bool}
    (hExec : execLRATERAction fuel act T done = some (T', done')) :
    (Satisfiable T.toCNF → Satisfiable T'.toCNF) ∧
    (done' = true → ¬ Satisfiable T.toCNF) := by
  unfold execLRATERAction at hExec
  cases done with
  | true => simp at hExec
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hExec
      cases act with
      | delete ids =>
          injection hExec with hPair
          injection hPair with hT hD
          subst hT; subst hD
          exact ⟨eraseMany_preserves_satisfiable T ids, fun h => by cases h⟩
      | addRUP id C hints =>
          dsimp only at hExec
          cases hChk : checkLRATHints fuel T (AssignTree.empty.seedNegs fuel C) hints with
          | false => rw [hChk] at hExec; simp at hExec
          | true =>
              rw [hChk] at hExec
              simp only [ite_true] at hExec
              have hA0 : AssignCovers fuel (AssignTree.empty.seedNegs fuel C) (C.map Lit.neg) := by
                have h0 := assignCovers_seedNegs fuel C .empty [] (assignCovers_empty fuel [])
                simpa using h0
              have hRUP : IsRUP T.toCNF C := checkLRATHints_tree_sound hA0 hChk
              have hPres : Satisfiable T.toCNF → Satisfiable (T.set id C).toCNF := by
                rintro ⟨σ, hSat⟩
                refine ⟨σ, (evalCNF_eq_true_iff σ _).2 ?_⟩
                intro D hD
                rcases mem_toCNF_set hD with rfl | hOld
                · exact isRUP_sound hRUP σ hSat
                · exact (evalCNF_eq_true_iff σ T.toCNF).1 hSat D hOld
              cases C with
              | nil =>
                  injection hExec with hPair
                  injection hPair with hT hD
                  subst hT; subst hD
                  refine ⟨hPres, ?_⟩
                  intro _
                  rintro ⟨σ, hSat⟩
                  have hFalse : evalClause σ [] = true := isRUP_sound hRUP σ hSat
                  rw [evalClause_nil] at hFalse
                  cases hFalse
              | cons l ls =>
                  injection hExec with hPair
                  injection hPair with hT hD
                  subst hT; subst hD
                  exact ⟨hPres, fun h => by cases h⟩
      | addRAT id C rupHints ratHints =>
          cases C with
          | nil => cases hExec
          | cons p ls =>
              dsimp only at hExec
              cases hProp : propagateTreePartial fuel T
                  (AssignTree.empty.seedNegs fuel (p :: ls)) rupHints with
              | none => rw [hProp] at hExec; cases hExec
              | some AT1 =>
                  rw [hProp] at hExec
                  dsimp only at hExec
                  have hA0 : AssignCovers fuel (AssignTree.empty.seedNegs fuel (p :: ls))
                      ((p :: ls).map Lit.neg) := by
                    have h0 := assignCovers_seedNegs fuel (p :: ls) .empty [] (assignCovers_empty fuel [])
                    simpa using h0
                  rcases propagateTreePartial_sound hA0 hProp with ⟨A1, hCov1, hChain1⟩
                  cases hEmptyRat : ratHints.isEmpty with
                  | true =>
                      rw [hEmptyRat] at hExec
                      simp only [ite_true] at hExec
                      cases hAll : checkAllRATTreeBlocked fuel AT1 p T with
                      | false => rw [hAll] at hExec; simp at hExec
                      | true =>
                          rw [hAll] at hExec
                          simp only [ite_true] at hExec
                          injection hExec with hPair
                          injection hPair with hT hD
                          subst hT; subst hD
                          have hRAT : IsRAT T.toCNF (p :: ls) p :=
                            ⟨List.mem_cons_self .., checkAllRATTreeBlocked_sound hChain1 hCov1 hAll⟩
                          refine ⟨?_, fun h => by cases h⟩
                          intro hSat
                          have hSatExt : Satisfiable ((p :: ls) :: T.toCNF) :=
                            isRAT_preserves_satisfiable hRAT hSat
                          exact subset_preserves_satisfiable (fun D hD => by
                            rcases mem_toCNF_set hD with rfl | hOld
                            · exact List.mem_cons_self ..
                            · exact List.mem_cons_of_mem _ hOld) hSatExt
                  | false =>
                      rw [hEmptyRat] at hExec
                      simp only [Bool.false_eq_true, ↓reduceIte] at hExec
                      cases hAll : checkAllRATTree fuel T AT1 p ratHints (fun x => x) T with
                      | false => rw [hAll] at hExec; simp at hExec
                      | true =>
                          rw [hAll] at hExec
                          simp only [ite_true] at hExec
                          injection hExec with hPair
                          injection hPair with hT hD
                          subst hT; subst hD
                          have hRAT : IsRAT T.toCNF (p :: ls) p :=
                            ⟨List.mem_cons_self .., checkAllRATTree_sound hChain1 hCov1 hAll⟩
                          refine ⟨?_, fun h => by cases h⟩
                          intro hSat
                          have hSatExt : Satisfiable ((p :: ls) :: T.toCNF) :=
                            isRAT_preserves_satisfiable hRAT hSat
                          exact subset_preserves_satisfiable (fun D hD => by
                            rcases mem_toCNF_set hD with rfl | hOld
                            · exact List.mem_cons_self ..
                            · exact List.mem_cons_of_mem _ hOld) hSatExt

private theorem checkLRATERTreeGo_sound {fuel : Nat} :
    ∀ (steps : LRATERTree) (T T' : ClauseTree) (done done' : Bool),
      (done = true → ¬ Satisfiable T.toCNF) →
      checkLRATERTreeGo fuel steps T done = some (T', done') →
      (Satisfiable T.toCNF → Satisfiable T'.toCNF) ∧
      (done' = true → ¬ Satisfiable T.toCNF)
  | .nil, T, T', done, done', hDone, hGo => by
      unfold checkLRATERTreeGo at hGo
      injection hGo with hPair
      injection hPair with hT hD
      subst hT; subst hD
      exact ⟨fun h => h, hDone⟩
  | .one act, T, T', done, done', _, hGo =>
      execLRATERAction_sound hGo
  | .seq l r, T, T', done, done', hDone, hGo => by
      unfold checkLRATERTreeGo at hGo
      cases hL : checkLRATERTreeGo fuel l T done with
      | none => rw [hL] at hGo; cases hGo
      | some p =>
          rw [hL] at hGo
          rcases p with ⟨T1, d1⟩
          rcases checkLRATERTreeGo_sound l T T1 done d1 hDone hL with ⟨hPresL, hUnsatL⟩
          exact ⟨fun hSat => (checkLRATERTreeGo_sound r T1 T' d1 done'
              (fun hd1 _ => hUnsatL hd1 hSat) hGo).1 (hPresL hSat),
            fun hd' hSat => (checkLRATERTreeGo_sound r T1 T' d1 done'
              (fun hd1 _ => hUnsatL hd1 hSat) hGo).2 hd' (hPresL hSat)⟩

/--
Master `O(log |F| + log V + log |P|)` LRAT + Extended-Resolution + Deletion Soundness Theorem:
Any `ClauseTree` `T` and balanced `LRATERTree` `steps` passing `checkLRATERTree fuel T steps = true`
(verified by pure Lean 4.36.0 kernel `rfl`) certifies `¬ Satisfiable T.toCNF`.
Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/
theorem checkLRATERTree_unsat_sound {fuel : Nat} {T : ClauseTree} {steps : LRATERTree}
    (h : checkLRATERTree fuel T steps = true) :
    ¬ Satisfiable T.toCNF := by
  unfold checkLRATERTree at h
  cases hGo : checkLRATERTreeGo fuel steps T false with
  | none => rw [hGo] at h; cases h
  | some p =>
      rw [hGo] at h
      rcases p with ⟨T', done'⟩
      cases done' with
      | false => cases h
      | true =>
          exact (checkLRATERTreeGo_sound steps T T' false true (fun hf => by cases hf) hGo).2 rfl

/-! ## 4. Van der Waerden `W(2; k1, k2)` Symmetry-Breaking Equisatisfiability -/

/-- A 2-coloring `col : Nat → Bool` of `{1..n}` avoids monochromatic `b`-colored APs of length `k`. -/
def VdWAvoidsAP (n k : Nat) (b : Bool) (col : Nat → Bool) : Prop :=
  ∀ a d : Nat, 1 ≤ a → 1 ≤ d → a + (k - 1) * d ≤ n →
    ∃ j : Nat, j < k ∧ col (a + j * d) ≠ b

/-- Reversal symmetry `ρ(c)(i) = c(n + 1 - i)` preserves `VdWAvoidsAP` for ANY `(n, k, b)`. -/
theorem vdw_reversal_preserves_ap_free (n k : Nat) (b : Bool) (col : Nat → Bool) :
    VdWAvoidsAP n k b (fun i => col (n + 1 - i)) ↔ VdWAvoidsAP n k b col := by
  have hOneWay : ∀ (f : Nat → Bool),
      VdWAvoidsAP n k b f → VdWAvoidsAP n k b (fun i => f (n + 1 - i)) := by
    intro f hAvoid a d ha hd hle
    let a' := n + 1 - (a + (k - 1) * d)
    have ha' : 1 ≤ a' := by omega
    have hle' : a' + (k - 1) * d ≤ n := by omega
    rcases hAvoid a' d ha' hd hle' with ⟨j', hj', hne⟩
    refine ⟨k - 1 - j', by omega, ?_⟩
    have hIdx : n + 1 - (a + (k - 1 - j') * d) = a' + j' * d := by
      have hMul : (k - 1 - j') * d + j' * d = (k - 1) * d := by
        rw [← Nat.add_mul]
        have hk : k - 1 - j' + j' = k - 1 := by omega
        rw [hk]
      omega
    dsimp only
    rw [hIdx]
    exact hne
  constructor
  · intro hRev a d ha hd hle
    rcases hOneWay (fun i => col (n + 1 - i)) hRev a d ha hd hle with ⟨j, hj, hne⟩
    refine ⟨j, hj, ?_⟩
    have hBound : a + j * d ≤ n := by
      have hMulLe : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
      omega
    have hDbl : n + 1 - (n + 1 - (a + j * d)) = a + j * d := by omega
    dsimp only at hne
    rw [hDbl] at hne
    exact hne
  · exact hOneWay col

/-- Color-swap symmetry `τ(c)(i) = !c(i)` preserves symmetric `W(2; k, k)` AP-freeness. -/
theorem vdw_color_swap_preserves_ap_free (n k : Nat) (col : Nat → Bool) :
    (VdWAvoidsAP n k true (fun i => !(col i)) ∧ VdWAvoidsAP n k false (fun i => !(col i))) ↔
      (VdWAvoidsAP n k true col ∧ VdWAvoidsAP n k false col) := by
  have hT : ∀ x : Bool, ((!x) ≠ true) ↔ (x ≠ false) := by intro x; cases x <;> decide
  have hF : ∀ x : Bool, ((!x) ≠ false) ↔ (x ≠ true) := by intro x; cases x <;> decide
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun a d ha hd hle => ?_, fun a d ha hd hle => ?_⟩
    · rcases h2 a d ha hd hle with ⟨j, hj, hne⟩
      exact ⟨j, hj, (hF _).1 hne⟩
    · rcases h1 a d ha hd hle with ⟨j, hj, hne⟩
      exact ⟨j, hj, (hT _).1 hne⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun a d ha hd hle => ?_, fun a d ha hd hle => ?_⟩
    · rcases h2 a d ha hd hle with ⟨j, hj, hne⟩
      exact ⟨j, hj, (hT _).2 hne⟩
    · rcases h1 a d ha hd hle with ⟨j, hj, hne⟩
      exact ⟨j, hj, (hF _).2 hne⟩

end LRATTreeBridge

end VLMath
