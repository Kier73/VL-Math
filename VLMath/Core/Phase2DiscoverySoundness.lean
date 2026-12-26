import VLMath.Core.Phase2DiscoveryDefs

/-!
# Phase 2 Discovery Formal Soundness Proofs (`Phase2DiscoverySoundness`)

Pure core Lean 4.36.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Matches EVERY theorem in `specs/FrozenPhase2DiscoverySpecs.lean` for 6-kernel verification under
`lake comparator --paranoid`.
-/

namespace VLMath

namespace Phase2Discovery

open Stage30ComputationSoundness
open Stage30WitnessBridge

/-! ## 1. Cube-and-Conquer & Linear-Time LRAT Soundness -/

private theorem exists_false_cube (σ : Assign) :
    ∀ (cubes : List (List Lit)),
      ¬ (∀ D ∈ cubes.map negateCube, evalClause σ D = true) →
      ∃ C ∈ cubes, evalClause σ (negateCube C) = false
  | [], hNotAll => by
      exfalso
      apply hNotAll
      intro D hD
      cases hD
  | C :: rest, hNotAll => by
      cases hC : evalClause σ (negateCube C) with
      | false =>
          exact ⟨C, List.mem_cons_self .., hC⟩
      | true =>
          have hNotRest : ¬ (∀ D ∈ rest.map negateCube, evalClause σ D = true) := by
            intro hR
            apply hNotAll
            intro D hD
            rcases List.mem_cons.1 hD with rfl | hDrest
            · exact hC
            · exact hR D hDrest
          rcases exists_false_cube σ rest hNotRest with ⟨C', hMem, hF⟩
          exact ⟨C', List.mem_cons_of_mem C hMem, hF⟩

theorem cube_and_conquer_unsat_sound
    {F : CNF} {cubes : List (List Lit)}
    (hLeaves : ∀ C ∈ cubes, ¬ Satisfiable (withCube F C))
    (hCover : ¬ Satisfiable (cubes.map negateCube)) :
    ¬ Satisfiable F := by
  rintro ⟨σ, hF⟩
  have hNotAll : ¬ (∀ D ∈ cubes.map negateCube, evalClause σ D = true) := by
    intro hAll
    exact hCover ⟨σ, (evalCNF_eq_true_iff σ (cubes.map negateCube)).2 hAll⟩
  rcases exists_false_cube σ cubes hNotAll with ⟨C, hCmem, hCfalse⟩
  apply hLeaves C hCmem
  refine ⟨σ, (evalCNF_eq_true_iff σ (withCube F C)).2 ?_⟩
  intro D hD
  unfold withCube at hD
  rcases List.mem_append.1 hD with hUnit | hInF
  · rcases List.mem_map.1 hUnit with ⟨l, hlC, rfl⟩
    have hlTrue : evalLit σ l = true := by
      cases hlv : evalLit σ l with
      | true => rfl
      | false =>
          have hNegMem : l.neg ∈ negateCube C := List.mem_map.2 ⟨l, hlC, rfl⟩
          have hNegTrue : evalLit σ l.neg = true := by rw [evalLit_neg, hlv]; rfl
          have hSatNeg : evalClause σ (negateCube C) = true :=
            (evalClause_eq_true_iff σ (negateCube C)).2 ⟨l.neg, hNegMem, hNegTrue⟩
          rw [hCfalse] at hSatNeg
          cases hSatNeg
    exact (evalClause_eq_true_iff σ [l]).2 ⟨l, List.mem_cons_self .., hlTrue⟩
  · exact (evalCNF_eq_true_iff σ F).1 hF D hInF

private theorem scanClauseUnder_sound {fuel : Nat} {AT : AssignTree} {A : List Lit}
    (hCov : AssignCovers fuel AT A) :
    ∀ {C : Clause},
      (scanClauseUnder fuel AT C = .falsified → ∀ l ∈ C, l.neg ∈ A) ∧
      (∀ u : Lit, scanClauseUnder fuel AT C = .unit u →
        u ∈ C ∧ ∀ l ∈ C, l ≠ u → l.neg ∈ A)
  | [] => by
      refine ⟨?_, ?_⟩
      · intro _ l hl; cases hl
      · intro u hu; cases hu
  | x :: rest => by
      have ih := scanClauseUnder_sound hCov (C := rest)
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
                    cases hEq : (x == u) with
                    | true => rw [hEq] at hF; simp at hF
                    | false => rw [hEq] at hF; simp at hF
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

private theorem checkLRATHints_sound {fuel : Nat} {T : ClauseTree} {F : CNF}
    {AT : AssignTree} {A : List Lit} {hints : List BinIdx}
    (hTCov : TreeCovers T F) (hACov : AssignCovers fuel AT A)
    (h : checkLRATHints fuel T AT hints = true) : UPConflict F A := by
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
              exact UPConflict.directConflict A C (hTCov hid C hGet)
                ((scanClauseUnder_sound hACov).1 hScan)
          | unit u =>
              rw [hScan] at h
              rcases (scanClauseUnder_sound hACov).2 u hScan with ⟨huC, hOthers⟩
              exact UPConflict.unitProp A C u (hTCov hid C hGet) huC hOthers
                (ih (assignCovers_setLit hACov u) h)

private theorem checkLRATTreeGo_sound {fuel : Nat} :
    ∀ (steps : LRATTree) (T T' : ClauseTree) (F0 F : CNF) (done done' : Bool),
      TreeCovers T F →
      (∀ σ : Assign, evalCNF σ F0 = true → evalCNF σ F = true) →
      (done = true → ¬ Satisfiable F0) →
      checkLRATTreeGo fuel steps T done = some (T', done') →
      ∃ F' : CNF,
        TreeCovers T' F' ∧
        (∀ σ : Assign, evalCNF σ F0 = true → evalCNF σ F' = true) ∧
        (done' = true → ¬ Satisfiable F0)
  | .nil, T, T', _F0, F, done, done', hCov, hEnt, hDone, hGo => by
      unfold checkLRATTreeGo at hGo
      injection hGo with hPair
      injection hPair with hT hD
      subst hT; subst hD
      exact ⟨F, hCov, hEnt, hDone⟩
  | .one st, T, T', F0, F, done, done', hCov, hEnt, _hDone, hGo => by
      unfold checkLRATTreeGo at hGo
      cases done with
      | true => simp at hGo
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hGo
          cases hH : checkLRATHints fuel T (AssignTree.empty.seedNegs fuel st.clause) st.hints with
          | false => rw [hH] at hGo; simp at hGo
          | true =>
              rw [hH] at hGo
              simp only [ite_true] at hGo
              have hACov : AssignCovers fuel (AssignTree.empty.seedNegs fuel st.clause)
                  (st.clause.map Lit.neg) := by
                have h0 := assignCovers_seedNegs fuel st.clause .empty [] (assignCovers_empty fuel [])
                simpa using h0
              have hRUP : IsRUP F st.clause := checkLRATHints_sound hCov hACov hH
              cases hCl : st.clause with
              | nil =>
                  rw [hCl] at hGo hRUP
                  injection hGo with hPair
                  injection hPair with hT hD
                  subst hT; subst hD
                  refine ⟨[] :: F, treeCovers_set hCov st.id [], ?_, ?_⟩
                  · intro σ hF0
                    have hF : evalCNF σ F = true := hEnt σ hF0
                    have hEmpty : evalClause σ [] = true := isRUP_sound hRUP σ hF
                    rw [evalClause_nil] at hEmpty
                    cases hEmpty
                  · intro _
                    rintro ⟨σ, hF0⟩
                    have hEmpty : evalClause σ [] = true := isRUP_sound hRUP σ (hEnt σ hF0)
                    rw [evalClause_nil] at hEmpty
                    cases hEmpty
              | cons l ls =>
                  rw [hCl] at hGo hRUP
                  injection hGo with hPair
                  injection hPair with hT hD
                  subst hT; subst hD
                  refine ⟨(l :: ls) :: F, treeCovers_set hCov st.id (l :: ls), ?_, ?_⟩
                  · intro σ hF0
                    have hF : evalCNF σ F = true := hEnt σ hF0
                    have hC : evalClause σ (l :: ls) = true := isRUP_sound hRUP σ hF
                    rw [evalCNF_eq_true_iff] at hF ⊢
                    intro D hD
                    rcases List.mem_cons.1 hD with rfl | hDF
                    · exact hC
                    · exact hF D hDF
                  · intro hFalse; cases hFalse
  | .seq l r, T, T', F0, F, done, done', hCov, hEnt, hDone, hGo => by
      unfold checkLRATTreeGo at hGo
      cases hL : checkLRATTreeGo fuel l T done with
      | none => rw [hL] at hGo; cases hGo
      | some p =>
          rw [hL] at hGo
          rcases p with ⟨T1, d1⟩
          rcases checkLRATTreeGo_sound l T T1 F0 F done d1 hCov hEnt hDone hL with
            ⟨F1, hCov1, hEnt1, hDone1⟩
          exact checkLRATTreeGo_sound r T1 T' F0 F1 d1 done' hCov1 hEnt1 hDone1 hGo

theorem checkLRATTree_unsat_sound
    {fuel : Nat} {T : ClauseTree} {steps : LRATTree}
    (hCheck : checkLRATTree fuel T steps = true) :
    ¬ Satisfiable T.toCNF := by
  unfold checkLRATTree at hCheck
  cases hGo : checkLRATTreeGo fuel steps T false with
  | none => rw [hGo] at hCheck; cases hCheck
  | some p =>
      rw [hGo] at hCheck
      rcases p with ⟨T', done'⟩
      cases done' with
      | false => cases hCheck
      | true =>
          rcases checkLRATTreeGo_sound steps T T' T.toCNF T.toCNF false true
              (treeCovers_toCNF T) (fun _ h => h) (fun h => by cases h) hGo with
            ⟨_, _, _, hUnsat⟩
          exact hUnsat rfl

/-! ## 2. Multi-Regime Busy Beaver Deciders (CTL / Weighted-FSA & Translated Cyclers) -/

private theorem allLt_sound {n : Nat} {p : Nat → Bool} (h : allLt n p = true) :
    ∀ k : Nat, k < n → p k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ m ih =>
      unfold allLt at h
      cases h1 : p m with
      | false => rw [h1] at h; cases h
      | true =>
          rw [h1] at h
          intro k hk
          by_cases hkm : k = m
          · subst hkm; exact h1
          · exact ih h k (by omega)

private theorem tmRunFrom_add (M : GeneralTM) :
    ∀ (a b : Nat) (c : TapeCfg),
      tmRunFrom M (a + b) c =
        match tmRunFrom M a c with
        | none => none
        | some c' => tmRunFrom M b c'
  | 0, b, c => by simp [tmRunFrom]
  | a + 1, b, c => by
      have hNat : a + 1 + b = (a + b) + 1 := by omega
      rw [hNat]
      simp only [tmRunFrom]
      cases hStep : tmStep M c with
      | none => rfl
      | some c' => exact tmRunFrom_add M a b c'

private theorem tmRunFrom_prefix_ne_none {M : GeneralTM} {t k : Nat} {c : TapeCfg}
    (hSome : tmRunFrom M (t + k) c ≠ none) :
    tmRunFrom M t c ≠ none := by
  intro hNone
  rw [tmRunFrom_add M t k c, hNone] at hSome
  exact hSome rfl

private theorem evalDFA_consTape (delta : Nat → Nat → Nat) (init : Nat)
    (hZero : delta init 0 = init) (a : Nat) (xs : List Nat) :
    evalDFA delta init (consTape a xs) = delta (evalDFA delta init xs) a := by
  cases a with
  | zero =>
      cases xs with
      | nil => simpa [consTape, evalDFA] using hZero.symm
      | cons y ys => rfl
  | succ a' => rfl

private theorem evalDFA_lt (delta : Nat → Nat → Nat) (init num numSyms : Nat)
    (hInit : init < num)
    (hClosed : ∀ s < num, ∀ a < numSyms, delta s a < num) :
    ∀ xs : List Nat, (∀ a ∈ xs, a < numSyms) → evalDFA delta init xs < num
  | [], _ => hInit
  | x :: xs, hAll =>
      hClosed (evalDFA delta init xs)
        (evalDFA_lt delta init num numSyms hInit hClosed xs (fun a ha => hAll a (List.mem_cons_of_mem x ha)))
        x (hAll x (List.mem_cons_self ..))

private theorem consTape_all_lt {numSyms a : Nat} {xs : List Nat}
    (ha : a < numSyms) (hxs : ∀ y ∈ xs, y < numSyms) :
    ∀ y ∈ consTape a xs, y < numSyms := by
  cases a with
  | zero =>
      cases xs with
      | nil => intro y hy; cases hy
      | cons z zs =>
          intro y hy
          rcases List.mem_cons.1 hy with rfl | hMem
          · exact ha
          · exact hxs y hMem
  | succ a' =>
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hMem
      · exact ha
      · exact hxs y hMem

private theorem list_all_lt_of_bool {numSyms : Nat} {xs : List Nat}
    (h : xs.all (fun a => decide (a < numSyms)) = true) :
    ∀ a ∈ xs, a < numSyms := by
  intro a ha
  exact of_decide_eq_true ((List.all_eq_true.1 h) a ha)

theorem checkCTLCert_non_halting_sound
    (M : GeneralTM) (cert : CTLCert)
    (hCert : checkCTLCert M cert = true) :
    ∀ t : Nat, tmRun M t ≠ none := by
  unfold checkCTLCert at hCert
  dsimp only at hCert
  simp only [Bool.and_eq_true] at hCert
  rcases hCert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hSymPosB, hNumLB⟩, hNumRB⟩, hInitLB⟩, hInitRB⟩, hZeroLB⟩, hZeroRB⟩, hDeltaLB⟩, hDeltaRB⟩, hEntryB⟩, hClosureB⟩
  have hSymPos : 0 < M.numSyms := of_decide_eq_true hSymPosB
  have hInitL : cert.initL < cert.numL := of_decide_eq_true hInitLB
  have hInitR : cert.initR < cert.numR := of_decide_eq_true hInitRB
  have hZeroL : cert.deltaL cert.initL 0 = cert.initL := eq_of_beq hZeroLB
  have hZeroR : cert.deltaR cert.initR 0 = cert.initR := eq_of_beq hZeroRB
  have hDeltaL : ∀ s < cert.numL, ∀ a < M.numSyms, cert.deltaL s a < cert.numL := fun s hs a ha =>
    of_decide_eq_true (allLt_sound (allLt_sound hDeltaLB s hs) a ha)
  have hDeltaR : ∀ s < cert.numR, ∀ a < M.numSyms, cert.deltaR s a < cert.numR := fun s hs a ha =>
    of_decide_eq_true (allLt_sound (allLt_sound hDeltaRB s hs) a ha)

  -- Unpack checkCTLEntry
  unfold checkCTLEntry at hEntryB
  cases hEntryRun : tmRun M cert.entryStep with
  | none => rw [hEntryRun] at hEntryB; cases hEntryB
  | some c0 =>
      rw [hEntryRun] at hEntryB
      dsimp only at hEntryB
      simp only [Bool.and_eq_true] at hEntryB
      rcases hEntryB with ⟨⟨⟨⟨⟨hSt0B, hL0B⟩, hR0B⟩, _⟩, _⟩, hInv0⟩
      let Valid : TapeCfg → Prop := fun c =>
        c.state < M.numStates ∧
        (∀ a ∈ c.left, a < M.numSyms) ∧
        (∀ a ∈ c.right, a < M.numSyms) ∧
        cert.inv (evalDFA cert.deltaL cert.initL c.left) c.state (evalDFA cert.deltaR cert.initR c.right) = true
      have hValid0 : Valid c0 :=
        ⟨of_decide_eq_true hSt0B, list_all_lt_of_bool hL0B, list_all_lt_of_bool hR0B, hInv0⟩

      -- One-step closure under `tmStep M`
      have hStep : ∀ c : TapeCfg, Valid c → ∃ c', tmStep M c = some c' ∧ Valid c' := by
        intro c ⟨hSt, hLall, hRall, hInv⟩
        let sL := evalDFA cert.deltaL cert.initL c.left
        let sR := evalDFA cert.deltaR cert.initR c.right
        have hsL : sL < cert.numL := evalDFA_lt cert.deltaL cert.initL cert.numL M.numSyms hInitL hDeltaL c.left hLall
        have hsR : sR < cert.numR := evalDFA_lt cert.deltaR cert.initR cert.numR M.numSyms hInitR hDeltaR c.right hRall
        -- Extract head symbol `a` and right tail `rt`
        let a := match c.right with | [] => 0 | x :: _ => x
        let rt := match c.right with | [] => [] | _ :: xs => xs
        have ha : a < M.numSyms := by
          dsimp only [a]
          cases hR : c.right with
          | nil => exact hSymPos
          | cons x xs => exact hRall x (by rw [hR]; exact List.mem_cons_self ..)
        have hrtAll : ∀ y ∈ rt, y < M.numSyms := by
          dsimp only [rt]
          cases hR : c.right with
          | nil => intro y hy; cases hy
          | cons x xs =>
              intro y hy
              exact hRall y (by rw [hR]; exact List.mem_cons_of_mem x hy)
        let sR' := evalDFA cert.deltaR cert.initR rt
        have hsR' : sR' < cert.numR := evalDFA_lt cert.deltaR cert.initR cert.numR M.numSyms hInitR hDeltaR rt hrtAll
        have hsR_eq : cert.deltaR sR' a = sR := by
          dsimp only [a, rt, sR', sR]
          cases hR : c.right with
          | nil => simpa [evalDFA] using hZeroR
          | cons x xs => rfl

        -- Instantiate closure check at `(sL, c.state, sR, sR', a)`
        have hCl1 := allLt_sound (allLt_sound (allLt_sound hClosureB sL hsL) c.state hSt) sR hsR
        have hInv' : cert.inv sL c.state sR = true := hInv
        rw [hInv'] at hCl1
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hCl1
        have hCl2 := allLt_sound (allLt_sound hCl1 sR' hsR') a ha
        have hNeR : (cert.deltaR sR' a != sR) = false := by
          change (!(cert.deltaR sR' a == sR)) = false
          rw [hsR_eq, beq_self_eq_true]
          rfl
        rw [hNeR] at hCl2
        simp only [Bool.false_eq_true, ↓reduceIte] at hCl2
        cases hTr : M.delta c.state a with
        | none => rw [hTr] at hCl2; cases hCl2
        | some tr =>
            rw [hTr] at hCl2
            dsimp only at hCl2
            simp only [Bool.and_eq_true] at hCl2
            rcases hCl2 with ⟨⟨hWrB, hNsB⟩, hDirOk⟩
            have hWr : tr.write < M.numSyms := of_decide_eq_true hWrB
            have hNs : tr.nextState < M.numStates := of_decide_eq_true hNsB
            cases hDir : tr.dir with
            | R =>
                rw [hDir] at hDirOk
                refine ⟨TapeCfg.mk (consTape tr.write c.left) tr.nextState rt, ?_, ?_⟩
                · unfold tmStep
                  change (match M.delta c.state a with | none => none | some tr => match tr.dir with
                    | .R => some (TapeCfg.mk (consTape tr.write c.left) tr.nextState rt)
                    | .L => _) = _
                  rw [hTr]; dsimp only; rw [hDir]
                · refine ⟨hNs, consTape_all_lt hWr hLall, hrtAll, ?_⟩
                  rw [evalDFA_consTape cert.deltaL cert.initL hZeroL]
                  exact hDirOk
            | L =>
                rw [hDir] at hDirOk
                let b := match c.left with | [] => 0 | y :: _ => y
                let lt := match c.left with | [] => [] | _ :: ys => ys
                have hb : b < M.numSyms := by
                  dsimp only [b]
                  cases hL : c.left with
                  | nil => exact hSymPos
                  | cons y ys => exact hLall y (by rw [hL]; exact List.mem_cons_self ..)
                have hltAll : ∀ y ∈ lt, y < M.numSyms := by
                  dsimp only [lt]
                  cases hL : c.left with
                  | nil => intro y hy; cases hy
                  | cons y ys =>
                      intro z hz
                      exact hLall z (by rw [hL]; exact List.mem_cons_of_mem y hz)
                let sL' := evalDFA cert.deltaL cert.initL lt
                have hsL' : sL' < cert.numL := evalDFA_lt cert.deltaL cert.initL cert.numL M.numSyms hInitL hDeltaL lt hltAll
                have hsL_eq : cert.deltaL sL' b = sL := by
                  dsimp only [b, lt, sL', sL]
                  cases hL : c.left with
                  | nil => simpa [evalDFA] using hZeroL
                  | cons y ys => rfl
                have hClL := allLt_sound (allLt_sound hDirOk sL' hsL') b hb
                have hNeL : (cert.deltaL sL' b != sL) = false := by
                  change (!(cert.deltaL sL' b == sL)) = false
                  rw [hsL_eq, beq_self_eq_true]
                  rfl
                rw [hNeL] at hClL
                simp only [Bool.false_eq_true, ↓reduceIte] at hClL
                refine ⟨TapeCfg.mk lt tr.nextState (consTape b (consTape tr.write rt)), ?_, ?_⟩
                · unfold tmStep
                  change (match M.delta c.state a with | none => none | some tr => match tr.dir with
                    | .R => _
                    | .L => some (TapeCfg.mk lt tr.nextState (consTape b (consTape tr.write rt)))) = _
                  rw [hTr]; dsimp only; rw [hDir]
                · refine ⟨hNs, hltAll, consTape_all_lt hb (consTape_all_lt hWr hrtAll), ?_⟩
                  rw [evalDFA_consTape cert.deltaR cert.initR hZeroR,
                      evalDFA_consTape cert.deltaR cert.initR hZeroR]
                  exact hClL

      -- Induction from `c0`
      have hInf : ∀ k : Nat, ∃ ck : TapeCfg, tmRunFrom M k c0 = some ck ∧ Valid ck := by
        intro k
        induction k with
        | zero => exact ⟨c0, rfl, hValid0⟩
        | succ k ih =>
            rcases ih with ⟨ck, hRunK, hValK⟩
            rcases hStep ck hValK with ⟨ck', hStepK, hValK'⟩
            refine ⟨ck', ?_, hValK'⟩
            rw [tmRunFrom_add M k 1 c0, hRunK]
            simp [tmRunFrom, hStepK]

      intro t
      by_cases hLt : t ≤ cert.entryStep
      · have hEq : cert.entryStep = t + (cert.entryStep - t) := by omega
        have hNe : tmRunFrom M (t + (cert.entryStep - t)) initCfg ≠ none := by
          rw [← hEq]
          change tmRun M cert.entryStep ≠ none
          rw [hEntryRun]
          intro h; cases h
        exact tmRunFrom_prefix_ne_none hNe
      · have hEq : t = cert.entryStep + (t - cert.entryStep) := by omega
        unfold tmRun
        rw [hEq, tmRunFrom_add M cert.entryStep (t - cert.entryStep) initCfg]
        change (match tmRun M cert.entryStep with | none => none | some c' => _) ≠ none
        rw [hEntryRun]
        dsimp only
        rcases hInf (t - cert.entryStep) with ⟨ck, hRun, _⟩
        rw [hRun]
        intro h; cases h

private theorem tmStepNoLeftUnderflow_append {M : GeneralTM} {l l' r r' : List Nat} {q q' : Nat}
    (h : tmStepNoLeftUnderflow M ⟨l, q, r⟩ = some ⟨l', q', r'⟩) (tail : List Nat) :
    tmStep M ⟨l ++ tail, q, r⟩ = some ⟨l' ++ tail, q', r'⟩ := by
  unfold tmStepNoLeftUnderflow at h
  unfold tmStep
  cases r with
  | nil =>
      dsimp only at h ⊢
      cases hTr : M.delta q 0 with
      | none => rw [hTr] at h; dsimp only at h; cases h
      | some tr =>
          rw [hTr] at h; dsimp only at h ⊢
          cases hDir : tr.dir with
          | R =>
              rw [hDir] at h; dsimp only at h ⊢
              cases l with
              | nil =>
                  cases hWr : tr.write with
                  | zero => rw [hWr] at h; cases h
                  | succ w' =>
                      rw [hWr] at h
                      injection h with hCfg; injection hCfg with hl hq hr
                      subst hl; subst hq; subst hr; rfl
              | cons hd tl =>
                  injection h with hCfg; injection hCfg with hl hq hr
                  subst hl; subst hq; subst hr
                  cases tr.write <;> rfl
          | L =>
              rw [hDir] at h; dsimp only at h ⊢
              cases l with
              | nil => cases h
              | cons b lt =>
                  injection h with hCfg; injection hCfg with hl hq hr
                  subst hl; subst hq; subst hr; rfl
  | cons x xs =>
      dsimp only at h ⊢
      cases hTr : M.delta q x with
      | none => rw [hTr] at h; dsimp only at h; cases h
      | some tr =>
          rw [hTr] at h; dsimp only at h ⊢
          cases hDir : tr.dir with
          | R =>
              rw [hDir] at h; dsimp only at h ⊢
              cases l with
              | nil =>
                  cases hWr : tr.write with
                  | zero => rw [hWr] at h; cases h
                  | succ w' =>
                      rw [hWr] at h
                      injection h with hCfg; injection hCfg with hl hq hr
                      subst hl; subst hq; subst hr; rfl
              | cons hd tl =>
                  injection h with hCfg; injection hCfg with hl hq hr
                  subst hl; subst hq; subst hr
                  cases tr.write <;> rfl
          | L =>
              rw [hDir] at h; dsimp only at h ⊢
              cases l with
              | nil => cases h
              | cons b lt =>
                  injection h with hCfg; injection hCfg with hl hq hr
                  subst hl; subst hq; subst hr; rfl

private theorem tmRunNoLeftUnderflow_append {M : GeneralTM} :
    ∀ (k : Nat) (l l' r r' : List Nat) (q q' : Nat),
      tmRunNoLeftUnderflow M k ⟨l, q, r⟩ = some ⟨l', q', r'⟩ →
      ∀ tail : List Nat, tmRunFrom M k ⟨l ++ tail, q, r⟩ = some ⟨l' ++ tail, q', r'⟩
  | 0, l, l', r, r', q, q', h, tail => by
      unfold tmRunNoLeftUnderflow at h
      injection h with hCfg
      injection hCfg with hl hq hr
      subst hl; subst hq; subst hr
      rfl
  | k + 1, l, l', r, r', q, q', h, tail => by
      unfold tmRunNoLeftUnderflow at h
      cases hStep : tmStepNoLeftUnderflow M ⟨l, q, r⟩ with
      | none => rw [hStep] at h; cases h
      | some c1 =>
          rw [hStep] at h
          rcases c1 with ⟨l1, q1, r1⟩
          unfold tmRunFrom
          rw [tmStepNoLeftUnderflow_append hStep tail]
          exact tmRunNoLeftUnderflow_append k l1 l' r1 r' q1 q' h tail

theorem checkTranslatedCyclerCert_non_halting_sound
    (M : GeneralTM) (cert : TranslatedCyclerCert)
    (hCert : checkTranslatedCyclerCert M cert = true) :
    ∀ t : Nat, tmRun M t ≠ none := by
  unfold checkTranslatedCyclerCert at hCert
  simp only [Bool.and_eq_true] at hCert
  rcases hCert with ⟨⟨hPerB, hEntryB⟩, hLoopB⟩
  have hPerPos : 0 < cert.period := of_decide_eq_true hPerB
  have hEntry : tmRun M cert.entryStep = some ⟨cert.winLeft ++ cert.tailLeft, cert.state, cert.rightTape⟩ :=
    eq_of_beq hEntryB
  have hLoop : tmRunNoLeftUnderflow M cert.period ⟨cert.winLeft, cert.state, cert.rightTape⟩ =
      some ⟨cert.winLeft ++ cert.deltaLeft, cert.state, cert.rightTape⟩ :=
    eq_of_beq hLoopB

  have hIter : ∀ n : Nat, ∃ tail : List Nat,
      tmRunFrom M (n * cert.period) ⟨cert.winLeft ++ cert.tailLeft, cert.state, cert.rightTape⟩ =
        some ⟨cert.winLeft ++ tail, cert.state, cert.rightTape⟩ := by
    intro n
    induction n with
    | zero =>
        exact ⟨cert.tailLeft, by simp [Nat.zero_mul, tmRunFrom]⟩
    | succ n ih =>
        rcases ih with ⟨tail, hRun⟩
        refine ⟨cert.deltaLeft ++ tail, ?_⟩
        have hMul : (n + 1) * cert.period = n * cert.period + cert.period := by
          rw [Nat.add_mul, Nat.one_mul]
        rw [hMul, tmRunFrom_add M (n * cert.period) cert.period ⟨cert.winLeft ++ cert.tailLeft, cert.state, cert.rightTape⟩, hRun]
        have hStep := tmRunNoLeftUnderflow_append cert.period cert.winLeft
          (cert.winLeft ++ cert.deltaLeft) cert.rightTape cert.rightTape cert.state cert.state hLoop tail
        simpa [List.append_assoc] using hStep

  intro t
  have hLe : t ≤ cert.entryStep + t * cert.period := by
    have h1 : t * 1 ≤ t * cert.period := Nat.mul_le_mul_left t hPerPos
    omega
  have hTargetNe : tmRunFrom M (cert.entryStep + t * cert.period) initCfg ≠ none := by
    rw [tmRunFrom_add M cert.entryStep (t * cert.period) initCfg]
    change (match tmRun M cert.entryStep with | none => none | some c' => _) ≠ none
    rw [hEntry]
    dsimp only
    rcases hIter t with ⟨tail, hRun⟩
    rw [hRun]
    intro h; cases h
  have hEq : cert.entryStep + t * cert.period = t + (cert.entryStep + t * cert.period - t) := by omega
  rw [hEq] at hTargetNe
  exact tmRunFrom_prefix_ne_none hTargetNe

/-! ## 3. Exact Raw-TM Cryptid Reductions (`Hydra` BB(2,5) & `Antihydra` BB(6)) -/

private theorem replicate_append_cons {α : Type} (x : α) :
    ∀ (n : Nat) (xs : List α), List.replicate n x ++ (x :: xs) = List.replicate (n + 1) x ++ xs
  | 0, _ => rfl
  | n + 1, xs => by
      simp only [List.replicate_succ, List.cons_append]
      exact congrArg (x :: ·) (replicate_append_cons x n xs)

private theorem replicate_append_two {α : Type} (x : α) (n : Nat) (xs : List α) :
    List.replicate n x ++ (x :: x :: xs) = List.replicate (n + 2) x ++ xs := by
  rw [replicate_append_cons x n (x :: xs), replicate_append_cons x (n + 1) xs]

private theorem replicate_add_one {α : Type} (x : α) (n : Nat) :
    List.replicate (n + 1) x = List.replicate n x ++ [x] := by
  simpa using (replicate_append_cons x n []).symm

private theorem replicate_add_two {α : Type} (x : α) (n : Nat) :
    List.replicate (n + 2) x = List.replicate n x ++ [x, x] := by
  simpa using (replicate_append_two x n []).symm

private theorem tmRunFrom_trans {M : GeneralTM} {d1 d2 : Nat} {c1 c2 c3 : TapeCfg}
    (h1 : tmRunFrom M d1 c1 = some c2) (h2 : tmRunFrom M d2 c2 = some c3) :
    tmRunFrom M (d1 + d2) c1 = some c3 := by
  rw [tmRunFrom_add M d1 d2 c1, h1]
  exact h2

private theorem tmRunFrom_trans_none {M : GeneralTM} {d1 d2 : Nat} {c1 c2 : TapeCfg}
    (h1 : tmRunFrom M d1 c1 = some c2) (h2 : tmRunFrom M d2 c2 = none) :
    tmRunFrom M (d1 + d2) c1 = none := by
  rw [tmRunFrom_add M d1 d2 c1, h1]
  exact h2

/-! ### 3a. `Hydra` (`BB(2,5)`) Exact Formal Macro-Step Reduction -/

theorem hydra_init_reaches_canonical :
    tmRun hydraTM 20 = some (hydraCfg 3 0) := rfl

private theorem hydra_right_3s :
    ∀ (k : Nat) (L : List Nat) (r0 : Nat) (rs : List Nat),
      tmRunFrom hydraTM (3 * k) ⟨L, 0, 0 :: (List.replicate k 3 ++ (r0 :: rs))⟩ =
        some ⟨List.replicate k 3 ++ L, 0, 0 :: r0 :: rs⟩
  | 0, L, r0, rs => rfl
  | k + 1, L, r0, rs => by
      have h3 : tmRunFrom hydraTM 3 ⟨L, 0, 0 :: 3 :: (List.replicate k 3 ++ (r0 :: rs))⟩ =
          some ⟨3 :: L, 0, 0 :: (List.replicate k 3 ++ (r0 :: rs))⟩ := by
        cases L <;> cases k <;> rfl
      have hRec := hydra_right_3s k (3 :: L) r0 rs
      have hMul : 3 * (k + 1) = 3 + 3 * k := by omega
      rw [hMul]
      have hJoin := tmRunFrom_trans h3 hRec
      rw [replicate_append_cons 3 k L] at hJoin
      exact hJoin

private theorem hydra_left_A_3s :
    ∀ (k : Nat) (L R : List Nat),
      tmRunFrom hydraTM k ⟨List.replicate k 3 ++ L, 0, 3 :: R⟩ =
        some ⟨L, 0, List.replicate (k + 1) 3 ++ R⟩
  | 0, L, R => rfl
  | k + 1, L, R => by
      have h1 : tmRunFrom hydraTM 1 ⟨3 :: (List.replicate k 3 ++ L), 0, 3 :: R⟩ =
          some ⟨List.replicate k 3 ++ L, 0, 3 :: 3 :: R⟩ := rfl
      have hRec := hydra_left_A_3s k L (3 :: R)
      have hJoin := tmRunFrom_trans h1 hRec
      rw [replicate_append_cons 3 (k + 1) R] at hJoin
      have hStepEq : 1 + k = k + 1 := by omega
      rw [hStepEq] at hJoin
      exact hJoin

private theorem hydra_left_B_3s :
    ∀ (k : Nat) (L : List Nat) (r0 : Nat) (rs : List Nat),
      tmRunFrom hydraTM k ⟨List.replicate k 3 ++ L, 1, 3 :: r0 :: rs⟩ =
        some ⟨L, 1, 3 :: (List.replicate k 0 ++ (r0 :: rs))⟩
  | 0, L, r0, rs => rfl
  | k + 1, L, r0, rs => by
      have h1 : tmRunFrom hydraTM 1 ⟨3 :: (List.replicate k 3 ++ L), 1, 3 :: r0 :: rs⟩ =
          some ⟨List.replicate k 3 ++ L, 1, 3 :: 0 :: r0 :: rs⟩ := rfl
      have hRec := hydra_left_B_3s k L 0 (r0 :: rs)
      have hJoin := tmRunFrom_trans h1 hRec
      rw [replicate_append_cons 0 k (r0 :: rs)] at hJoin
      have hStepEq : 1 + k = k + 1 := by omega
      rw [hStepEq] at hJoin
      exact hJoin

private theorem hydra_sweep_00_step (k : Nat) (R : List Nat) :
    ∃ dt : Nat, 0 < dt ∧
      tmRunFrom hydraTM dt ⟨[], 0, 0 :: (List.replicate k 3 ++ 2 :: 0 :: 0 :: R)⟩ =
        some ⟨[], 0, 0 :: (List.replicate (k + 3) 3 ++ 2 :: R)⟩ := by
  have h1 := hydra_right_3s k [] 2 (0 :: 0 :: R)
  simp only [List.append_nil] at h1
  have hMid : tmRunFrom hydraTM 14 ⟨List.replicate k 3, 0, 0 :: 2 :: 0 :: 0 :: R⟩ =
      some ⟨List.replicate (k + 2) 3, 0, 3 :: 2 :: R⟩ := by
    have hRep2 : 3 :: 3 :: List.replicate k 3 = List.replicate (k + 2) 3 := rfl
    rw [← hRep2]
    cases R <;> rfl
  have hBack := hydra_left_A_3s (k + 2) [] (2 :: R)
  simp only [List.append_nil] at hBack
  have hFin : tmRunFrom hydraTM 1 ⟨[], 0, List.replicate (k + 3) 3 ++ 2 :: R⟩ =
      some ⟨[], 0, 0 :: (List.replicate (k + 3) 3 ++ 2 :: R)⟩ := by
    simp [List.replicate_succ, tmRunFrom, tmStep, hydraTM, consTape]
  refine ⟨3 * k + 14 + (k + 2) + 1, by omega, ?_⟩
  exact tmRunFrom_trans (tmRunFrom_trans (tmRunFrom_trans h1 hMid) hBack) hFin

private theorem hydra_sweep_00_iter :
    ∀ (q k : Nat) (R : List Nat),
      ∃ dt : Nat,
        tmRunFrom hydraTM dt ⟨[], 0, 0 :: (List.replicate k 3 ++ 2 :: (List.replicate (2 * q) 0 ++ R))⟩ =
          some ⟨[], 0, 0 :: (List.replicate (k + 3 * q) 3 ++ 2 :: R)⟩
  | 0, k, R => ⟨0, rfl⟩
  | q + 1, k, R => by
      have h2 : List.replicate (2 * (q + 1)) 0 ++ R = 0 :: 0 :: (List.replicate (2 * q) 0 ++ R) := by
        have hEq : 2 * (q + 1) = (2 * q) + 2 := by omega
        rw [hEq, List.replicate_succ, List.replicate_succ]
        rfl
      rw [h2]
      rcases hydra_sweep_00_step k (List.replicate (2 * q) 0 ++ R) with ⟨d1, _, h1⟩
      rcases hydra_sweep_00_iter q (k + 3) R with ⟨d2, h2'⟩
      refine ⟨d1 + d2, ?_⟩
      have hK : k + 3 + 3 * q = k + 3 * (q + 1) := by omega
      rw [hK] at h2'
      exact tmRunFrom_trans h1 h2'

theorem hydra_macro_step_odd (q b : Nat) :
    ∃ dt : Nat, 0 < dt ∧
      tmRunFrom hydraTM dt (hydraCfg (2 * q + 1) b) = some (hydraCfg (3 * q + 3) (b + 2)) := by
  unfold hydraCfg
  have hSplit : List.replicate (2 * q + 1) 0 ++ List.replicate b 3 ++ [2] =
      List.replicate (2 * q) 0 ++ (0 :: (List.replicate b 3 ++ [2])) := by
    rw [replicate_add_one 0 (2 * q)]
    simp [List.append_assoc]
  rw [hSplit]
  rcases hydra_sweep_00_iter q 0 (0 :: (List.replicate b 3 ++ [2])) with ⟨d1, h1⟩
  simp only [List.replicate_zero, List.nil_append, Nat.zero_add] at h1
  have h2 := hydra_right_3s (3 * q) [] 2 (0 :: (List.replicate b 3 ++ [2]))
  simp only [List.append_nil] at h2
  have h3 : tmRunFrom hydraTM 4 ⟨List.replicate (3 * q) 3, 0, 0 :: 2 :: 0 :: (List.replicate b 3 ++ [2])⟩ =
      some ⟨1 :: List.replicate (3 * q + 1) 3, 0, 0 :: (List.replicate b 3 ++ [2])⟩ := by
    rfl
  have h4 := hydra_right_3s b (1 :: List.replicate (3 * q + 1) 3) 2 []
  have h5 : tmRunFrom hydraTM 14 ⟨List.replicate b 3 ++ (1 :: List.replicate (3 * q + 1) 3), 0, [0, 2]⟩ =
      some ⟨List.replicate (b + 2) 3 ++ (1 :: List.replicate (3 * q + 1) 3), 0, [3, 2]⟩ := by
    rfl
  have h6 := hydra_left_A_3s (b + 2) (1 :: List.replicate (3 * q + 1) 3) [2]
  have h7 : tmRunFrom hydraTM 2 ⟨1 :: List.replicate (3 * q + 1) 3, 0, List.replicate (b + 3) 3 ++ [2]⟩ =
      some ⟨List.replicate (3 * q + 2) 3, 1, 3 :: 3 :: (List.replicate (b + 1) 3 ++ [2])⟩ := by
    simp [List.replicate_succ, tmRunFrom, tmStep, hydraTM, consTape]
  have h8 := hydra_left_B_3s (3 * q + 2) [] 3 (List.replicate (b + 1) 3 ++ [2])
  simp only [List.append_nil] at h8
  have h9 : tmRunFrom hydraTM 2 ⟨[], 1, 3 :: (List.replicate (3 * q + 2) 0 ++ (3 :: (List.replicate (b + 1) 3 ++ [2])))⟩ =
      some ⟨[], 0, 0 :: 2 :: (List.replicate (3 * q + 3) 0 ++ List.replicate (b + 2) 3 ++ [2])⟩ := by
    simp [List.replicate_succ, List.append_assoc, tmRunFrom, tmStep, hydraTM, consTape]
  refine ⟨d1 + 3 * (3 * q) + 4 + 3 * b + 14 + (b + 2) + 2 + (3 * q + 2) + 2, by omega, ?_⟩
  exact tmRunFrom_trans (tmRunFrom_trans (tmRunFrom_trans (tmRunFrom_trans
    (tmRunFrom_trans (tmRunFrom_trans (tmRunFrom_trans (tmRunFrom_trans h1 h2) h3) h4) h5) h6) h7) h8) h9

theorem hydra_macro_step_even_succ (q b : Nat) :
    ∃ dt : Nat, 0 < dt ∧
      tmRunFrom hydraTM dt (hydraCfg (2 * q) (b + 1)) = some (hydraCfg (3 * q + 3) b) := by
  unfold hydraCfg
  rw [List.append_assoc]
  rcases hydra_sweep_00_iter q 0 (List.replicate (b + 1) 3 ++ [2]) with ⟨d1, h1⟩
  simp only [List.replicate_zero, List.nil_append, Nat.zero_add] at h1
  have h2 := hydra_right_3s (3 * q) [] 2 (List.replicate (b + 1) 3 ++ [2])
  simp only [List.append_nil] at h2
  cases b with
  | zero =>
      have h3 : tmRunFrom hydraTM 6 ⟨List.replicate (3 * q) 3, 0, 0 :: 2 :: [3, 2]⟩ =
          some ⟨List.replicate (3 * q + 2) 3, 1, [3, 2]⟩ := by
        simp [List.replicate_succ, tmRunFrom, tmStep, hydraTM, consTape]
      have h4 := hydra_left_B_3s (3 * q + 2) [] 2 []
      simp only [List.append_nil] at h4
      have h5 : tmRunFrom hydraTM 2 ⟨[], 1, 3 :: (List.replicate (3 * q + 2) 0 ++ [2])⟩ =
          some ⟨[], 0, 0 :: 2 :: (List.replicate (3 * q + 3) 0 ++ List.replicate 0 3 ++ [2])⟩ := by
        simp [List.replicate_succ, tmRunFrom, tmStep, hydraTM, consTape]
      refine ⟨d1 + 3 * (3 * q) + 6 + (3 * q + 2) + 2, by omega, ?_⟩
      exact tmRunFrom_trans (tmRunFrom_trans (tmRunFrom_trans (tmRunFrom_trans h1 h2) h3) h4) h5
  | succ b' =>
      have h3 : tmRunFrom hydraTM 6 ⟨List.replicate (3 * q) 3, 0, 0 :: 2 :: (List.replicate (b' + 2) 3 ++ [2])⟩ =
          some ⟨List.replicate (3 * q + 2) 3, 1, 3 :: 3 :: (List.replicate b' 3 ++ [2])⟩ := by
        simp [List.replicate_succ, tmRunFrom, tmStep, hydraTM, consTape]
      have h4 := hydra_left_B_3s (3 * q + 2) [] 3 (List.replicate b' 3 ++ [2])
      simp only [List.append_nil] at h4
      have h5 : tmRunFrom hydraTM 2 ⟨[], 1, 3 :: (List.replicate (3 * q + 2) 0 ++ (3 :: (List.replicate b' 3 ++ [2])))⟩ =
          some ⟨[], 0, 0 :: 2 :: (List.replicate (3 * q + 3) 0 ++ List.replicate (b' + 1) 3 ++ [2])⟩ := by
        simp [List.replicate_succ, List.append_assoc, tmRunFrom, tmStep, hydraTM, consTape]
      refine ⟨d1 + 3 * (3 * q) + 6 + (3 * q + 2) + 2, by omega, ?_⟩
      exact tmRunFrom_trans (tmRunFrom_trans (tmRunFrom_trans (tmRunFrom_trans h1 h2) h3) h4) h5

theorem hydra_macro_step_even_zero_halts (q : Nat) :
    ∃ dt : Nat, 0 < dt ∧
      tmRunFrom hydraTM dt (hydraCfg (2 * q) 0) = none := by
  unfold hydraCfg
  simp only [List.replicate_zero, List.append_nil]
  rcases hydra_sweep_00_iter q 0 [2] with ⟨d1, h1⟩
  simp only [List.replicate_zero, List.nil_append, Nat.zero_add] at h1
  have h2 := hydra_right_3s (3 * q) [] 2 [2]
  simp only [List.append_nil] at h2
  have h3 : tmRunFrom hydraTM 5 ⟨List.replicate (3 * q) 3, 0, [0, 2, 2]⟩ = none := by
    rfl
  refine ⟨d1 + 3 * (3 * q) + 5, by omega, ?_⟩
  exact tmRunFrom_trans_none (tmRunFrom_trans h1 h2) h3

/-! ### 3b. `Antihydra` (`BB(6)`) Exact Formal Macro-Step Reduction -/

theorem antihydra_init_reaches_canonical :
    tmRun antihydraTM 11 = some (antihydraCfg 4 0) := rfl

private theorem ah_A_right :
    ∀ (k : Nat) (L R : List Nat),
      tmRunFrom antihydraTM k ⟨L, 0, List.replicate k 1 ++ R⟩ =
        some ⟨List.replicate k 1 ++ L, 0, R⟩
  | 0, L, R => rfl
  | k + 1, L, R => by
      have h1 : tmRunFrom antihydraTM 1 ⟨L, 0, 1 :: (List.replicate k 1 ++ R)⟩ =
          some ⟨1 :: L, 0, List.replicate k 1 ++ R⟩ := rfl
      have hRec := ah_A_right k (1 :: L) R
      have hJoin := tmRunFrom_trans h1 hRec
      rw [replicate_append_cons 1 k L] at hJoin
      have hStepEq : 1 + k = k + 1 := by omega
      rw [hStepEq] at hJoin
      exact hJoin

private theorem ah_C_left :
    ∀ (k : Nat) (L R : List Nat),
      tmRunFrom antihydraTM k ⟨List.replicate k 1 ++ L, 2, 1 :: R⟩ =
        some ⟨L, 2, List.replicate (k + 1) 1 ++ R⟩
  | 0, L, R => rfl
  | k + 1, L, R => by
      have h1 : tmRunFrom antihydraTM 1 ⟨1 :: (List.replicate k 1 ++ L), 2, 1 :: R⟩ =
          some ⟨List.replicate k 1 ++ L, 2, 1 :: 1 :: R⟩ := rfl
      have hRec := ah_C_left k L (1 :: R)
      have hJoin := tmRunFrom_trans h1 hRec
      rw [replicate_append_cons 1 (k + 1) R] at hJoin
      have hStepEq : 1 + k = k + 1 := by omega
      rw [hStepEq] at hJoin
      exact hJoin

private theorem ah_E_right :
    ∀ (k : Nat) (L R : List Nat),
      tmRunFrom antihydraTM k ⟨L, 4, List.replicate k 1 ++ R⟩ =
        some ⟨List.replicate k 1 ++ L, 4, R⟩
  | 0, L, R => rfl
  | k + 1, L, R => by
      have h1 : tmRunFrom antihydraTM 1 ⟨L, 4, 1 :: (List.replicate k 1 ++ R)⟩ =
          some ⟨1 :: L, 4, List.replicate k 1 ++ R⟩ := rfl
      have hRec := ah_E_right k (1 :: L) R
      have hJoin := tmRunFrom_trans h1 hRec
      rw [replicate_append_cons 1 k L] at hJoin
      have hStepEq : 1 + k = k + 1 := by omega
      rw [hStepEq] at hJoin
      exact hJoin

private theorem ah_F_sweep_step (k : Nat) (L : List Nat) :
    ∃ dt : Nat, 0 < dt ∧
      tmRunFrom antihydraTM dt ⟨1 :: 1 :: 1 :: L, 5, List.replicate (k + 2) 1⟩ =
        some ⟨1 :: L, 5, List.replicate (k + 5) 1⟩ := by
  have h1 : tmRunFrom antihydraTM 1 ⟨1 :: 1 :: 1 :: L, 5, 1 :: List.replicate (k + 1) 1⟩ =
      some ⟨0 :: 1 :: 1 :: 1 :: L, 0, List.replicate (k + 1) 1⟩ := rfl
  have h2 := ah_A_right (k + 1) (0 :: 1 :: 1 :: 1 :: L) []
  simp only [List.append_nil] at h2
  have h3 : tmRunFrom antihydraTM 2 ⟨List.replicate (k + 1) 1 ++ (0 :: 1 :: 1 :: 1 :: L), 0, []⟩ =
      some ⟨List.replicate (k + 1) 1 ++ (0 :: 1 :: 1 :: 1 :: L), 2, [1]⟩ := rfl
  have h4 := ah_C_left (k + 1) (0 :: 1 :: 1 :: 1 :: L) []
  simp only [List.append_nil] at h4
  have h5 : tmRunFrom antihydraTM 7 ⟨0 :: 1 :: 1 :: 1 :: L, 2, List.replicate (k + 2) 1⟩ =
      some ⟨1 :: L, 5, List.replicate (k + 5) 1⟩ := by
    simp [List.replicate_succ, tmRunFrom, tmStep, antihydraTM, consTape]
  refine ⟨1 + (k + 1) + 2 + (k + 1) + 7, by omega, ?_⟩
  exact tmRunFrom_trans (tmRunFrom_trans (tmRunFrom_trans (tmRunFrom_trans h1 h2) h3) h4) h5

private theorem ah_F_sweep_iter :
    ∀ (q k : Nat) (L : List Nat),
      ∃ dt : Nat,
        tmRunFrom antihydraTM dt ⟨List.replicate (2 * q) 1 ++ (1 :: L), 5, List.replicate (k + 2) 1⟩ =
          some ⟨1 :: L, 5, List.replicate (k + 3 * q + 2) 1⟩
  | 0, k, L => ⟨0, rfl⟩
  | q + 1, k, L => by
      have h2 : List.replicate (2 * (q + 1)) 1 ++ (1 :: L) =
          1 :: 1 :: (List.replicate (2 * q) 1 ++ (1 :: L)) := by
        have hEq : 2 * (q + 1) = (2 * q) + 2 := by omega
        rw [hEq, List.replicate_succ, List.replicate_succ]
        rfl
      have hSwap : 1 :: (List.replicate (2 * q) 1 ++ L) = List.replicate (2 * q) 1 ++ (1 :: L) := by
        rw [replicate_append_cons 1 (2 * q) L]
        rfl
      rw [h2]
      rcases ah_F_sweep_step k (List.replicate (2 * q) 1 ++ L) with ⟨d1, _, h1⟩
      rw [hSwap] at h1
      rcases ah_F_sweep_iter q (k + 3) L with ⟨d2, h2'⟩
      refine ⟨d1 + d2, ?_⟩
      have hK : k + 3 + 3 * q + 2 = k + 3 * (q + 1) + 2 := by omega
      rw [hK] at h2'
      exact tmRunFrom_trans h1 h2'

theorem antihydra_macro_step_even (q b : Nat) :
    ∃ dt : Nat, 0 < dt ∧
      tmRunFrom antihydraTM dt (antihydraCfg (2 * q + 2) b) =
        some (antihydraCfg (3 * q + 5) (b + 2)) := by
  unfold antihydraCfg
  have hSplit : List.replicate (2 * q + 2) 1 ++ ahTail b =
      1 :: (List.replicate (2 * q) 1 ++ (1 :: ahTail b)) := by
    rw [List.replicate_succ, replicate_add_one 1 (2 * q)]
    simp [List.append_assoc]
  rw [hSplit]
  have h1 : tmRunFrom antihydraTM 1 ⟨1 :: (List.replicate (2 * q) 1 ++ (1 :: ahTail b)), 4, []⟩ =
      some ⟨List.replicate (2 * q) 1 ++ (1 :: ahTail b), 5, List.replicate 2 1⟩ := rfl
  rcases ah_F_sweep_iter q 0 (ahTail b) with ⟨d2, h2⟩
  simp only [Nat.zero_add] at h2
  have h3a : tmRunFrom antihydraTM 1 ⟨1 :: ahTail b, 5, 1 :: List.replicate (3 * q + 1) 1⟩ =
      some ⟨0 :: 1 :: ahTail b, 0, List.replicate (3 * q + 1) 1⟩ := rfl
  have h3b := ah_A_right (3 * q + 1) (0 :: 1 :: ahTail b) []
  simp only [List.append_nil] at h3b
  have h3c : tmRunFrom antihydraTM 2 ⟨List.replicate (3 * q + 1) 1 ++ (0 :: 1 :: ahTail b), 0, []⟩ =
      some ⟨List.replicate (3 * q + 1) 1 ++ (0 :: 1 :: ahTail b), 2, [1]⟩ := rfl
  have h3d := ah_C_left (3 * q + 1) (0 :: 1 :: ahTail b) []
  simp only [List.append_nil] at h3d
  cases b with
  | zero =>
      have hB0 : tmRunFrom antihydraTM 16 ⟨[0, 1], 2, List.replicate (3 * q + 2) 1⟩ =
          some ⟨[1, 0, 1, 1], 4, List.replicate (3 * q + 4) 1⟩ := by
        simp [List.replicate_succ, tmRunFrom, tmStep, antihydraTM, consTape]
      have hE0 := ah_E_right (3 * q + 4) [1, 0, 1, 1] []
      simp only [List.append_nil] at hE0
      have hEq : List.replicate (3 * q + 4) 1 ++ [1, 0, 1, 1] =
          List.replicate (3 * q + 5) 1 ++ ahTail 2 := by
        rw [replicate_add_one 1 (3 * q + 4)]
        simp [ahTail, List.append_assoc]
      rw [hEq] at hE0
      refine ⟨1 + d2 + 1 + (3 * q + 1) + 2 + (3 * q + 1) + 16 + (3 * q + 4), by omega, ?_⟩
      exact tmRunFrom_trans (tmRunFrom_trans (tmRunFrom_trans (tmRunFrom_trans
        (tmRunFrom_trans (tmRunFrom_trans (tmRunFrom_trans h1 h2) h3a) h3b) h3c) h3d) hB0) hE0
  | succ b' =>
      have hB1a : tmRunFrom antihydraTM 4 ⟨0 :: 1 :: ahTail (b' + 1), 2, List.replicate (3 * q + 2) 1⟩ =
          some ⟨List.replicate b' 1, 2, 1 :: 0 :: 0 :: List.replicate (3 * q + 3) 1⟩ := by
        simp [ahTail, List.replicate_succ, tmRunFrom, tmStep, antihydraTM, consTape]
      have hB1b := ah_C_left b' [] (0 :: 0 :: List.replicate (3 * q + 3) 1)
      simp only [List.append_nil] at hB1b
      have hB1c : tmRunFrom antihydraTM 5 ⟨[], 2, List.replicate (b' + 1) 1 ++ (0 :: 0 :: List.replicate (3 * q + 3) 1)⟩ =
          some ⟨[], 4, List.replicate (b' + 4) 1 ++ (0 :: 0 :: List.replicate (3 * q + 3) 1)⟩ := by
        simp [List.replicate_succ, tmRunFrom, tmStep, antihydraTM, consTape]
      have hB1d := ah_E_right (b' + 4) [] (0 :: 0 :: List.replicate (3 * q + 3) 1)
      simp only [List.append_nil] at hB1d
      have hB1e : tmRunFrom antihydraTM 5 ⟨List.replicate (b' + 4) 1, 4, 0 :: 0 :: List.replicate (3 * q + 3) 1⟩ =
          some ⟨1 :: 0 :: List.replicate (b' + 3) 1, 4, List.replicate (3 * q + 4) 1⟩ := by
        simp [List.replicate_succ, tmRunFrom, tmStep, antihydraTM, consTape]
      have hB1f := ah_E_right (3 * q + 4) (1 :: 0 :: List.replicate (b' + 3) 1) []
      simp only [List.append_nil] at hB1f
      have hEq1 : List.replicate (3 * q + 4) 1 ++ (1 :: 0 :: List.replicate (b' + 3) 1) =
          List.replicate (3 * q + 5) 1 ++ ahTail (b' + 3) := by
        rw [replicate_add_one 1 (3 * q + 4)]
        simp [ahTail, List.append_assoc]
      rw [hEq1] at hB1f
      refine ⟨1 + d2 + 1 + (3 * q + 1) + 2 + (3 * q + 1) + 4 + b' + 5 + (b' + 4) + 5 + (3 * q + 4), by omega, ?_⟩
      exact tmRunFrom_trans (tmRunFrom_trans (tmRunFrom_trans (tmRunFrom_trans (tmRunFrom_trans
        (tmRunFrom_trans (tmRunFrom_trans (tmRunFrom_trans (tmRunFrom_trans (tmRunFrom_trans
        (tmRunFrom_trans h1 h2) h3a) h3b) h3c) h3d) hB1a) hB1b) hB1c) hB1d) hB1e) hB1f

theorem antihydra_macro_step_odd_succ (q b : Nat) :
    ∃ dt : Nat, 0 < dt ∧
      tmRunFrom antihydraTM dt (antihydraCfg (2 * q + 3) (b + 1)) =
        some (antihydraCfg (3 * q + 6) b) := by
  unfold antihydraCfg
  have hSplit : List.replicate (2 * q + 3) 1 ++ ahTail (b + 1) =
      1 :: (List.replicate (2 * q) 1 ++ (1 :: 1 :: ahTail (b + 1))) := by
    rw [List.replicate_succ, replicate_add_two 1 (2 * q)]
    simp [List.append_assoc]
  rw [hSplit]
  have h1 : tmRunFrom antihydraTM 1 ⟨1 :: (List.replicate (2 * q) 1 ++ (1 :: 1 :: ahTail (b + 1))), 4, []⟩ =
      some ⟨List.replicate (2 * q) 1 ++ (1 :: 1 :: ahTail (b + 1)), 5, List.replicate 2 1⟩ := rfl
  rcases ah_F_sweep_iter q 0 (1 :: ahTail (b + 1)) with ⟨d2, h2⟩
  simp only [Nat.zero_add] at h2
  have h3a : tmRunFrom antihydraTM 1 ⟨1 :: 1 :: ahTail (b + 1), 5, 1 :: List.replicate (3 * q + 1) 1⟩ =
      some ⟨0 :: 1 :: 1 :: ahTail (b + 1), 0, List.replicate (3 * q + 1) 1⟩ := rfl
  have h3b := ah_A_right (3 * q + 1) (0 :: 1 :: 1 :: ahTail (b + 1)) []
  simp only [List.append_nil] at h3b
  have h3c : tmRunFrom antihydraTM 2 ⟨List.replicate (3 * q + 1) 1 ++ (0 :: 1 :: 1 :: ahTail (b + 1)), 0, []⟩ =
      some ⟨List.replicate (3 * q + 1) 1 ++ (0 :: 1 :: 1 :: ahTail (b + 1)), 2, [1]⟩ := rfl
  have h3d := ah_C_left (3 * q + 1) (0 :: 1 :: 1 :: ahTail (b + 1)) []
  simp only [List.append_nil] at h3d
  cases b with
  | zero =>
      have hB0 : tmRunFrom antihydraTM 10 ⟨0 :: 1 :: 1 :: [0, 1], 2, List.replicate (3 * q + 2) 1⟩ =
          some ⟨[1, 1], 4, List.replicate (3 * q + 4) 1⟩ := by
        simp [List.replicate_succ, tmRunFrom, tmStep, antihydraTM, consTape]
      have hE0 := ah_E_right (3 * q + 4) [1, 1] []
      simp only [List.append_nil] at hE0
      have hEq : List.replicate (3 * q + 4) 1 ++ [1, 1] = List.replicate (3 * q + 6) 1 ++ ahTail 0 := by
        rw [replicate_add_two 1 (3 * q + 4)]
        simp [ahTail]
      rw [hEq] at hE0
      refine ⟨1 + d2 + 1 + (3 * q + 1) + 2 + (3 * q + 1) + 10 + (3 * q + 4), by omega, ?_⟩
      exact tmRunFrom_trans (tmRunFrom_trans (tmRunFrom_trans (tmRunFrom_trans
        (tmRunFrom_trans (tmRunFrom_trans (tmRunFrom_trans h1 h2) h3a) h3b) h3c) h3d) hB0) hE0
  | succ b' =>
      have hB1 : tmRunFrom antihydraTM 10 ⟨0 :: 1 :: 1 :: (0 :: 1 :: List.replicate (b' + 1) 1), 2, List.replicate (3 * q + 2) 1⟩ =
          some ⟨1 :: 1 :: (0 :: List.replicate (b' + 1) 1), 4, List.replicate (3 * q + 4) 1⟩ := by
        simp [List.replicate_succ, tmRunFrom, tmStep, antihydraTM, consTape]
      have hE1 := ah_E_right (3 * q + 4) (1 :: 1 :: (0 :: List.replicate (b' + 1) 1)) []
      simp only [List.append_nil] at hE1
      have hEq1 : List.replicate (3 * q + 4) 1 ++ (1 :: 1 :: (0 :: List.replicate (b' + 1) 1)) =
          List.replicate (3 * q + 6) 1 ++ ahTail (b' + 1) := by
        rw [replicate_add_two 1 (3 * q + 4)]
        simp [ahTail, List.append_assoc]
      rw [hEq1] at hE1
      refine ⟨1 + d2 + 1 + (3 * q + 1) + 2 + (3 * q + 1) + 10 + (3 * q + 4), by omega, ?_⟩
      exact tmRunFrom_trans (tmRunFrom_trans (tmRunFrom_trans (tmRunFrom_trans
        (tmRunFrom_trans (tmRunFrom_trans (tmRunFrom_trans h1 h2) h3a) h3b) h3c) h3d) hB1) hE1

theorem antihydra_macro_step_odd_zero_halts (q : Nat) :
    ∃ dt : Nat, 0 < dt ∧
      tmRunFrom antihydraTM dt (antihydraCfg (2 * q + 3) 0) = none := by
  unfold antihydraCfg
  simp only [ahTail, List.append_nil]
  have hSplit : List.replicate (2 * q + 3) 1 = 1 :: (List.replicate (2 * q) 1 ++ [1, 1]) := by
    rw [List.replicate_succ, replicate_add_two 1 (2 * q)]
  rw [hSplit]
  have h1 : tmRunFrom antihydraTM 1 ⟨1 :: (List.replicate (2 * q) 1 ++ [1, 1]), 4, []⟩ =
      some ⟨List.replicate (2 * q) 1 ++ [1, 1], 5, List.replicate 2 1⟩ := rfl
  rcases ah_F_sweep_iter q 0 [1] with ⟨d2, h2⟩
  simp only [Nat.zero_add] at h2
  have h3a : tmRunFrom antihydraTM 1 ⟨[1, 1], 5, 1 :: List.replicate (3 * q + 1) 1⟩ =
      some ⟨[0, 1, 1], 0, List.replicate (3 * q + 1) 1⟩ := rfl
  have h3b := ah_A_right (3 * q + 1) [0, 1, 1] []
  simp only [List.append_nil] at h3b
  have h3c : tmRunFrom antihydraTM 2 ⟨List.replicate (3 * q + 1) 1 ++ [0, 1, 1], 0, []⟩ =
      some ⟨List.replicate (3 * q + 1) 1 ++ [0, 1, 1], 2, [1]⟩ := rfl
  have h3d := ah_C_left (3 * q + 1) [0, 1, 1] []
  simp only [List.append_nil] at h3d
  have hHalt : tmRunFrom antihydraTM 6 ⟨[0, 1, 1], 2, List.replicate (3 * q + 2) 1⟩ = none := by
    simp [List.replicate_succ, tmRunFrom, tmStep, antihydraTM, consTape]
  refine ⟨1 + d2 + 1 + (3 * q + 1) + 2 + (3 * q + 1) + 6, by omega, ?_⟩
  exact tmRunFrom_trans_none (tmRunFrom_trans (tmRunFrom_trans (tmRunFrom_trans
    (tmRunFrom_trans (tmRunFrom_trans h1 h2) h3a) h3b) h3c) h3d) hHalt

/-! ## 4. Monochromatic Checkerboard No-Three-in-Line (`D_mono(n)`) Primal & Dual Soundness -/

private theorem ptNotIn_sound {p : GridPt} :
    ∀ {xs : List GridPt}, ptNotIn p xs = true → p ∉ xs
  | [], _ => by intro h; cases h
  | q :: qs, h => by
      unfold ptNotIn at h
      simp only [Bool.and_eq_true] at h
      rcases h with ⟨hNe, hRest⟩
      intro hMem
      rcases List.mem_cons.1 hMem with rfl | hIn
      · simp at hNe
      · exact ptNotIn_sound hRest hIn

private theorem checkNodupPts_sound :
    ∀ {pts : List GridPt}, checkNodupPts pts = true → pts.Nodup
  | [], _ => List.nodup_nil
  | p :: ps, h => by
      unfold checkNodupPts at h
      simp only [Bool.and_eq_true] at h
      exact List.nodup_cons.2 ⟨ptNotIn_sound h.1, checkNodupPts_sound h.2⟩

private theorem collinear_symm_12 {p q r : GridPt} (h : Collinear p q r) : Collinear q p r := by
  unfold Collinear at h ⊢
  let a : Int := p.1
  let b : Int := p.2
  let c : Int := q.1
  let d : Int := q.2
  let e : Int := r.1
  let f : Int := r.2
  change (c - a) * (f - b) = (d - b) * (e - a) at h
  change (a - c) * (f - d) = (b - d) * (e - c)
  have e1 : (a - c) * (f - d) = (a - c) * ((f - b) + (b - d)) := by congr 1; omega
  have e2 : (b - d) * (e - c) = (b - d) * ((e - a) + (a - c)) := by congr 1; omega
  have e3 : (a - c) * (b - d) = (b - d) * (a - c) := Int.mul_comm _ _
  have e4 : (a - c) * (f - b) = -((c - a) * (f - b)) := by
    have : a - c = -(c - a) := by omega
    rw [this, Int.neg_mul]
  have e5 : (b - d) * (e - a) = -((d - b) * (e - a)) := by
    have : b - d = -(d - b) := by omega
    rw [this, Int.neg_mul]
  rw [e1, e2, Int.mul_add, Int.mul_add, e3, e4, e5, h]

private theorem collinear_symm_23 {p q r : GridPt} (h : Collinear p q r) : Collinear p r q := by
  unfold Collinear at h ⊢
  rw [Int.mul_comm ((r.1 : Int) - p.1), Int.mul_comm ((r.2 : Int) - p.2)]
  exact h.symm

private theorem not_collinear_of_bool {p q r : GridPt} (h : (!collinearBool p q r) = true) :
    ¬ Collinear p q r := by
  intro hCol
  unfold collinearBool at h
  unfold Collinear at hCol
  have hL : ((q.1 : Int) - (p.1 : Int)) * ((r.2 : Int) - (p.2 : Int)) =
      (q.1 : Int) * (r.2 : Int) - (q.1 : Int) * (p.2 : Int) -
      (p.1 : Int) * (r.2 : Int) + (p.1 : Int) * (p.2 : Int) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have hR : ((q.2 : Int) - (p.2 : Int)) * ((r.1 : Int) - (p.1 : Int)) =
      (r.1 : Int) * (q.2 : Int) - (p.1 : Int) * (q.2 : Int) -
      (r.1 : Int) * (p.2 : Int) + (p.1 : Int) * (p.2 : Int) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (q.2 : Int) (r.1 : Int),
        Int.mul_comm (q.2 : Int) (p.1 : Int), Int.mul_comm (p.2 : Int) (r.1 : Int),
        Int.mul_comm (p.2 : Int) (p.1 : Int)]
    omega
  rw [hL, hR] at hCol
  have hEqInt : ((q.1 * r.2 + r.1 * p.2 + p.1 * q.2 : Nat) : Int) =
      ((p.1 * r.2 + q.1 * p.2 + r.1 * q.2 : Nat) : Int) := by
    push_cast
    omega
  have hEqNat : q.1 * r.2 + r.1 * p.2 + p.1 * q.2 = p.1 * r.2 + q.1 * p.2 + r.1 * q.2 :=
    Int.ofNat.inj hEqInt
  have hT : Nat.beq (q.1 * r.2 + r.1 * p.2 + p.1 * q.2) (p.1 * r.2 + q.1 * p.2 + r.1 * q.2) = true := by
    rw [hEqNat]; exact Nat.beq_refl _
  rw [hT] at h
  cases h

private theorem checkNoThirdCollinear_sound {p q : GridPt} :
    ∀ {rs : List GridPt}, checkNoThirdCollinear p q rs = true →
      ∀ r ∈ rs, ¬ Collinear p q r
  | [], _, _, hr => by cases hr
  | r :: rs, h, x, hx => by
      unfold checkNoThirdCollinear at h
      simp only [Bool.and_eq_true] at h
      rcases List.mem_cons.1 hx with rfl | hMem
      · exact not_collinear_of_bool h.1
      · exact checkNoThirdCollinear_sound h.2 x hMem

private theorem checkNoPairCollinear_sound {p : GridPt} :
    ∀ {qs : List GridPt}, checkNoPairCollinear p qs = true →
      ∀ q ∈ qs, ∀ r ∈ qs, q ≠ r → ¬ Collinear p q r
  | [], _, _, hq, _, _, _ => by cases hq
  | q0 :: qs, h, q, hq, r, hr, hNe => by
      unfold checkNoPairCollinear at h
      simp only [Bool.and_eq_true] at h
      rcases List.mem_cons.1 hq with rfl | hqMem
      · rcases List.mem_cons.1 hr with rfl | hrMem
        · exact absurd rfl hNe
        · exact checkNoThirdCollinear_sound h.1 r hrMem
      · rcases List.mem_cons.1 hr with rfl | hrMem
        · intro hCol
          exact checkNoThirdCollinear_sound h.1 q hqMem (collinear_symm_23 hCol)
        · exact checkNoPairCollinear_sound h.2 q hqMem r hrMem hNe

private theorem checkAllTriplesNonCollinear_sound :
    ∀ {pts : List GridPt}, checkAllTriplesNonCollinear pts = true →
      ∀ p ∈ pts, ∀ q ∈ pts, ∀ r ∈ pts, p ≠ q → p ≠ r → q ≠ r → ¬ Collinear p q r
  | [], _, _, hp, _, _, _, _, _, _, _ => by cases hp
  | x :: xs, h, p, hp, q, hq, r, hr, hpq, hpr, hqr => by
      unfold checkAllTriplesNonCollinear at h
      simp only [Bool.and_eq_true] at h
      rcases List.mem_cons.1 hp with rfl | hpMem
      · rcases List.mem_cons.1 hq with rfl | hqMem
        · exact absurd rfl hpq
        · rcases List.mem_cons.1 hr with rfl | hrMem
          · exact absurd rfl hpr
          · exact checkNoPairCollinear_sound h.1 q hqMem r hrMem hqr
      · rcases List.mem_cons.1 hq with rfl | hqMem
        · rcases List.mem_cons.1 hr with rfl | hrMem
          · exact absurd rfl hqr
          · intro hCol
            exact checkNoPairCollinear_sound h.1 p hpMem r hrMem hpr (collinear_symm_12 hCol)
        · rcases List.mem_cons.1 hr with rfl | hrMem
          · intro hCol
            exact checkNoPairCollinear_sound h.1 p hpMem q hqMem hpq
              (collinear_symm_12 (collinear_symm_23 hCol))
          · exact checkAllTriplesNonCollinear_sound h.2 p hpMem q hqMem r hrMem hpq hpr hqr

theorem checkDMonoLowerCert_sound
    (n parity : Nat) (pts : List GridPt)
    (hCert : checkDMonoLowerCert n parity pts = true) :
    ValidDMonoSet n parity pts := by
  unfold checkDMonoLowerCert at hCert
  simp only [Bool.and_eq_true] at hCert
  rcases hCert with ⟨⟨hNodupB, hBoardB⟩, hTriB⟩
  refine ⟨checkNodupPts_sound hNodupB, ?_, checkAllTriplesNonCollinear_sound hTriB⟩
  intro p hp
  have hpB := (List.all_eq_true.1 hBoardB) p hp
  simp only [Bool.and_eq_true] at hpB
  exact ⟨of_decide_eq_true hpB.1.1, of_decide_eq_true hpB.1.2, eq_of_beq hpB.2⟩

private theorem onDualLine_collinear {L : DualLine} (hDir : L.dir < 4) {p q r : GridPt}
    (hp : onDualLine L p = true) (hq : onDualLine L q = true) (hr : onDualLine L r = true) :
    Collinear p q r := by
  unfold onDualLine at hp hq hr
  unfold Collinear
  rcases L with ⟨d, c, w⟩
  dsimp only at hDir hp hq hr
  match d, c with
  | 0, .ofNat k =>
      have ep : p.2 = k := Nat.eq_of_beq_eq_true hp
      have eq : q.2 = k := Nat.eq_of_beq_eq_true hq
      have er : r.2 = k := Nat.eq_of_beq_eq_true hr
      rw [ep, eq, er]; simp
  | 1, .ofNat k =>
      have ep : p.1 = k := Nat.eq_of_beq_eq_true hp
      have eq : q.1 = k := Nat.eq_of_beq_eq_true hq
      have er : r.1 = k := Nat.eq_of_beq_eq_true hr
      rw [ep, eq, er]; simp
  | 2, .ofNat k =>
      have ep : p.1 = p.2 + k := Nat.eq_of_beq_eq_true hp
      have eq : q.1 = q.2 + k := Nat.eq_of_beq_eq_true hq
      have er : r.1 = r.2 + k := Nat.eq_of_beq_eq_true hr
      have h1 : (q.1 : Int) - (p.1 : Int) = (q.2 : Int) - (p.2 : Int) := by omega
      have h2 : (r.2 : Int) - (p.2 : Int) = (r.1 : Int) - (p.1 : Int) := by omega
      rw [h1, h2]
  | 2, .negSucc k =>
      have ep : p.2 = p.1 + (k + 1) := Nat.eq_of_beq_eq_true hp
      have eq : q.2 = q.1 + (k + 1) := Nat.eq_of_beq_eq_true hq
      have er : r.2 = r.1 + (k + 1) := Nat.eq_of_beq_eq_true hr
      have h1 : (q.1 : Int) - (p.1 : Int) = (q.2 : Int) - (p.2 : Int) := by omega
      have h2 : (r.2 : Int) - (p.2 : Int) = (r.1 : Int) - (p.1 : Int) := by omega
      rw [h1, h2]
  | 3, .ofNat k =>
      have ep : p.1 + p.2 = k := Nat.eq_of_beq_eq_true hp
      have eq : q.1 + q.2 = k := Nat.eq_of_beq_eq_true hq
      have er : r.1 + r.2 = k := Nat.eq_of_beq_eq_true hr
      have h1 : (q.1 : Int) - (p.1 : Int) = -((q.2 : Int) - (p.2 : Int)) := by omega
      have h2 : (r.2 : Int) - (p.2 : Int) = -((r.1 : Int) - (p.1 : Int)) := by omega
      rw [h1, h2, Int.neg_mul_neg]
  | 0, .negSucc _ => cases hp
  | 1, .negSucc _ => cases hp
  | 3, .negSucc _ => cases hp
  | _ + 4, _ => omega

private theorem filter_onDualLine_length_le_two {n parity : Nat} {pts : List GridPt} {L : DualLine}
    (hValid : ValidDMonoSet n parity pts) (hDir : L.dir < 4) :
    (pts.filter (onDualLine L)).length ≤ 2 := by
  rcases hValid with ⟨hNodup, _, hNoCol⟩
  have hFiltNodup : (pts.filter (onDualLine L)).Nodup := hNodup.filter _
  cases hF : pts.filter (onDualLine L) with
  | nil => simp
  | cons p rest1 =>
      cases rest1 with
      | nil => simp
      | cons q rest2 =>
          cases rest2 with
          | nil => simp
          | cons r rest3 =>
              exfalso
              rw [hF] at hFiltNodup
              rcases List.nodup_cons.1 hFiltNodup with ⟨hpNot, hqNodup⟩
              rcases List.nodup_cons.1 hqNodup with ⟨hqNot, _⟩
              have hpq : p ≠ q := fun h => hpNot (by rw [h]; exact List.mem_cons_self ..)
              have hpr : p ≠ r := fun h => hpNot (by rw [h]; exact List.mem_cons_of_mem q (List.mem_cons_self ..))
              have hqr : q ≠ r := fun h => hqNot (by rw [h]; exact List.mem_cons_self ..)
              have hpIn : p ∈ pts ∧ onDualLine L p = true :=
                List.mem_filter.1 (by rw [hF]; exact List.mem_cons_self ..)
              have hqIn : q ∈ pts ∧ onDualLine L q = true :=
                List.mem_filter.1 (by rw [hF]; exact List.mem_cons_of_mem p (List.mem_cons_self ..))
              have hrIn : r ∈ pts ∧ onDualLine L r = true :=
                List.mem_filter.1 (by rw [hF]; exact List.mem_cons_of_mem p (List.mem_cons_of_mem q (List.mem_cons_self ..)))
              exact hNoCol p hpIn.1 q hqIn.1 r hrIn.1 hpq hpr hqr
                (onDualLine_collinear hDir hpIn.2 hqIn.2 hrIn.2)

private def sumPointCover (lines : List DualLine) : List GridPt → Nat
  | [] => 0
  | p :: ps => pointDualCover lines p + sumPointCover lines ps

private def sumLineHits (pts : List GridPt) : List DualLine → Nat
  | [] => 0
  | L :: rest => L.weight * (pts.filter (onDualLine L)).length + sumLineHits pts rest

private theorem sumPointCover_cons_line (L : DualLine) (rest : List DualLine) :
    ∀ pts : List GridPt,
      sumPointCover (L :: rest) pts =
        L.weight * (pts.filter (onDualLine L)).length + sumPointCover rest pts
  | [] => by simp [sumPointCover]
  | p :: ps => by
      unfold sumPointCover
      simp only [pointDualCover, List.filter_cons]
      rw [sumPointCover_cons_line L rest ps]
      cases onDualLine L p with
      | true =>
          simp only [ite_true, List.length_cons]
          have hMul : L.weight * ((ps.filter (onDualLine L)).length + 1) =
              L.weight + L.weight * (ps.filter (onDualLine L)).length := by
            rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
          rw [hMul]; omega
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega

private theorem sumPointCover_eq_sumLineHits :
    ∀ (lines : List DualLine) (pts : List GridPt),
      sumPointCover lines pts = sumLineHits pts lines
  | [], pts => by
      induction pts with
      | nil => rfl
      | cons p ps ih => simp [sumPointCover, pointDualCover, sumLineHits, ih]
  | L :: rest, pts => by
      rw [sumPointCover_cons_line L rest pts, sumPointCover_eq_sumLineHits rest pts]
      rfl

private theorem scale_mul_le_sumPointCover {scale : Nat} {lines : List DualLine} :
    ∀ {pts : List GridPt},
      (∀ p ∈ pts, scale ≤ pointDualCover lines p) →
      scale * pts.length ≤ sumPointCover lines pts
  | [], _ => by simp [sumPointCover]
  | p :: ps, hAll => by
      have hp := hAll p (List.mem_cons_self ..)
      have hps := scale_mul_le_sumPointCover (fun q hq => hAll q (List.mem_cons_of_mem p hq))
      unfold sumPointCover
      simp only [List.length_cons]
      have hMul : scale * (ps.length + 1) = scale + scale * ps.length := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      omega

private theorem sumLineHits_le_two_mul_total {n parity : Nat} {pts : List GridPt}
    (hValid : ValidDMonoSet n parity pts) :
    ∀ {lines : List DualLine},
      (∀ L ∈ lines, L.dir < 4) →
      sumLineHits pts lines ≤ 2 * totalDualWeight lines
  | [], _ => by simp [sumLineHits, totalDualWeight]
  | L :: rest, hDirs => by
      have hDirL := hDirs L (List.mem_cons_self ..)
      have hRest := sumLineHits_le_two_mul_total hValid (fun L' hL' => hDirs L' (List.mem_cons_of_mem L hL'))
      have hLe2 := filter_onDualLine_length_le_two hValid hDirL
      have hTerm : L.weight * (pts.filter (onDualLine L)).length ≤ 2 * L.weight := by
        have h1 : L.weight * (pts.filter (onDualLine L)).length ≤ L.weight * 2 :=
          Nat.mul_le_mul_left L.weight hLe2
        rw [Nat.mul_comm L.weight 2] at h1
        exact h1
      unfold sumLineHits totalDualWeight
      omega

theorem checkDMonoUpperCert_sound
    (n parity scale : Nat) (lines : List DualLine)
    (hCert : checkDMonoUpperCert n parity scale lines = true) :
    ∀ pts : List GridPt, ValidDMonoSet n parity pts →
      pts.length ≤ (2 * totalDualWeight lines) / scale := by
  unfold checkDMonoUpperCert at hCert
  simp only [Bool.and_eq_true] at hCert
  rcases hCert with ⟨⟨hScalePosB, hDirsB⟩, hGridB⟩
  have hScalePos : 0 < scale := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hScalePosB)
  have hDirs : ∀ L ∈ lines, L.dir < 4 := fun L hL =>
    Nat.lt_of_succ_le (Nat.le_of_ble_eq_true ((List.all_eq_true.1 hDirsB) L hL))
  intro pts hValid
  have hCov : ∀ p ∈ pts, scale ≤ pointDualCover lines p := by
    intro p hp
    rcases hValid.2.1 p hp with ⟨hx, hy, hPar⟩
    have hCell := allLt_sound (allLt_sound hGridB p.1 hx) p.2 hy
    have hEqP : Nat.beq ((p.1 + p.2) % 2) parity = true := by
      rw [hPar]; exact Nat.beq_refl _
    rw [hEqP] at hCell
    simp only [ite_true] at hCell
    exact Nat.le_of_ble_eq_true hCell
  have hLow : scale * pts.length ≤ sumPointCover lines pts :=
    scale_mul_le_sumPointCover hCov
  have hHigh : sumLineHits pts lines ≤ 2 * totalDualWeight lines :=
    sumLineHits_le_two_mul_total hValid hDirs
  rw [sumPointCover_eq_sumLineHits] at hLow
  have hBound : pts.length * scale ≤ 2 * totalDualWeight lines := by
    rw [Nat.mul_comm]
    exact Nat.le_trans hLow hHigh
  exact (Nat.le_div_iff_mul_le hScalePos).2 hBound

end Phase2Discovery

end VLMath
