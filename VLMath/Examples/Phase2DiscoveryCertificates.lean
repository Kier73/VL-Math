import VLMath.Core.Phase2DiscoverySoundness

/-!
# Phase 2 Autonomous Discovery Kernel-Checked Concrete Certificates (`Phase2DiscoveryCertificates`)

Pure-core Lean 4.36.0 concrete certificates (zero Mathlib, zero `sorry`, zero `native_decide`,
zero custom axioms) compiled by `vl.lean_witness_bridge` and verified by pure kernel `rfl`:
1. **Stage-0 Calibration LRAT**: `PHP(4,3)` and `W(2;3,4)=18` linear-time `LRATTree` UNSAT proofs
   (strictly tagged Stage-0 calibration / regression — NOT discovery; larger `W(2;3,7)=46` LRAT
   is 3-way verified in Rust / 0-import WASM / Python).
2. **Multi-Regime Busy Beaver Deciders (`BB(2,5)` & `BB(6)`)**: Regular RLE-Trie CTL,
   Weighted-FSA Modulo-2 Counting CTL, and Translated Cycler non-halting proofs (`∀ t, tmRun M t ≠ none`).
3. **Monochromatic Checkerboard No-Three-in-Line (`D_mono(n)`)**:
   - Stage-0 calibration exact dual upper bound `D_mono(26) ≤ 40`
   - Open frontier certified brackets for `n ∈ {32, 33, 34, 35, 36}` (explicitly certifying BOTH
     checkerboard parities for odd `n ∈ {33, 35}`).
-/

namespace VLMath

namespace Phase2DiscoveryCertificates

open Stage30ComputationSoundness
open Stage30WitnessBridge
open Phase2Discovery

set_option maxRecDepth 4096

/-- STAGE-0 CALIBRATION (not discovery): PHP(4,3) UNSAT via linear-time LRATTree. -/
def stage0Php43LratTree : ClauseTree :=
  (ClauseTree.node (some [⟨0, true⟩, ⟨1, true⟩, ⟨2, true⟩]) (ClauseTree.node (some [⟨3, true⟩, ⟨4, true⟩, ⟨5, true⟩]) (ClauseTree.node (some [⟨9, true⟩, ⟨10, true⟩, ⟨11, true⟩]) (ClauseTree.node (some [⟨3, false⟩, ⟨6, false⟩]) (ClauseTree.node (some [⟨7, false⟩, ⟨10, false⟩]) ClauseTree.empty ClauseTree.empty) ClauseTree.empty) (ClauseTree.node (some [⟨1, false⟩, ⟨7, false⟩]) (ClauseTree.node (some [⟨5, false⟩, ⟨8, false⟩]) ClauseTree.empty ClauseTree.empty) ClauseTree.empty)) (ClauseTree.node (some [⟨0, false⟩, ⟨6, false⟩]) (ClauseTree.node (some [⟨6, false⟩, ⟨9, false⟩]) (ClauseTree.node (some [⟨2, false⟩, ⟨8, false⟩]) ClauseTree.empty ClauseTree.empty) ClauseTree.empty) (ClauseTree.node (some [⟨4, false⟩, ⟨7, false⟩]) (ClauseTree.node (some [⟨8, false⟩, ⟨11, false⟩]) ClauseTree.empty ClauseTree.empty) ClauseTree.empty))) (ClauseTree.node (some [⟨6, true⟩, ⟨7, true⟩, ⟨8, true⟩]) (ClauseTree.node (some [⟨0, false⟩, ⟨3, false⟩]) (ClauseTree.node (some [⟨3, false⟩, ⟨9, false⟩]) (ClauseTree.node (some [⟨2, false⟩, ⟨5, false⟩]) ClauseTree.empty ClauseTree.empty) ClauseTree.empty) (ClauseTree.node (some [⟨1, false⟩, ⟨10, false⟩]) (ClauseTree.node (some [⟨5, false⟩, ⟨11, false⟩]) ClauseTree.empty ClauseTree.empty) ClauseTree.empty)) (ClauseTree.node (some [⟨0, false⟩, ⟨9, false⟩]) (ClauseTree.node (some [⟨1, false⟩, ⟨4, false⟩]) (ClauseTree.node (some [⟨2, false⟩, ⟨11, false⟩]) ClauseTree.empty ClauseTree.empty) ClauseTree.empty) (ClauseTree.node (some [⟨4, false⟩, ⟨10, false⟩]) ClauseTree.empty ClauseTree.empty))))

def stage0Php43LratSteps : LRATTree :=
  (LRATTree.seq (LRATTree.seq (LRATTree.one ⟨(BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))), [⟨4, false⟩, ⟨8, true⟩, ⟨11, true⟩], [(BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root))), (BinIdx.bit1 BinIdx.root), (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))]⟩) (LRATTree.seq (LRATTree.one ⟨(BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))), [⟨2, false⟩], [(BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))), (BinIdx.bit0 BinIdx.root), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))), (BinIdx.bit1 BinIdx.root), (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))]⟩) (LRATTree.one ⟨(BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))), [⟨4, true⟩, ⟨7, false⟩], [(BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))), BinIdx.root, (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)), (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)), (BinIdx.bit0 BinIdx.root), (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))))]⟩))) (LRATTree.seq (LRATTree.seq (LRATTree.one ⟨(BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))), [⟨4, true⟩, ⟨11, false⟩], [(BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))), (BinIdx.bit1 BinIdx.root), (BinIdx.bit0 BinIdx.root), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))]⟩) (LRATTree.one ⟨(BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))), [⟨3, false⟩, ⟨11, true⟩], [(BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))), (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))), BinIdx.root, (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))]⟩)) (LRATTree.seq (LRATTree.one ⟨(BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))), [⟨4, true⟩], [(BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))), (BinIdx.bit0 BinIdx.root), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))), (BinIdx.bit1 BinIdx.root), (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))), BinIdx.root, (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))]⟩) (LRATTree.one ⟨(BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))), [], [(BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root))), BinIdx.root, (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)), (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)), (BinIdx.bit1 BinIdx.root), (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))))]⟩))))

theorem stage0_php43_unsat_lrat : ¬ Satisfiable stage0Php43LratTree.toCNF :=
  checkLRATTree_unsat_sound (fuel := 4) (T := stage0Php43LratTree) (steps := stage0Php43LratSteps) rfl

/-- STAGE-0 CALIBRATION (not discovery): W(2;3,4)=18 UNSAT via linear-time LRATTree. -/
def stage0W234N18LratTree : ClauseTree :=
  (ClauseTree.node (some [⟨0, false⟩, ⟨1, false⟩, ⟨2, false⟩]) (ClauseTree.node (some [⟨0, true⟩, ⟨1, true⟩, ⟨2, true⟩, ⟨3, true⟩]) (ClauseTree.node (some [⟨0, true⟩, ⟨2, true⟩, ⟨4, true⟩, ⟨6, true⟩]) (ClauseTree.node (some [⟨0, true⟩, ⟨4, true⟩, ⟨8, true⟩, ⟨12, true⟩]) (ClauseTree.node (some [⟨1, false⟩, ⟨3, false⟩, ⟨5, false⟩]) (ClauseTree.node (some [⟨2, true⟩, ⟨5, true⟩, ⟨8, true⟩, ⟨11, true⟩]) (ClauseTree.node (some [⟨5, false⟩, ⟨8, false⟩, ⟨11, false⟩]) ClauseTree.empty ClauseTree.empty) (ClauseTree.node (some [⟨9, true⟩, ⟨11, true⟩, ⟨13, true⟩, ⟨15, true⟩]) ClauseTree.empty ClauseTree.empty)) (ClauseTree.node (some [⟨3, false⟩, ⟨9, false⟩, ⟨15, false⟩]) (ClauseTree.node (some [⟨7, false⟩, ⟨9, false⟩, ⟨11, false⟩]) ClauseTree.empty ClauseTree.empty) (ClauseTree.node (some [⟨13, false⟩, ⟨14, false⟩, ⟨15, false⟩]) ClauseTree.empty ClauseTree.empty))) (ClauseTree.node (some [⟨1, false⟩, ⟨7, false⟩, ⟨13, false⟩]) (ClauseTree.node (some [⟨3, true⟩, ⟨4, true⟩, ⟨5, true⟩, ⟨6, true⟩]) (ClauseTree.node (some [⟨6, false⟩, ⟨8, false⟩, ⟨10, false⟩]) ClauseTree.empty ClauseTree.empty) (ClauseTree.node (some [⟨11, false⟩, ⟨12, false⟩, ⟨13, false⟩]) ClauseTree.empty ClauseTree.empty)) (ClauseTree.node (some [⟨4, false⟩, ⟨8, false⟩, ⟨12, false⟩]) (ClauseTree.node (some [⟨8, false⟩, ⟨10, false⟩, ⟨12, false⟩]) ClauseTree.empty ClauseTree.empty) ClauseTree.empty))) (ClauseTree.node (some [⟨0, false⟩, ⟨7, false⟩, ⟨14, false⟩]) (ClauseTree.node (some [⟨1, false⟩, ⟨5, false⟩, ⟨9, false⟩]) (ClauseTree.node (some [⟨2, true⟩, ⟨7, true⟩, ⟨12, true⟩, ⟨17, true⟩]) (ClauseTree.node (some [⟨5, false⟩, ⟨10, false⟩, ⟨15, false⟩]) ClauseTree.empty ClauseTree.empty) (ClauseTree.node (some [⟨10, true⟩, ⟨11, true⟩, ⟨12, true⟩, ⟨13, true⟩]) ClauseTree.empty ClauseTree.empty)) (ClauseTree.node (some [⟨4, false⟩, ⟨6, false⟩, ⟨8, false⟩]) (ClauseTree.node (some [⟨7, false⟩, ⟨11, false⟩, ⟨15, false⟩]) ClauseTree.empty ClauseTree.empty) (ClauseTree.node (some [⟨14, true⟩, ⟨15, true⟩, ⟨16, true⟩, ⟨17, true⟩]) ClauseTree.empty ClauseTree.empty))) (ClauseTree.node (some [⟨2, true⟩, ⟨3, true⟩, ⟨4, true⟩, ⟨5, true⟩]) (ClauseTree.node (some [⟨3, true⟩, ⟨6, true⟩, ⟨9, true⟩, ⟨12, true⟩]) (ClauseTree.node (some [⟨6, false⟩, ⟨10, false⟩, ⟨14, false⟩]) ClauseTree.empty ClauseTree.empty) (ClauseTree.node (some [⟨11, false⟩, ⟨14, false⟩, ⟨17, false⟩]) ClauseTree.empty ClauseTree.empty)) (ClauseTree.node (some [⟨5, false⟩, ⟨6, false⟩, ⟨7, false⟩]) (ClauseTree.node (some [⟨8, false⟩, ⟨12, false⟩, ⟨16, false⟩]) ClauseTree.empty ClauseTree.empty) ClauseTree.empty)))) (ClauseTree.node (some [⟨0, true⟩, ⟨3, true⟩, ⟨6, true⟩, ⟨9, true⟩]) (ClauseTree.node (some [⟨0, true⟩, ⟨5, true⟩, ⟨10, true⟩, ⟨15, true⟩]) (ClauseTree.node (some [⟨1, false⟩, ⟨4, false⟩, ⟨7, false⟩]) (ClauseTree.node (some [⟨2, true⟩, ⟨6, true⟩, ⟨10, true⟩, ⟨14, true⟩]) (ClauseTree.node (some [⟨5, false⟩, ⟨9, false⟩, ⟨13, false⟩]) ClauseTree.empty ClauseTree.empty) (ClauseTree.node (some [⟨9, false⟩, ⟨13, false⟩, ⟨17, false⟩]) ClauseTree.empty ClauseTree.empty)) (ClauseTree.node (some [⟨4, false⟩, ⟨5, false⟩, ⟨6, false⟩]) (ClauseTree.node (some [⟨7, false⟩, ⟨10, false⟩, ⟨13, false⟩]) ClauseTree.empty ClauseTree.empty) (ClauseTree.node (some [⟨13, false⟩, ⟨15, false⟩, ⟨17, false⟩]) ClauseTree.empty ClauseTree.empty))) (ClauseTree.node (some [⟨1, false⟩, ⟨9, false⟩, ⟨17, false⟩]) (ClauseTree.node (some [⟨3, true⟩, ⟨5, true⟩, ⟨7, true⟩, ⟨9, true⟩]) (ClauseTree.node (some [⟨6, false⟩, ⟨9, false⟩, ⟨12, false⟩]) ClauseTree.empty ClauseTree.empty) (ClauseTree.node (some [⟨11, false⟩, ⟨13, false⟩, ⟨15, false⟩]) ClauseTree.empty ClauseTree.empty)) (ClauseTree.node (some [⟨4, false⟩, ⟨9, false⟩, ⟨14, false⟩]) (ClauseTree.node (some [⟨8, false⟩, ⟨11, false⟩, ⟨14, false⟩]) ClauseTree.empty ClauseTree.empty) ClauseTree.empty))) (ClauseTree.node (some [⟨1, false⟩, ⟨2, false⟩, ⟨3, false⟩]) (ClauseTree.node (some [⟨1, false⟩, ⟨6, false⟩, ⟨11, false⟩]) (ClauseTree.node (some [⟨2, false⟩, ⟨9, false⟩, ⟨16, false⟩]) (ClauseTree.node (some [⟨6, false⟩, ⟨7, false⟩, ⟨8, false⟩]) ClauseTree.empty ClauseTree.empty) (ClauseTree.node (some [⟨10, true⟩, ⟨12, true⟩, ⟨14, true⟩, ⟨16, true⟩]) ClauseTree.empty ClauseTree.empty)) (ClauseTree.node (some [⟨4, false⟩, ⟨7, false⟩, ⟨10, false⟩]) (ClauseTree.node (some [⟨8, false⟩, ⟨9, false⟩, ⟨10, false⟩]) ClauseTree.empty ClauseTree.empty) ClauseTree.empty)) (ClauseTree.node (some [⟨2, true⟩, ⟨4, true⟩, ⟨6, true⟩, ⟨8, true⟩]) (ClauseTree.node (some [⟨3, true⟩, ⟨7, true⟩, ⟨11, true⟩, ⟨15, true⟩]) (ClauseTree.node (some [⟨7, false⟩, ⟨8, false⟩, ⟨9, false⟩]) ClauseTree.empty ClauseTree.empty) (ClauseTree.node (some [⟨12, true⟩, ⟨13, true⟩, ⟨14, true⟩, ⟨15, true⟩]) ClauseTree.empty ClauseTree.empty)) (ClauseTree.node (some [⟨5, false⟩, ⟨7, false⟩, ⟨9, false⟩]) (ClauseTree.node (some [⟨9, true⟩, ⟨10, true⟩, ⟨11, true⟩, ⟨12, true⟩]) ClauseTree.empty ClauseTree.empty) ClauseTree.empty))))) (ClauseTree.node (some [⟨0, false⟩, ⟨2, false⟩, ⟨4, false⟩]) (ClauseTree.node (some [⟨0, false⟩, ⟨3, false⟩, ⟨6, false⟩]) (ClauseTree.node (some [⟨0, false⟩, ⟨5, false⟩, ⟨10, false⟩]) (ClauseTree.node (some [⟨1, true⟩, ⟨3, true⟩, ⟨5, true⟩, ⟨7, true⟩]) (ClauseTree.node (some [⟨2, false⟩, ⟨6, false⟩, ⟨10, false⟩]) (ClauseTree.node (some [⟨5, true⟩, ⟨8, true⟩, ⟨11, true⟩, ⟨14, true⟩]) ClauseTree.empty ClauseTree.empty) (ClauseTree.node (some [⟨9, false⟩, ⟨12, false⟩, ⟨15, false⟩]) ClauseTree.empty ClauseTree.empty)) (ClauseTree.node (some [⟨3, false⟩, ⟨10, false⟩, ⟨17, false⟩]) (ClauseTree.node (some [⟨7, true⟩, ⟨9, true⟩, ⟨11, true⟩, ⟨13, true⟩]) ClauseTree.empty ClauseTree.empty) (ClauseTree.node (some [⟨13, true⟩, ⟨14, true⟩, ⟨15, true⟩, ⟨16, true⟩]) ClauseTree.empty ClauseTree.empty))) (ClauseTree.node (some [⟨1, false⟩, ⟨8, false⟩, ⟨15, false⟩]) (ClauseTree.node (some [⟨3, false⟩, ⟨5, false⟩, ⟨7, false⟩]) (ClauseTree.node (some [⟨6, true⟩, ⟨8, true⟩, ⟨10, true⟩, ⟨12, true⟩]) ClauseTree.empty ClauseTree.empty) (ClauseTree.node (some [⟨11, true⟩, ⟨12, true⟩, ⟨13, true⟩, ⟨14, true⟩]) ClauseTree.empty ClauseTree.empty)) (ClauseTree.node (some [⟨4, true⟩, ⟨8, true⟩, ⟨12, true⟩, ⟨16, true⟩]) (ClauseTree.node (some [⟨8, true⟩, ⟨10, true⟩, ⟨12, true⟩, ⟨14, true⟩]) ClauseTree.empty ClauseTree.empty) ClauseTree.empty))) (ClauseTree.node (some [⟨0, false⟩, ⟨8, false⟩, ⟨16, false⟩]) (ClauseTree.node (some [⟨1, true⟩, ⟨5, true⟩, ⟨9, true⟩, ⟨13, true⟩]) (ClauseTree.node (some [⟨2, false⟩, ⟨8, false⟩, ⟨14, false⟩]) (ClauseTree.node (some [⟨5, false⟩, ⟨11, false⟩, ⟨17, false⟩]) ClauseTree.empty ClauseTree.empty) (ClauseTree.node (some [⟨10, false⟩, ⟨12, false⟩, ⟨14, false⟩]) ClauseTree.empty ClauseTree.empty)) (ClauseTree.node (some [⟨4, true⟩, ⟨6, true⟩, ⟨8, true⟩, ⟨10, true⟩]) (ClauseTree.node (some [⟨7, false⟩, ⟨12, false⟩, ⟨17, false⟩]) ClauseTree.empty ClauseTree.empty) (ClauseTree.node (some [⟨15, false⟩, ⟨16, false⟩, ⟨17, false⟩]) ClauseTree.empty ClauseTree.empty))) (ClauseTree.node (some [⟨2, false⟩, ⟨4, false⟩, ⟨6, false⟩]) (ClauseTree.node (some [⟨3, false⟩, ⟨7, false⟩, ⟨11, false⟩]) (ClauseTree.node (some [⟨6, false⟩, ⟨11, false⟩, ⟨16, false⟩]) ClauseTree.empty ClauseTree.empty) (ClauseTree.node (some [⟨12, false⟩, ⟨13, false⟩, ⟨14, false⟩]) ClauseTree.empty ClauseTree.empty)) (ClauseTree.node (some [⟨5, true⟩, ⟨6, true⟩, ⟨7, true⟩, ⟨8, true⟩]) (ClauseTree.node (some [⟨9, false⟩, ⟨10, false⟩, ⟨11, false⟩]) ClauseTree.empty ClauseTree.empty) ClauseTree.empty)))) (ClauseTree.node (some [⟨0, false⟩, ⟨4, false⟩, ⟨8, false⟩]) (ClauseTree.node (some [⟨0, false⟩, ⟨6, false⟩, ⟨12, false⟩]) (ClauseTree.node (some [⟨1, true⟩, ⟨4, true⟩, ⟨7, true⟩, ⟨10, true⟩]) (ClauseTree.node (some [⟨2, false⟩, ⟨7, false⟩, ⟨12, false⟩]) (ClauseTree.node (some [⟨5, true⟩, ⟨9, true⟩, ⟨13, true⟩, ⟨17, true⟩]) ClauseTree.empty ClauseTree.empty) (ClauseTree.node (some [⟨10, false⟩, ⟨11, false⟩, ⟨12, false⟩]) ClauseTree.empty ClauseTree.empty)) (ClauseTree.node (some [⟨4, true⟩, ⟨5, true⟩, ⟨6, true⟩, ⟨7, true⟩]) (ClauseTree.node (some [⟨7, true⟩, ⟨10, true⟩, ⟨13, true⟩, ⟨16, true⟩]) ClauseTree.empty ClauseTree.empty) (ClauseTree.node (some [⟨14, false⟩, ⟨15, false⟩, ⟨16, false⟩]) ClauseTree.empty ClauseTree.empty))) (ClauseTree.node (some [⟨2, false⟩, ⟨3, false⟩, ⟨4, false⟩]) (ClauseTree.node (some [⟨3, false⟩, ⟨6, false⟩, ⟨9, false⟩]) (ClauseTree.node (some [⟨6, true⟩, ⟨9, true⟩, ⟨12, true⟩, ⟨15, true⟩]) ClauseTree.empty ClauseTree.empty) (ClauseTree.node (some [⟨11, true⟩, ⟨13, true⟩, ⟨15, true⟩, ⟨17, true⟩]) ClauseTree.empty ClauseTree.empty)) (ClauseTree.node (some [⟨4, false⟩, ⟨10, false⟩, ⟨16, false⟩]) (ClauseTree.node (some [⟨8, true⟩, ⟨11, true⟩, ⟨14, true⟩, ⟨17, true⟩]) ClauseTree.empty ClauseTree.empty) ClauseTree.empty))) (ClauseTree.node (some [⟨1, true⟩, ⟨2, true⟩, ⟨3, true⟩, ⟨4, true⟩]) (ClauseTree.node (some [⟨1, true⟩, ⟨6, true⟩, ⟨11, true⟩, ⟨16, true⟩]) (ClauseTree.node (some [⟨3, false⟩, ⟨4, false⟩, ⟨5, false⟩]) (ClauseTree.node (some [⟨6, true⟩, ⟨7, true⟩, ⟨8, true⟩, ⟨9, true⟩]) ClauseTree.empty ClauseTree.empty) (ClauseTree.node (some [⟨10, false⟩, ⟨13, false⟩, ⟨16, false⟩]) ClauseTree.empty ClauseTree.empty)) (ClauseTree.node (some [⟨4, true⟩, ⟨7, true⟩, ⟨10, true⟩, ⟨13, true⟩]) (ClauseTree.node (some [⟨8, true⟩, ⟨9, true⟩, ⟨10, true⟩, ⟨11, true⟩]) ClauseTree.empty ClauseTree.empty) ClauseTree.empty)) (ClauseTree.node (some [⟨2, false⟩, ⟨5, false⟩, ⟨8, false⟩]) (ClauseTree.node (some [⟨3, false⟩, ⟨8, false⟩, ⟨13, false⟩]) (ClauseTree.node (some [⟨7, true⟩, ⟨8, true⟩, ⟨9, true⟩, ⟨10, true⟩]) ClauseTree.empty ClauseTree.empty) (ClauseTree.node (some [⟨12, false⟩, ⟨14, false⟩, ⟨16, false⟩]) ClauseTree.empty ClauseTree.empty)) (ClauseTree.node (some [⟨5, true⟩, ⟨7, true⟩, ⟨9, true⟩, ⟨11, true⟩]) (ClauseTree.node (some [⟨9, false⟩, ⟨11, false⟩, ⟨13, false⟩]) ClauseTree.empty ClauseTree.empty) ClauseTree.empty))))))

def stage0W234N18LratSteps : LRATTree :=
  (LRATTree.seq (LRATTree.seq (LRATTree.seq (LRATTree.seq (LRATTree.seq (LRATTree.one ⟨(BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))))), [⟨0, true⟩, ⟨1, true⟩, ⟨2, true⟩, ⟨4, true⟩, ⟨5, true⟩, ⟨9, true⟩], [(BinIdx.bit0 BinIdx.root), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root))))))]⟩) (LRATTree.one ⟨(BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))))), [⟨0, true⟩, ⟨1, true⟩, ⟨2, true⟩, ⟨4, true⟩], [(BinIdx.bit0 BinIdx.root), (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root))))))]⟩)) (LRATTree.seq (LRATTree.one ⟨(BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))))), [⟨1, true⟩, ⟨2, true⟩, ⟨3, false⟩, ⟨5, true⟩, ⟨8, true⟩], [(BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))))]⟩) (LRATTree.one ⟨(BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))))), [⟨0, true⟩, ⟨1, true⟩, ⟨2, true⟩], [(BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))))), (BinIdx.bit0 BinIdx.root), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))]⟩))) (LRATTree.seq (LRATTree.seq (LRATTree.one ⟨(BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))))), [⟨1, true⟩, ⟨2, false⟩, ⟨3, false⟩, ⟨5, true⟩, ⟨8, false⟩], [(BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root))))))]⟩) (LRATTree.one ⟨(BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))))), [⟨0, true⟩, ⟨1, true⟩, ⟨3, false⟩, ⟨5, true⟩], [(BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))))]⟩)) (LRATTree.seq (LRATTree.one ⟨(BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))))), [⟨0, true⟩, ⟨1, true⟩, ⟨3, false⟩], [(BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))))))]⟩) (LRATTree.seq (LRATTree.one ⟨(BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))))), [⟨0, true⟩, ⟨1, true⟩, ⟨10, false⟩], [(BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))))]⟩) (LRATTree.one ⟨(BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))))), [⟨2, false⟩, ⟨5, false⟩, ⟨9, false⟩, ⟨10, true⟩], [(BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))))))]⟩))))) (LRATTree.seq (LRATTree.seq (LRATTree.seq (LRATTree.one ⟨(BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))))), [⟨0, true⟩, ⟨2, false⟩, ⟨3, true⟩, ⟨5, false⟩, ⟨10, true⟩], [(BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))))]⟩) (LRATTree.one ⟨(BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), [⟨0, true⟩, ⟨1, true⟩], [(BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))))))]⟩)) (LRATTree.seq (LRATTree.one ⟨(BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), [⟨2, false⟩, ⟨8, true⟩, ⟨9, false⟩, ⟨10, true⟩, ⟨15, false⟩], [(BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root))))]⟩) (LRATTree.one ⟨(BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), [⟨0, true⟩, ⟨2, false⟩, ⟨5, true⟩, ⟨10, true⟩], [(BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))))))]⟩))) (LRATTree.seq (LRATTree.seq (LRATTree.one ⟨(BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), [⟨0, true⟩, ⟨2, false⟩, ⟨5, true⟩], [(BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))))))]⟩) (LRATTree.one ⟨(BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), [⟨0, true⟩, ⟨2, false⟩], [(BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))))]⟩)) (LRATTree.seq (LRATTree.one ⟨(BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), [⟨0, true⟩, ⟨5, false⟩, ⟨9, true⟩, ⟨10, false⟩], [(BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))), (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))))]⟩) (LRATTree.seq (LRATTree.one ⟨(BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), [⟨1, false⟩, ⟨2, true⟩, ⟨3, true⟩, ⟨5, true⟩, ⟨9, true⟩], [(BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))]⟩) (LRATTree.one ⟨(BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), [⟨0, true⟩, ⟨9, true⟩, ⟨10, false⟩], [(BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))))]⟩)))))) (LRATTree.seq (LRATTree.seq (LRATTree.seq (LRATTree.seq (LRATTree.one ⟨(BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), [⟨0, true⟩, ⟨10, false⟩], [(BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))))]⟩) (LRATTree.one ⟨(BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), [⟨0, true⟩, ⟨9, false⟩], [(BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))))]⟩)) (LRATTree.seq (LRATTree.one ⟨(BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), [⟨0, true⟩, ⟨5, true⟩], [(BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))))))]⟩) (LRATTree.one ⟨(BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), [⟨0, true⟩], [(BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))), (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root))))]⟩))) (LRATTree.seq (LRATTree.seq (LRATTree.one ⟨(BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), [⟨1, false⟩, ⟨5, false⟩, ⟨8, false⟩, ⟨9, true⟩], [(BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root))))]⟩) (LRATTree.one ⟨(BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), [⟨1, false⟩, ⟨5, false⟩, ⟨9, true⟩], [(BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))))]⟩)) (LRATTree.seq (LRATTree.one ⟨(BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), [⟨2, true⟩, ⟨4, false⟩, ⟨5, false⟩, ⟨9, true⟩], [(BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))]⟩) (LRATTree.seq (LRATTree.one ⟨(BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), [⟨2, true⟩, ⟨5, false⟩, ⟨9, true⟩], [(BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))))]⟩) (LRATTree.one ⟨(BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), [⟨5, false⟩, ⟨9, true⟩], [(BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))), (BinIdx.bit1 BinIdx.root), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))))]⟩))))) (LRATTree.seq (LRATTree.seq (LRATTree.seq (LRATTree.one ⟨(BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), [⟨2, false⟩, ⟨10, true⟩], [(BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), BinIdx.root, (BinIdx.bit1 BinIdx.root), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))]⟩) (LRATTree.one ⟨(BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), [⟨7, false⟩, ⟨10, true⟩], [(BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))))))]⟩)) (LRATTree.seq (LRATTree.one ⟨(BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), [⟨9, true⟩, ⟨10, true⟩], [(BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))))))]⟩) (LRATTree.seq (LRATTree.one ⟨(BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), [⟨2, true⟩, ⟨7, true⟩, ⟨9, true⟩], [(BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))))]⟩) (LRATTree.one ⟨(BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), [⟨2, true⟩, ⟨9, true⟩], [(BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))))]⟩)))) (LRATTree.seq (LRATTree.seq (LRATTree.one ⟨(BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), [⟨9, true⟩], [(BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), BinIdx.root, (BinIdx.bit1 BinIdx.root), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))))))]⟩) (LRATTree.one ⟨(BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), [⟨10, false⟩], [(BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit1 BinIdx.root), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root)))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))))]⟩)) (LRATTree.seq (LRATTree.one ⟨(BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), [⟨5, true⟩, ⟨8, true⟩], [(BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root))))))]⟩) (LRATTree.seq (LRATTree.one ⟨(BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), [⟨5, true⟩], [(BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root)))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))))]⟩) (LRATTree.one ⟨(BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), [], [(BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root))))))), (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 BinIdx.root)))), (BinIdx.bit1 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit1 BinIdx.root))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit1 BinIdx.root))))), (BinIdx.bit0 (BinIdx.bit1 (BinIdx.bit0 (BinIdx.bit0 (BinIdx.bit0 BinIdx.root)))))]⟩)))))))

theorem stage0_w234_n18_unsat_lrat : ¬ Satisfiable stage0W234N18LratTree.toCNF :=
  checkLRATTree_unsat_sound (fuel := 5) (T := stage0W234N18LratTree) (steps := stage0W234N18LratSteps) rfl

/-- BB(2,5) Bouncer proved non-halting by Regular RLE-Trie CTL. -/
def bb25BouncerTM : GeneralTM where
  numStates := 2
  numSyms := 5
  delta := fun q a =>
    match q, a with
    | 0, 0 => some ⟨1, .R, 1⟩
    | 0, 1 => some ⟨3, .L, 0⟩
    | 0, 2 => none
    | 0, 3 => some ⟨3, .R, 0⟩
    | 0, 4 => some ⟨4, .L, 0⟩
    | 1, 0 => some ⟨2, .L, 0⟩
    | 1, 1 => some ⟨3, .R, 1⟩
    | 1, 2 => some ⟨1, .R, 1⟩
    | 1, 3 => some ⟨3, .L, 1⟩
    | 1, 4 => some ⟨1, .L, 0⟩
    | _, _ => none

def bb25BouncerCert : CTLCert where
  numL := 5
  initL := 0
  deltaL := fun s a =>
    match s, a with
      | 0, 0 => 0
      | 0, 1 => 1
      | 0, 2 => 4
      | 0, 3 => 2
      | 0, 4 => 4
      | 1, 0 => 4
      | 1, 1 => 1
      | 1, 2 => 4
      | 1, 3 => 3
      | 1, 4 => 4
      | 2, 0 => 4
      | 2, 1 => 4
      | 2, 2 => 4
      | 2, 3 => 4
      | 2, 4 => 4
      | 3, 0 => 4
      | 3, 1 => 4
      | 3, 2 => 4
      | 3, 3 => 4
      | 3, 4 => 4
      | 4, 0 => 4
      | 4, 1 => 4
      | 4, 2 => 4
      | 4, 3 => 4
      | 4, 4 => 4
      | _, _ => 0
  numR := 9
  initR := 0
  deltaR := fun s a =>
    match s, a with
      | 0, 0 => 0
      | 0, 1 => 8
      | 0, 2 => 1
      | 0, 3 => 8
      | 0, 4 => 8
      | 1, 0 => 8
      | 1, 1 => 2
      | 1, 2 => 8
      | 1, 3 => 3
      | 1, 4 => 8
      | 2, 0 => 8
      | 2, 1 => 8
      | 2, 2 => 8
      | 2, 3 => 8
      | 2, 4 => 8
      | 3, 0 => 4
      | 3, 1 => 5
      | 3, 2 => 6
      | 3, 3 => 3
      | 3, 4 => 8
      | 4, 0 => 8
      | 4, 1 => 8
      | 4, 2 => 8
      | 4, 3 => 8
      | 4, 4 => 8
      | 5, 0 => 8
      | 5, 1 => 8
      | 5, 2 => 8
      | 5, 3 => 8
      | 5, 4 => 8
      | 6, 0 => 7
      | 6, 1 => 8
      | 6, 2 => 8
      | 6, 3 => 8
      | 6, 4 => 8
      | 7, 0 => 8
      | 7, 1 => 8
      | 7, 2 => 8
      | 7, 3 => 8
      | 7, 4 => 8
      | 8, 0 => 8
      | 8, 1 => 8
      | 8, 2 => 8
      | 8, 3 => 8
      | 8, 4 => 8
      | _, _ => 0
  inv := fun sL q sR =>
    match sL, q, sR with
      | 0, 0, 0 => true
      | 0, 0, 2 => true
      | 0, 0, 4 => true
      | 0, 0, 5 => true
      | 0, 0, 7 => true
      | 0, 1, 3 => true
      | 0, 1, 4 => true
      | 0, 1, 5 => true
      | 1, 0, 2 => true
      | 1, 0, 5 => true
      | 1, 1, 0 => true
      | 1, 1, 3 => true
      | 1, 1, 5 => true
      | 1, 1, 6 => true
      | 2, 1, 3 => true
      | 3, 1, 3 => true
      | _, _, _ => false
  entryStep := 0

theorem bb25_bouncer_regular_ctl_non_halting : ∀ t : Nat, tmRun bb25BouncerTM t ≠ none :=
  checkCTLCert_non_halting_sound bb25BouncerTM bb25BouncerCert rfl

/-- BB(2,5) Translated Cycler proved non-halting by inductive window invariance. -/
def bb25TransCyclerTM : GeneralTM where
  numStates := 2
  numSyms := 5
  delta := fun q a =>
    match q, a with
    | 0, 0 => some ⟨1, .R, 1⟩
    | 0, 1 => some ⟨4, .R, 0⟩
    | 0, 2 => none
    | 0, 3 => some ⟨2, .R, 0⟩
    | 0, 4 => some ⟨0, .R, 1⟩
    | 1, 0 => some ⟨3, .L, 0⟩
    | 1, 1 => some ⟨1, .R, 1⟩
    | 1, 2 => some ⟨3, .R, 1⟩
    | 1, 3 => some ⟨4, .R, 0⟩
    | 1, 4 => some ⟨2, .L, 1⟩
    | _, _ => none

def bb25TransCyclerCert : TranslatedCyclerCert where
  entryStep := 0
  period := 4
  winLeft := []
  tailLeft := []
  state := 0
  rightTape := []
  deltaLeft := [2, 4]

theorem bb25_transcycler_non_halting : ∀ t : Nat, tmRun bb25TransCyclerTM t ≠ none :=
  checkTranslatedCyclerCert_non_halting_sound bb25TransCyclerTM bb25TransCyclerCert rfl

/-- BB(6) All-6-State Bouncer proved non-halting by Regular CTL. -/
def bb6All6BouncerTM : GeneralTM where
  numStates := 6
  numSyms := 2
  delta := fun q a =>
    match q, a with
    | 0, 0 => some ⟨1, .R, 1⟩
    | 0, 1 => some ⟨1, .R, 0⟩
    | 1, 0 => some ⟨1, .L, 2⟩
    | 1, 1 => some ⟨1, .R, 1⟩
    | 2, 0 => some ⟨1, .R, 3⟩
    | 2, 1 => some ⟨1, .L, 2⟩
    | 3, 0 => some ⟨1, .L, 4⟩
    | 3, 1 => some ⟨1, .R, 3⟩
    | 4, 0 => some ⟨1, .R, 0⟩
    | 4, 1 => some ⟨1, .L, 5⟩
    | 5, 0 => none
    | 5, 1 => some ⟨1, .L, 1⟩
    | _, _ => none

def bb6All6BouncerCert : CTLCert where
  numL := 5
  initL := 0
  deltaL := fun s a =>
    match s, a with
      | 0, 0 => 0
      | 0, 1 => 2
      | 1, 0 => 1
      | 1, 1 => 2
      | 2, 0 => 3
      | 2, 1 => 4
      | 3, 0 => 1
      | 3, 1 => 2
      | 4, 0 => 3
      | 4, 1 => 4
      | _, _ => 0
  numR := 5
  initR := 0
  deltaR := fun s a =>
    match s, a with
      | 0, 0 => 0
      | 0, 1 => 2
      | 1, 0 => 1
      | 1, 1 => 2
      | 2, 0 => 3
      | 2, 1 => 4
      | 3, 0 => 1
      | 3, 1 => 2
      | 4, 0 => 3
      | 4, 1 => 4
      | _, _ => 0
  inv := fun sL q sR =>
    match sL, q, sR with
      | 0, 0, 0 => true
      | 0, 1, 3 => true
      | 0, 1, 4 => true
      | 0, 2, 3 => true
      | 0, 2, 4 => true
      | 0, 5, 4 => true
      | 1, 1, 3 => true
      | 1, 1, 4 => true
      | 1, 2, 3 => true
      | 1, 2, 4 => true
      | 1, 5, 4 => true
      | 2, 1, 0 => true
      | 2, 1, 2 => true
      | 2, 1, 3 => true
      | 2, 1, 4 => true
      | 2, 2, 3 => true
      | 2, 2, 4 => true
      | 2, 3, 2 => true
      | 2, 3, 4 => true
      | 2, 4, 4 => true
      | 2, 5, 4 => true
      | 3, 1, 3 => true
      | 3, 1, 4 => true
      | 3, 2, 3 => true
      | 3, 2, 4 => true
      | 3, 5, 4 => true
      | 4, 1, 0 => true
      | 4, 1, 1 => true
      | 4, 1, 2 => true
      | 4, 1, 3 => true
      | 4, 1, 4 => true
      | 4, 2, 3 => true
      | 4, 2, 4 => true
      | 4, 3, 0 => true
      | 4, 3, 1 => true
      | 4, 3, 2 => true
      | 4, 3, 3 => true
      | 4, 3, 4 => true
      | 4, 4, 4 => true
      | 4, 5, 4 => true
      | _, _, _ => false
  entryStep := 0

theorem bb6_all6_bouncer_ctl_non_halting : ∀ t : Nat, tmRun bb6All6BouncerTM t ≠ none :=
  checkCTLCert_non_halting_sound bb6All6BouncerTM bb6All6BouncerCert rfl

/-- BB(6) Parity-Guarded Machine proved non-halting by Weighted-FSA Modulo-2 Counting CTL. -/
def bb6ParityWeightedFSATM : GeneralTM where
  numStates := 6
  numSyms := 2
  delta := fun q a =>
    match q, a with
    | 0, 0 => some ⟨1, .R, 1⟩
    | 0, 1 => some ⟨1, .R, 0⟩
    | 1, 0 => some ⟨1, .R, 2⟩
    | 1, 1 => some ⟨1, .R, 1⟩
    | 2, 0 => some ⟨0, .L, 3⟩
    | 2, 1 => some ⟨1, .L, 2⟩
    | 3, 0 => some ⟨0, .R, 0⟩
    | 3, 1 => some ⟨1, .L, 4⟩
    | 4, 0 => some ⟨0, .L, 5⟩
    | 4, 1 => some ⟨1, .L, 3⟩
    | 5, 0 => none
    | 5, 1 => some ⟨1, .L, 5⟩
    | _, _ => none

def bb6ParityWeightedFSACert : CTLCert where
  numL := 4
  initL := 0
  deltaL := fun s a =>
    match s, a with
      | 0, 0 => 0
      | 0, 1 => 1
      | 1, 0 => 3
      | 1, 1 => 2
      | 2, 0 => 3
      | 2, 1 => 1
      | 3, 0 => 3
      | 3, 1 => 3
      | _, _ => 0
  numR := 6
  initR := 0
  deltaR := fun s a =>
    match s, a with
      | 0, 0 => 0
      | 0, 1 => 1
      | 1, 0 => 2
      | 1, 1 => 3
      | 2, 0 => 5
      | 2, 1 => 5
      | 3, 0 => 4
      | 3, 1 => 1
      | 4, 0 => 5
      | 4, 1 => 5
      | 5, 0 => 5
      | 5, 1 => 5
      | _, _ => 0
  inv := fun sL q sR =>
    match sL, q, sR with
      | 0, 0, 0 => true
      | 0, 0, 3 => true
      | 0, 3, 4 => true
      | 0, 4, 3 => true
      | 1, 0, 1 => true
      | 1, 1, 0 => true
      | 1, 3, 1 => true
      | 2, 0, 0 => true
      | 2, 0, 3 => true
      | 2, 2, 0 => true
      | 2, 4, 3 => true
      | _, _, _ => false
  entryStep := 0

theorem bb6_parity_weighted_fsa_non_halting : ∀ t : Nat, tmRun bb6ParityWeightedFSATM t ≠ none :=
  checkCTLCert_non_halting_sound bb6ParityWeightedFSATM bb6ParityWeightedFSACert rfl

/-- BB(6) Translated Cycler proved non-halting by inductive window invariance. -/
def bb6TransCyclerTM : GeneralTM where
  numStates := 6
  numSyms := 2
  delta := fun q a =>
    match q, a with
    | 0, 0 => some ⟨1, .R, 1⟩
    | 0, 1 => some ⟨1, .L, 2⟩
    | 1, 0 => some ⟨1, .R, 2⟩
    | 1, 1 => some ⟨1, .R, 1⟩
    | 2, 0 => some ⟨0, .R, 3⟩
    | 2, 1 => some ⟨1, .L, 0⟩
    | 3, 0 => some ⟨1, .L, 4⟩
    | 3, 1 => some ⟨0, .R, 3⟩
    | 4, 0 => some ⟨1, .R, 5⟩
    | 4, 1 => some ⟨1, .L, 4⟩
    | 5, 0 => none
    | 5, 1 => some ⟨0, .R, 0⟩
    | _, _ => none

def bb6TransCyclerCert : TranslatedCyclerCert where
  entryStep := 0
  period := 6
  winLeft := []
  tailLeft := []
  state := 0
  rightTape := []
  deltaLeft := [0, 1, 1, 1]

theorem bb6_transcycler_non_halting : ∀ t : Nat, tmRun bb6TransCyclerTM t ≠ none :=
  checkTranslatedCyclerCert_non_halting_sound bb6TransCyclerTM bb6TransCyclerCert rfl

/-- STAGE-0 CALIBRATION (not discovery): exact D_mono(26) <= 40. -/
def stage0DMono26EvenUpperLines : List DualLine :=
  [⟨0, 0, 25⟩, ⟨0, 1, 20⟩, ⟨0, 2, 16⟩, ⟨0, 3, 12⟩, ⟨0, 4, 9⟩, ⟨0, 5, 6⟩, ⟨0, 6, 4⟩, ⟨0, 7, 2⟩, ⟨0, 8, 1⟩, ⟨0, 17, 1⟩, ⟨0, 18, 2⟩, ⟨0, 19, 4⟩, ⟨0, 20, 6⟩, ⟨0, 21, 9⟩, ⟨0, 22, 12⟩, ⟨0, 23, 16⟩, ⟨0, 24, 20⟩, ⟨0, 25, 25⟩, ⟨2, (-18 : Int), 7⟩, ⟨2, (-16 : Int), 13⟩, ⟨2, (-14 : Int), 18⟩, ⟨2, (-12 : Int), 22⟩, ⟨2, (-10 : Int), 26⟩, ⟨2, (-8 : Int), 30⟩, ⟨2, (-6 : Int), 33⟩, ⟨2, (-4 : Int), 36⟩, ⟨2, (-2 : Int), 37⟩, ⟨2, 0, 38⟩, ⟨2, 2, 37⟩, ⟨2, 4, 36⟩, ⟨2, 6, 33⟩, ⟨2, 8, 30⟩, ⟨2, 10, 26⟩, ⟨2, 12, 22⟩, ⟨2, 14, 18⟩, ⟨2, 16, 13⟩, ⟨2, 18, 7⟩, ⟨1, 0, 25⟩, ⟨1, 1, 20⟩, ⟨1, 2, 16⟩, ⟨1, 3, 12⟩, ⟨1, 4, 9⟩, ⟨1, 5, 6⟩, ⟨1, 6, 4⟩, ⟨1, 7, 2⟩, ⟨1, 8, 1⟩, ⟨1, 17, 1⟩, ⟨1, 18, 2⟩, ⟨1, 19, 4⟩, ⟨1, 20, 6⟩, ⟨1, 21, 9⟩, ⟨1, 22, 12⟩, ⟨1, 23, 16⟩, ⟨1, 24, 20⟩, ⟨1, 25, 25⟩, ⟨3, 6, 7⟩, ⟨3, 8, 14⟩, ⟨3, 10, 19⟩, ⟨3, 12, 24⟩, ⟨3, 14, 27⟩, ⟨3, 16, 31⟩, ⟨3, 18, 35⟩, ⟨3, 20, 38⟩, ⟨3, 22, 40⟩, ⟨3, 24, 41⟩, ⟨3, 26, 41⟩, ⟨3, 28, 40⟩, ⟨3, 30, 38⟩, ⟨3, 32, 35⟩, ⟨3, 34, 31⟩, ⟨3, 36, 27⟩, ⟨3, 38, 24⟩, ⟨3, 40, 19⟩, ⟨3, 42, 14⟩, ⟨3, 44, 7⟩]

theorem stage0_dmono26_even_upper_le_40 : ∀ pts : List GridPt, ValidDMonoSet 26 0 pts → pts.length ≤ 40 :=
  checkDMonoUpperCert_sound 26 0 69 stage0DMono26EvenUpperLines rfl

/-- OPEN FRONTIER: certified bracket 46 <= D_mono(32) <= 50 (even=odd by reflection). -/
def openDMono32EvenLowerPts : List GridPt :=
  [(0, 14), (0, 20), (1, 9), (1, 27), (2, 6), (2, 12), (3, 1), (3, 7), (4, 20), (4, 28), (5, 13), (5, 23), (7, 1), (7, 5), (8, 28), (9, 23), (9, 31), (11, 29), (12, 0), (13, 7), (13, 13), (14, 2), (14, 4), (17, 27), (17, 29), (18, 18), (18, 24), (19, 31), (20, 2), (22, 0), (22, 8), (23, 3), (24, 26), (24, 30), (26, 8), (26, 18), (27, 3), (27, 11), (28, 24), (28, 30), (29, 19), (29, 25), (30, 4), (30, 22), (31, 11), (31, 17)]

theorem open_dmono32_even_lower_ge_46 : ValidDMonoSet 32 0 openDMono32EvenLowerPts ∧ openDMono32EvenLowerPts.length = 46 :=
  ⟨checkDMonoLowerCert_sound 32 0 openDMono32EvenLowerPts rfl, rfl⟩

/-- OPEN FRONTIER: certified bracket 46 <= D_mono(32) <= 50 (even=odd by reflection). -/
def openDMono32EvenUpperLines : List DualLine :=
  [⟨0, 0, 7⟩, ⟨0, 1, 6⟩, ⟨0, 2, 5⟩, ⟨0, 3, 4⟩, ⟨0, 4, 3⟩, ⟨0, 5, 2⟩, ⟨0, 6, 2⟩, ⟨0, 7, 1⟩, ⟨0, 8, 1⟩, ⟨0, 23, 1⟩, ⟨0, 24, 1⟩, ⟨0, 25, 2⟩, ⟨0, 26, 2⟩, ⟨0, 27, 3⟩, ⟨0, 28, 4⟩, ⟨0, 29, 5⟩, ⟨0, 30, 6⟩, ⟨0, 31, 7⟩, ⟨2, (-24 : Int), 2⟩, ⟨2, (-22 : Int), 4⟩, ⟨2, (-20 : Int), 5⟩, ⟨2, (-18 : Int), 6⟩, ⟨2, (-16 : Int), 7⟩, ⟨2, (-14 : Int), 8⟩, ⟨2, (-12 : Int), 9⟩, ⟨2, (-10 : Int), 10⟩, ⟨2, (-8 : Int), 11⟩, ⟨2, (-6 : Int), 12⟩, ⟨2, (-4 : Int), 13⟩, ⟨2, (-2 : Int), 13⟩, ⟨2, 0, 13⟩, ⟨2, 2, 13⟩, ⟨2, 4, 13⟩, ⟨2, 6, 12⟩, ⟨2, 8, 11⟩, ⟨2, 10, 10⟩, ⟨2, 12, 9⟩, ⟨2, 14, 8⟩, ⟨2, 16, 7⟩, ⟨2, 18, 6⟩, ⟨2, 20, 5⟩, ⟨2, 22, 4⟩, ⟨2, 24, 2⟩, ⟨1, 0, 7⟩, ⟨1, 1, 6⟩, ⟨1, 2, 5⟩, ⟨1, 3, 4⟩, ⟨1, 4, 3⟩, ⟨1, 5, 2⟩, ⟨1, 6, 2⟩, ⟨1, 7, 1⟩, ⟨1, 8, 1⟩, ⟨1, 23, 1⟩, ⟨1, 24, 1⟩, ⟨1, 25, 2⟩, ⟨1, 26, 2⟩, ⟨1, 27, 3⟩, ⟨1, 28, 4⟩, ⟨1, 29, 5⟩, ⟨1, 30, 6⟩, ⟨1, 31, 7⟩, ⟨3, 8, 2⟩, ⟨3, 10, 4⟩, ⟨3, 12, 5⟩, ⟨3, 14, 6⟩, ⟨3, 16, 7⟩, ⟨3, 18, 8⟩, ⟨3, 20, 9⟩, ⟨3, 22, 10⟩, ⟨3, 24, 11⟩, ⟨3, 26, 12⟩, ⟨3, 28, 12⟩, ⟨3, 30, 12⟩, ⟨3, 32, 12⟩, ⟨3, 34, 12⟩, ⟨3, 36, 12⟩, ⟨3, 38, 11⟩, ⟨3, 40, 10⟩, ⟨3, 42, 9⟩, ⟨3, 44, 8⟩, ⟨3, 46, 7⟩, ⟨3, 48, 6⟩, ⟨3, 50, 5⟩, ⟨3, 52, 4⟩, ⟨3, 54, 2⟩]

theorem open_dmono32_even_upper_le_50 : ∀ pts : List GridPt, ValidDMonoSet 32 0 pts → pts.length ≤ 50 :=
  checkDMonoUpperCert_sound 32 0 21 openDMono32EvenUpperLines rfl

/-- OPEN FRONTIER: certified bracket 46 <= D_even(33) <= 51. -/
def openDMono33EvenLowerPts : List GridPt :=
  [(0, 12), (0, 18), (1, 23), (1, 29), (2, 6), (2, 24), (3, 5), (3, 11), (4, 28), (5, 31), (6, 18), (6, 22), (7, 7), (8, 2), (8, 12), (9, 29), (10, 0), (10, 24), (11, 1), (11, 5), (12, 30), (14, 28), (16, 0), (16, 32), (18, 4), (20, 2), (21, 27), (21, 31), (22, 8), (22, 32), (23, 3), (24, 20), (24, 30), (25, 25), (26, 10), (26, 14), (27, 1), (28, 4), (29, 21), (29, 27), (30, 8), (30, 26), (31, 3), (31, 9), (32, 14), (32, 20)]

theorem open_dmono33_even_lower_ge_46 : ValidDMonoSet 33 0 openDMono33EvenLowerPts ∧ openDMono33EvenLowerPts.length = 46 :=
  ⟨checkDMonoLowerCert_sound 33 0 openDMono33EvenLowerPts rfl, rfl⟩

/-- OPEN FRONTIER: certified bracket 46 <= D_even(33) <= 51. -/
def openDMono33EvenUpperLines : List DualLine :=
  [⟨0, 0, 48⟩, ⟨0, 1, 40⟩, ⟨0, 2, 33⟩, ⟨0, 3, 27⟩, ⟨0, 4, 21⟩, ⟨0, 5, 16⟩, ⟨0, 6, 12⟩, ⟨0, 7, 8⟩, ⟨0, 8, 5⟩, ⟨0, 9, 3⟩, ⟨0, 10, 1⟩, ⟨0, 22, 1⟩, ⟨0, 23, 3⟩, ⟨0, 24, 5⟩, ⟨0, 25, 8⟩, ⟨0, 26, 12⟩, ⟨0, 27, 16⟩, ⟨0, 28, 21⟩, ⟨0, 29, 27⟩, ⟨0, 30, 33⟩, ⟨0, 31, 40⟩, ⟨0, 32, 48⟩, ⟨2, (-24 : Int), 11⟩, ⟨2, (-22 : Int), 21⟩, ⟨2, (-20 : Int), 30⟩, ⟨2, (-18 : Int), 37⟩, ⟨2, (-16 : Int), 43⟩, ⟨2, (-14 : Int), 49⟩, ⟨2, (-12 : Int), 55⟩, ⟨2, (-10 : Int), 61⟩, ⟨2, (-8 : Int), 67⟩, ⟨2, (-6 : Int), 72⟩, ⟨2, (-4 : Int), 75⟩, ⟨2, (-2 : Int), 77⟩, ⟨2, 0, 78⟩, ⟨2, 2, 77⟩, ⟨2, 4, 75⟩, ⟨2, 6, 72⟩, ⟨2, 8, 67⟩, ⟨2, 10, 61⟩, ⟨2, 12, 55⟩, ⟨2, 14, 49⟩, ⟨2, 16, 43⟩, ⟨2, 18, 37⟩, ⟨2, 20, 30⟩, ⟨2, 22, 21⟩, ⟨2, 24, 11⟩, ⟨1, 0, 48⟩, ⟨1, 1, 40⟩, ⟨1, 2, 33⟩, ⟨1, 3, 27⟩, ⟨1, 4, 21⟩, ⟨1, 5, 16⟩, ⟨1, 6, 12⟩, ⟨1, 7, 8⟩, ⟨1, 8, 5⟩, ⟨1, 9, 3⟩, ⟨1, 10, 1⟩, ⟨1, 22, 1⟩, ⟨1, 23, 3⟩, ⟨1, 24, 5⟩, ⟨1, 25, 8⟩, ⟨1, 26, 12⟩, ⟨1, 27, 16⟩, ⟨1, 28, 21⟩, ⟨1, 29, 27⟩, ⟨1, 30, 33⟩, ⟨1, 31, 40⟩, ⟨1, 32, 48⟩, ⟨3, 8, 11⟩, ⟨3, 10, 21⟩, ⟨3, 12, 30⟩, ⟨3, 14, 37⟩, ⟨3, 16, 43⟩, ⟨3, 18, 49⟩, ⟨3, 20, 55⟩, ⟨3, 22, 61⟩, ⟨3, 24, 67⟩, ⟨3, 26, 72⟩, ⟨3, 28, 75⟩, ⟨3, 30, 77⟩, ⟨3, 32, 78⟩, ⟨3, 34, 77⟩, ⟨3, 36, 75⟩, ⟨3, 38, 72⟩, ⟨3, 40, 67⟩, ⟨3, 42, 61⟩, ⟨3, 44, 55⟩, ⟨3, 46, 49⟩, ⟨3, 48, 43⟩, ⟨3, 50, 37⟩, ⟨3, 52, 30⟩, ⟨3, 54, 21⟩, ⟨3, 56, 11⟩]

theorem open_dmono33_even_upper_le_51 : ∀ pts : List GridPt, ValidDMonoSet 33 0 pts → pts.length ≤ 51 :=
  checkDMonoUpperCert_sound 33 0 131 openDMono33EvenUpperLines rfl

/-- OPEN FRONTIER: certified bracket 48 <= D_odd(33) <= 52. -/
def openDMono33OddLowerPts : List GridPt :=
  [(0, 11), (0, 19), (1, 16), (1, 24), (2, 25), (2, 27), (3, 4), (3, 12), (4, 15), (4, 29), (5, 2), (5, 6), (6, 23), (6, 27), (7, 2), (8, 1), (9, 6), (9, 18), (11, 32), (12, 29), (13, 0), (14, 9), (15, 28), (16, 1), (16, 31), (17, 4), (18, 23), (19, 32), (20, 3), (21, 0), (23, 14), (23, 26), (24, 31), (25, 30), (26, 5), (26, 9), (27, 26), (27, 30), (28, 3), (28, 17), (29, 20), (29, 28), (30, 5), (30, 7), (31, 8), (31, 16), (32, 13), (32, 21)]

theorem open_dmono33_odd_lower_ge_48 : ValidDMonoSet 33 1 openDMono33OddLowerPts ∧ openDMono33OddLowerPts.length = 48 :=
  ⟨checkDMonoLowerCert_sound 33 1 openDMono33OddLowerPts rfl, rfl⟩

/-- OPEN FRONTIER: certified bracket 48 <= D_odd(33) <= 52. -/
def openDMono33OddUpperLines : List DualLine :=
  [⟨0, 0, 5⟩, ⟨0, 1, 4⟩, ⟨0, 2, 3⟩, ⟨0, 3, 3⟩, ⟨0, 4, 2⟩, ⟨0, 5, 2⟩, ⟨0, 6, 1⟩, ⟨0, 7, 1⟩, ⟨0, 25, 1⟩, ⟨0, 26, 1⟩, ⟨0, 27, 2⟩, ⟨0, 28, 2⟩, ⟨0, 29, 3⟩, ⟨0, 30, 3⟩, ⟨0, 31, 4⟩, ⟨0, 32, 5⟩, ⟨2, (-25 : Int), 1⟩, ⟨2, (-23 : Int), 2⟩, ⟨2, (-21 : Int), 3⟩, ⟨2, (-19 : Int), 4⟩, ⟨2, (-17 : Int), 5⟩, ⟨2, (-15 : Int), 6⟩, ⟨2, (-13 : Int), 6⟩, ⟨2, (-11 : Int), 7⟩, ⟨2, (-9 : Int), 8⟩, ⟨2, (-7 : Int), 9⟩, ⟨2, (-5 : Int), 9⟩, ⟨2, (-3 : Int), 9⟩, ⟨2, (-1 : Int), 9⟩, ⟨2, 1, 9⟩, ⟨2, 3, 9⟩, ⟨2, 5, 9⟩, ⟨2, 7, 9⟩, ⟨2, 9, 8⟩, ⟨2, 11, 7⟩, ⟨2, 13, 6⟩, ⟨2, 15, 6⟩, ⟨2, 17, 5⟩, ⟨2, 19, 4⟩, ⟨2, 21, 3⟩, ⟨2, 23, 2⟩, ⟨2, 25, 1⟩, ⟨1, 0, 5⟩, ⟨1, 1, 4⟩, ⟨1, 2, 3⟩, ⟨1, 3, 3⟩, ⟨1, 4, 2⟩, ⟨1, 5, 2⟩, ⟨1, 6, 1⟩, ⟨1, 7, 1⟩, ⟨1, 25, 1⟩, ⟨1, 26, 1⟩, ⟨1, 27, 2⟩, ⟨1, 28, 2⟩, ⟨1, 29, 3⟩, ⟨1, 30, 3⟩, ⟨1, 31, 4⟩, ⟨1, 32, 5⟩, ⟨3, 7, 1⟩, ⟨3, 9, 2⟩, ⟨3, 11, 3⟩, ⟨3, 13, 4⟩, ⟨3, 15, 5⟩, ⟨3, 17, 6⟩, ⟨3, 19, 6⟩, ⟨3, 21, 7⟩, ⟨3, 23, 8⟩, ⟨3, 25, 9⟩, ⟨3, 27, 9⟩, ⟨3, 29, 9⟩, ⟨3, 31, 9⟩, ⟨3, 33, 9⟩, ⟨3, 35, 9⟩, ⟨3, 37, 9⟩, ⟨3, 39, 9⟩, ⟨3, 41, 8⟩, ⟨3, 43, 7⟩, ⟨3, 45, 6⟩, ⟨3, 47, 6⟩, ⟨3, 49, 5⟩, ⟨3, 51, 4⟩, ⟨3, 53, 3⟩, ⟨3, 55, 2⟩, ⟨3, 57, 1⟩]

theorem open_dmono33_odd_upper_le_52 : ∀ pts : List GridPt, ValidDMonoSet 33 1 pts → pts.length ≤ 52 :=
  checkDMonoUpperCert_sound 33 1 15 openDMono33OddUpperLines rfl

/-- OPEN FRONTIER: certified bracket 48 <= D_mono(34) <= 53 (even=odd by reflection). -/
def openDMono34EvenLowerPts : List GridPt :=
  [(0, 14), (1, 15), (1, 21), (2, 8), (2, 10), (3, 27), (3, 31), (4, 20), (4, 28), (5, 1), (5, 3), (6, 4), (6, 24), (7, 11), (7, 15), (9, 31), (10, 4), (10, 28), (13, 3), (13, 33), (14, 24), (14, 26), (15, 27), (16, 32), (17, 1), (18, 6), (19, 7), (19, 9), (20, 0), (20, 30), (23, 5), (23, 29), (24, 2), (26, 18), (26, 22), (27, 9), (27, 29), (28, 30), (28, 32), (29, 5), (29, 13), (30, 2), (30, 6), (31, 23), (31, 25), (32, 12), (32, 18), (33, 19)]

theorem open_dmono34_even_lower_ge_48 : ValidDMonoSet 34 0 openDMono34EvenLowerPts ∧ openDMono34EvenLowerPts.length = 48 :=
  ⟨checkDMonoLowerCert_sound 34 0 openDMono34EvenLowerPts rfl, rfl⟩

/-- OPEN FRONTIER: certified bracket 48 <= D_mono(34) <= 53 (even=odd by reflection). -/
def openDMono34EvenUpperLines : List DualLine :=
  [⟨0, 0, 12⟩, ⟨0, 1, 10⟩, ⟨0, 2, 8⟩, ⟨0, 3, 7⟩, ⟨0, 4, 5⟩, ⟨0, 5, 4⟩, ⟨0, 6, 3⟩, ⟨0, 7, 2⟩, ⟨0, 8, 1⟩, ⟨0, 9, 1⟩, ⟨0, 24, 1⟩, ⟨0, 25, 1⟩, ⟨0, 26, 2⟩, ⟨0, 27, 3⟩, ⟨0, 28, 4⟩, ⟨0, 29, 5⟩, ⟨0, 30, 7⟩, ⟨0, 31, 8⟩, ⟨0, 32, 10⟩, ⟨0, 33, 12⟩, ⟨2, (-24 : Int), 3⟩, ⟨2, (-22 : Int), 5⟩, ⟨2, (-20 : Int), 7⟩, ⟨2, (-18 : Int), 9⟩, ⟨2, (-16 : Int), 10⟩, ⟨2, (-14 : Int), 12⟩, ⟨2, (-12 : Int), 13⟩, ⟨2, (-10 : Int), 15⟩, ⟨2, (-8 : Int), 16⟩, ⟨2, (-6 : Int), 18⟩, ⟨2, (-4 : Int), 18⟩, ⟨2, (-2 : Int), 19⟩, ⟨2, 0, 19⟩, ⟨2, 2, 19⟩, ⟨2, 4, 18⟩, ⟨2, 6, 18⟩, ⟨2, 8, 16⟩, ⟨2, 10, 15⟩, ⟨2, 12, 13⟩, ⟨2, 14, 12⟩, ⟨2, 16, 10⟩, ⟨2, 18, 9⟩, ⟨2, 20, 7⟩, ⟨2, 22, 5⟩, ⟨2, 24, 3⟩, ⟨1, 0, 12⟩, ⟨1, 1, 10⟩, ⟨1, 2, 8⟩, ⟨1, 3, 7⟩, ⟨1, 4, 5⟩, ⟨1, 5, 4⟩, ⟨1, 6, 3⟩, ⟨1, 7, 2⟩, ⟨1, 8, 1⟩, ⟨1, 9, 1⟩, ⟨1, 24, 1⟩, ⟨1, 25, 1⟩, ⟨1, 26, 2⟩, ⟨1, 27, 3⟩, ⟨1, 28, 4⟩, ⟨1, 29, 5⟩, ⟨1, 30, 7⟩, ⟨1, 31, 8⟩, ⟨1, 32, 10⟩, ⟨1, 33, 12⟩, ⟨3, 8, 3⟩, ⟨3, 10, 5⟩, ⟨3, 12, 8⟩, ⟨3, 14, 9⟩, ⟨3, 16, 11⟩, ⟨3, 18, 12⟩, ⟨3, 20, 14⟩, ⟨3, 22, 15⟩, ⟨3, 24, 17⟩, ⟨3, 26, 18⟩, ⟨3, 28, 19⟩, ⟨3, 30, 20⟩, ⟨3, 32, 20⟩, ⟨3, 34, 20⟩, ⟨3, 36, 20⟩, ⟨3, 38, 19⟩, ⟨3, 40, 18⟩, ⟨3, 42, 17⟩, ⟨3, 44, 15⟩, ⟨3, 46, 14⟩, ⟨3, 48, 12⟩, ⟨3, 50, 11⟩, ⟨3, 52, 9⟩, ⟨3, 54, 8⟩, ⟨3, 56, 5⟩, ⟨3, 58, 3⟩]

theorem open_dmono34_even_upper_le_53 : ∀ pts : List GridPt, ValidDMonoSet 34 0 pts → pts.length ≤ 53 :=
  checkDMonoUpperCert_sound 34 0 32 openDMono34EvenUpperLines rfl

/-- OPEN FRONTIER: certified bracket 50 <= D_even(35) <= 55. -/
def openDMono35EvenLowerPts : List GridPt :=
  [(0, 4), (0, 24), (1, 9), (1, 29), (2, 18), (3, 11), (3, 33), (4, 6), (4, 26), (5, 3), (5, 15), (6, 22), (6, 26), (7, 7), (7, 11), (8, 32), (8, 34), (9, 3), (10, 24), (11, 1), (12, 6), (12, 34), (14, 2), (15, 27), (16, 30), (18, 4), (19, 7), (20, 32), (22, 0), (22, 28), (23, 33), (24, 10), (25, 31), (26, 0), (26, 2), (27, 23), (27, 27), (28, 8), (28, 12), (29, 19), (29, 31), (30, 8), (30, 28), (31, 1), (31, 23), (32, 16), (33, 5), (33, 25), (34, 10), (34, 30)]

theorem open_dmono35_even_lower_ge_50 : ValidDMonoSet 35 0 openDMono35EvenLowerPts ∧ openDMono35EvenLowerPts.length = 50 :=
  ⟨checkDMonoLowerCert_sound 35 0 openDMono35EvenLowerPts rfl, rfl⟩

/-- OPEN FRONTIER: certified bracket 50 <= D_even(35) <= 55. -/
def openDMono35EvenUpperLines : List DualLine :=
  [⟨0, 0, 7⟩, ⟨0, 1, 6⟩, ⟨0, 2, 5⟩, ⟨0, 3, 4⟩, ⟨0, 4, 4⟩, ⟨0, 5, 3⟩, ⟨0, 6, 2⟩, ⟨0, 7, 2⟩, ⟨0, 8, 1⟩, ⟨0, 9, 1⟩, ⟨0, 25, 1⟩, ⟨0, 26, 1⟩, ⟨0, 27, 2⟩, ⟨0, 28, 2⟩, ⟨0, 29, 3⟩, ⟨0, 30, 4⟩, ⟨0, 31, 4⟩, ⟨0, 32, 5⟩, ⟨0, 33, 6⟩, ⟨0, 34, 7⟩, ⟨2, (-26 : Int), 1⟩, ⟨2, (-24 : Int), 3⟩, ⟨2, (-22 : Int), 4⟩, ⟨2, (-20 : Int), 5⟩, ⟨2, (-18 : Int), 6⟩, ⟨2, (-16 : Int), 7⟩, ⟨2, (-14 : Int), 8⟩, ⟨2, (-12 : Int), 9⟩, ⟨2, (-10 : Int), 10⟩, ⟨2, (-8 : Int), 11⟩, ⟨2, (-6 : Int), 12⟩, ⟨2, (-4 : Int), 12⟩, ⟨2, (-2 : Int), 12⟩, ⟨2, 0, 12⟩, ⟨2, 2, 12⟩, ⟨2, 4, 12⟩, ⟨2, 6, 12⟩, ⟨2, 8, 11⟩, ⟨2, 10, 10⟩, ⟨2, 12, 9⟩, ⟨2, 14, 8⟩, ⟨2, 16, 7⟩, ⟨2, 18, 6⟩, ⟨2, 20, 5⟩, ⟨2, 22, 4⟩, ⟨2, 24, 3⟩, ⟨2, 26, 1⟩, ⟨1, 0, 7⟩, ⟨1, 1, 6⟩, ⟨1, 2, 5⟩, ⟨1, 3, 4⟩, ⟨1, 4, 3⟩, ⟨1, 5, 3⟩, ⟨1, 6, 2⟩, ⟨1, 7, 1⟩, ⟨1, 8, 1⟩, ⟨1, 26, 1⟩, ⟨1, 27, 1⟩, ⟨1, 28, 2⟩, ⟨1, 29, 3⟩, ⟨1, 30, 3⟩, ⟨1, 31, 4⟩, ⟨1, 32, 5⟩, ⟨1, 33, 6⟩, ⟨1, 34, 7⟩, ⟨3, 8, 1⟩, ⟨3, 10, 3⟩, ⟨3, 12, 4⟩, ⟨3, 14, 5⟩, ⟨3, 16, 6⟩, ⟨3, 18, 7⟩, ⟨3, 20, 8⟩, ⟨3, 22, 9⟩, ⟨3, 24, 10⟩, ⟨3, 26, 11⟩, ⟨3, 28, 12⟩, ⟨3, 30, 12⟩, ⟨3, 32, 12⟩, ⟨3, 34, 12⟩, ⟨3, 36, 12⟩, ⟨3, 38, 12⟩, ⟨3, 40, 12⟩, ⟨3, 42, 11⟩, ⟨3, 44, 10⟩, ⟨3, 46, 9⟩, ⟨3, 48, 8⟩, ⟨3, 50, 7⟩, ⟨3, 52, 6⟩, ⟨3, 54, 5⟩, ⟨3, 56, 4⟩, ⟨3, 58, 3⟩, ⟨3, 60, 1⟩]

theorem open_dmono35_even_upper_le_55 : ∀ pts : List GridPt, ValidDMonoSet 35 0 pts → pts.length ≤ 55 :=
  checkDMonoUpperCert_sound 35 0 20 openDMono35EvenUpperLines rfl

/-- OPEN FRONTIER: certified bracket 48 <= D_odd(35) <= 55. -/
def openDMono35OddLowerPts : List GridPt :=
  [(0, 19), (0, 25), (1, 8), (1, 28), (2, 13), (2, 29), (3, 20), (3, 32), (4, 3), (4, 9), (5, 0), (5, 6), (6, 27), (7, 20), (7, 30), (9, 12), (10, 19), (10, 33), (11, 0), (11, 30), (12, 3), (15, 2), (15, 8), (16, 1), (18, 33), (19, 26), (19, 32), (22, 31), (23, 4), (23, 34), (24, 1), (24, 15), (25, 22), (27, 4), (27, 14), (28, 7), (29, 28), (29, 34), (30, 25), (30, 31), (31, 2), (31, 14), (32, 5), (32, 21), (33, 6), (33, 26), (34, 9), (34, 15)]

theorem open_dmono35_odd_lower_ge_48 : ValidDMonoSet 35 1 openDMono35OddLowerPts ∧ openDMono35OddLowerPts.length = 48 :=
  ⟨checkDMonoLowerCert_sound 35 1 openDMono35OddLowerPts rfl, rfl⟩

/-- OPEN FRONTIER: certified bracket 48 <= D_odd(35) <= 55. -/
def openDMono35OddUpperLines : List DualLine :=
  [⟨0, 0, 8⟩, ⟨0, 1, 7⟩, ⟨0, 2, 6⟩, ⟨0, 3, 5⟩, ⟨0, 4, 4⟩, ⟨0, 5, 3⟩, ⟨0, 6, 2⟩, ⟨0, 7, 2⟩, ⟨0, 8, 1⟩, ⟨0, 9, 1⟩, ⟨0, 25, 1⟩, ⟨0, 26, 1⟩, ⟨0, 27, 2⟩, ⟨0, 28, 2⟩, ⟨0, 29, 3⟩, ⟨0, 30, 4⟩, ⟨0, 31, 5⟩, ⟨0, 32, 6⟩, ⟨0, 33, 7⟩, ⟨0, 34, 8⟩, ⟨2, (-25 : Int), 1⟩, ⟨2, (-23 : Int), 3⟩, ⟨2, (-21 : Int), 4⟩, ⟨2, (-19 : Int), 5⟩, ⟨2, (-17 : Int), 6⟩, ⟨2, (-15 : Int), 7⟩, ⟨2, (-13 : Int), 8⟩, ⟨2, (-11 : Int), 9⟩, ⟨2, (-9 : Int), 10⟩, ⟨2, (-7 : Int), 11⟩, ⟨2, (-5 : Int), 12⟩, ⟨2, (-3 : Int), 12⟩, ⟨2, (-1 : Int), 12⟩, ⟨2, 1, 12⟩, ⟨2, 3, 12⟩, ⟨2, 5, 12⟩, ⟨2, 7, 11⟩, ⟨2, 9, 10⟩, ⟨2, 11, 9⟩, ⟨2, 13, 8⟩, ⟨2, 15, 7⟩, ⟨2, 17, 6⟩, ⟨2, 19, 5⟩, ⟨2, 21, 4⟩, ⟨2, 23, 3⟩, ⟨2, 25, 1⟩, ⟨1, 0, 8⟩, ⟨1, 1, 7⟩, ⟨1, 2, 6⟩, ⟨1, 3, 5⟩, ⟨1, 4, 4⟩, ⟨1, 5, 3⟩, ⟨1, 6, 2⟩, ⟨1, 7, 2⟩, ⟨1, 8, 1⟩, ⟨1, 9, 1⟩, ⟨1, 25, 1⟩, ⟨1, 26, 1⟩, ⟨1, 27, 2⟩, ⟨1, 28, 2⟩, ⟨1, 29, 3⟩, ⟨1, 30, 4⟩, ⟨1, 31, 5⟩, ⟨1, 32, 6⟩, ⟨1, 33, 7⟩, ⟨1, 34, 8⟩, ⟨3, 9, 1⟩, ⟨3, 11, 3⟩, ⟨3, 13, 4⟩, ⟨3, 15, 5⟩, ⟨3, 17, 6⟩, ⟨3, 19, 7⟩, ⟨3, 21, 8⟩, ⟨3, 23, 9⟩, ⟨3, 25, 10⟩, ⟨3, 27, 11⟩, ⟨3, 29, 12⟩, ⟨3, 31, 12⟩, ⟨3, 33, 12⟩, ⟨3, 35, 12⟩, ⟨3, 37, 12⟩, ⟨3, 39, 12⟩, ⟨3, 41, 11⟩, ⟨3, 43, 10⟩, ⟨3, 45, 9⟩, ⟨3, 47, 8⟩, ⟨3, 49, 7⟩, ⟨3, 51, 6⟩, ⟨3, 53, 5⟩, ⟨3, 55, 4⟩, ⟨3, 57, 3⟩, ⟨3, 59, 1⟩]

theorem open_dmono35_odd_upper_le_55 : ∀ pts : List GridPt, ValidDMonoSet 35 1 pts → pts.length ≤ 55 :=
  checkDMonoUpperCert_sound 35 1 20 openDMono35OddUpperLines rfl

/-- OPEN FRONTIER: certified bracket 52 <= D_mono(36) <= 56 (even=odd by reflection). -/
def openDMono36EvenLowerPts : List GridPt :=
  [(0, 14), (0, 18), (1, 19), (1, 25), (2, 8), (2, 12), (3, 23), (3, 31), (4, 28), (5, 5), (5, 7), (6, 2), (6, 26), (7, 33), (8, 4), (8, 34), (9, 11), (10, 20), (10, 32), (13, 35), (14, 20), (15, 1), (15, 3), (16, 0), (16, 8), (17, 5), (18, 30), (19, 27), (19, 35), (20, 32), (20, 34), (21, 15), (22, 0), (25, 3), (25, 15), (26, 24), (27, 1), (27, 31), (28, 2), (29, 9), (29, 33), (30, 28), (30, 30), (31, 7), (32, 4), (32, 12), (33, 23), (33, 27), (34, 10), (34, 16), (35, 17), (35, 21)]

theorem open_dmono36_even_lower_ge_52 : ValidDMonoSet 36 0 openDMono36EvenLowerPts ∧ openDMono36EvenLowerPts.length = 52 :=
  ⟨checkDMonoLowerCert_sound 36 0 openDMono36EvenLowerPts rfl, rfl⟩

/-- OPEN FRONTIER: certified bracket 52 <= D_mono(36) <= 56 (even=odd by reflection). -/
def openDMono36EvenUpperLines : List DualLine :=
  [⟨0, 0, 16⟩, ⟨0, 1, 14⟩, ⟨0, 2, 12⟩, ⟨0, 3, 10⟩, ⟨0, 4, 8⟩, ⟨0, 5, 7⟩, ⟨0, 6, 5⟩, ⟨0, 7, 4⟩, ⟨0, 8, 3⟩, ⟨0, 9, 2⟩, ⟨0, 10, 1⟩, ⟨0, 11, 1⟩, ⟨0, 24, 1⟩, ⟨0, 25, 1⟩, ⟨0, 26, 2⟩, ⟨0, 27, 3⟩, ⟨0, 28, 4⟩, ⟨0, 29, 5⟩, ⟨0, 30, 7⟩, ⟨0, 31, 8⟩, ⟨0, 32, 10⟩, ⟨0, 33, 12⟩, ⟨0, 34, 14⟩, ⟨0, 35, 16⟩, ⟨2, (-26 : Int), 3⟩, ⟨2, (-24 : Int), 6⟩, ⟨2, (-22 : Int), 9⟩, ⟨2, (-20 : Int), 11⟩, ⟨2, (-18 : Int), 13⟩, ⟨2, (-16 : Int), 15⟩, ⟨2, (-14 : Int), 17⟩, ⟨2, (-12 : Int), 19⟩, ⟨2, (-10 : Int), 21⟩, ⟨2, (-8 : Int), 23⟩, ⟨2, (-6 : Int), 24⟩, ⟨2, (-4 : Int), 25⟩, ⟨2, (-2 : Int), 25⟩, ⟨2, 0, 26⟩, ⟨2, 2, 25⟩, ⟨2, 4, 25⟩, ⟨2, 6, 24⟩, ⟨2, 8, 23⟩, ⟨2, 10, 21⟩, ⟨2, 12, 19⟩, ⟨2, 14, 17⟩, ⟨2, 16, 15⟩, ⟨2, 18, 13⟩, ⟨2, 20, 11⟩, ⟨2, 22, 9⟩, ⟨2, 24, 6⟩, ⟨2, 26, 3⟩, ⟨1, 0, 16⟩, ⟨1, 1, 14⟩, ⟨1, 2, 12⟩, ⟨1, 3, 10⟩, ⟨1, 4, 8⟩, ⟨1, 5, 7⟩, ⟨1, 6, 5⟩, ⟨1, 7, 4⟩, ⟨1, 8, 3⟩, ⟨1, 9, 2⟩, ⟨1, 10, 1⟩, ⟨1, 11, 1⟩, ⟨1, 24, 1⟩, ⟨1, 25, 1⟩, ⟨1, 26, 2⟩, ⟨1, 27, 3⟩, ⟨1, 28, 4⟩, ⟨1, 29, 5⟩, ⟨1, 30, 7⟩, ⟨1, 31, 8⟩, ⟨1, 32, 10⟩, ⟨1, 33, 12⟩, ⟨1, 34, 14⟩, ⟨1, 35, 16⟩, ⟨3, 8, 3⟩, ⟨3, 10, 7⟩, ⟨3, 12, 10⟩, ⟨3, 14, 12⟩, ⟨3, 16, 14⟩, ⟨3, 18, 16⟩, ⟨3, 20, 18⟩, ⟨3, 22, 20⟩, ⟨3, 24, 22⟩, ⟨3, 26, 24⟩, ⟨3, 28, 25⟩, ⟨3, 30, 26⟩, ⟨3, 32, 27⟩, ⟨3, 34, 27⟩, ⟨3, 36, 27⟩, ⟨3, 38, 27⟩, ⟨3, 40, 26⟩, ⟨3, 42, 25⟩, ⟨3, 44, 24⟩, ⟨3, 46, 22⟩, ⟨3, 48, 20⟩, ⟨3, 50, 18⟩, ⟨3, 52, 16⟩, ⟨3, 54, 14⟩, ⟨3, 56, 12⟩, ⟨3, 58, 10⟩, ⟨3, 60, 7⟩, ⟨3, 62, 3⟩]

theorem open_dmono36_even_upper_le_56 : ∀ pts : List GridPt, ValidDMonoSet 36 0 pts → pts.length ≤ 56 :=
  checkDMonoUpperCert_sound 36 0 45 openDMono36EvenUpperLines rfl
end Phase2DiscoveryCertificates

end VLMath
