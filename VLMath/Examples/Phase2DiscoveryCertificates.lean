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
  [⟨0, 0, 179⟩, ⟨0, 1, 145⟩, ⟨0, 2, 114⟩, ⟨0, 3, 87⟩, ⟨0, 4, 63⟩, ⟨0, 5, 43⟩, ⟨0, 6, 27⟩, ⟨0, 7, 14⟩, ⟨0, 8, 5⟩, ⟨0, 17, 5⟩, ⟨0, 18, 14⟩, ⟨0, 19, 27⟩, ⟨0, 20, 43⟩, ⟨0, 21, 63⟩, ⟨0, 22, 87⟩, ⟨0, 23, 114⟩, ⟨0, 24, 145⟩, ⟨0, 25, 179⟩, ⟨2, (-18 : Int), 51⟩, ⟨2, (-16 : Int), 94⟩, ⟨2, (-14 : Int), 130⟩, ⟨2, (-12 : Int), 159⟩, ⟨2, (-10 : Int), 187⟩, ⟨2, (-8 : Int), 214⟩, ⟨2, (-6 : Int), 239⟩, ⟨2, (-4 : Int), 257⟩, ⟨2, (-2 : Int), 268⟩, ⟨2, 0, 272⟩, ⟨2, 2, 268⟩, ⟨2, 4, 257⟩, ⟨2, 6, 239⟩, ⟨2, 8, 214⟩, ⟨2, 10, 187⟩, ⟨2, 12, 159⟩, ⟨2, 14, 130⟩, ⟨2, 16, 94⟩, ⟨2, 18, 51⟩, ⟨1, 0, 179⟩, ⟨1, 1, 145⟩, ⟨1, 2, 114⟩, ⟨1, 3, 87⟩, ⟨1, 4, 63⟩, ⟨1, 5, 43⟩, ⟨1, 6, 27⟩, ⟨1, 7, 14⟩, ⟨1, 8, 5⟩, ⟨1, 17, 5⟩, ⟨1, 18, 14⟩, ⟨1, 19, 27⟩, ⟨1, 20, 43⟩, ⟨1, 21, 63⟩, ⟨1, 22, 87⟩, ⟨1, 23, 114⟩, ⟨1, 24, 145⟩, ⟨1, 25, 179⟩, ⟨3, 6, 54⟩, ⟨3, 8, 101⟩, ⟨3, 10, 141⟩, ⟨3, 12, 174⟩, ⟨3, 14, 199⟩, ⟨3, 16, 226⟩, ⟨3, 18, 255⟩, ⟨3, 20, 277⟩, ⟨3, 22, 292⟩, ⟨3, 24, 299⟩, ⟨3, 26, 299⟩, ⟨3, 28, 292⟩, ⟨3, 30, 277⟩, ⟨3, 32, 255⟩, ⟨3, 34, 226⟩, ⟨3, 36, 199⟩, ⟨3, 38, 174⟩, ⟨3, 40, 141⟩, ⟨3, 42, 101⟩, ⟨3, 44, 54⟩]

theorem stage0_dmono26_even_upper_le_40 : ∀ pts : List GridPt, ValidDMonoSet 26 0 pts → pts.length ≤ 40 :=
  checkDMonoUpperCert_sound 26 0 499 stage0DMono26EvenUpperLines rfl

/-- OPEN FRONTIER: certified bracket 46 <= D_mono(32) <= 50 (even=odd by reflection). -/
def openDMono32EvenLowerPts : List GridPt :=
  [(0, 14), (0, 20), (1, 9), (1, 27), (2, 6), (2, 12), (3, 1), (3, 7), (4, 20), (4, 28), (5, 13), (5, 23), (7, 1), (7, 5), (8, 28), (9, 23), (9, 31), (11, 29), (12, 0), (13, 7), (13, 13), (14, 2), (14, 4), (17, 27), (17, 29), (18, 18), (18, 24), (19, 31), (20, 2), (22, 0), (22, 8), (23, 3), (24, 26), (24, 30), (26, 8), (26, 18), (27, 3), (27, 11), (28, 24), (28, 30), (29, 19), (29, 25), (30, 4), (30, 22), (31, 11), (31, 17)]

theorem open_dmono32_even_lower_ge_46 : ValidDMonoSet 32 0 openDMono32EvenLowerPts ∧ openDMono32EvenLowerPts.length = 46 :=
  ⟨checkDMonoLowerCert_sound 32 0 openDMono32EvenLowerPts rfl, rfl⟩

/-- OPEN FRONTIER: certified bracket 46 <= D_mono(32) <= 50 (even=odd by reflection). -/
def openDMono32EvenUpperLines : List DualLine :=
  [⟨0, 0, 35⟩, ⟨0, 1, 29⟩, ⟨0, 2, 24⟩, ⟨0, 3, 20⟩, ⟨0, 4, 15⟩, ⟨0, 5, 12⟩, ⟨0, 6, 9⟩, ⟨0, 7, 6⟩, ⟨0, 8, 4⟩, ⟨0, 9, 2⟩, ⟨0, 10, 1⟩, ⟨0, 21, 1⟩, ⟨0, 22, 2⟩, ⟨0, 23, 4⟩, ⟨0, 24, 6⟩, ⟨0, 25, 9⟩, ⟨0, 26, 12⟩, ⟨0, 27, 15⟩, ⟨0, 28, 20⟩, ⟨0, 29, 24⟩, ⟨0, 30, 29⟩, ⟨0, 31, 35⟩, ⟨2, (-24 : Int), 9⟩, ⟨2, (-22 : Int), 17⟩, ⟨2, (-20 : Int), 24⟩, ⟨2, (-18 : Int), 29⟩, ⟨2, (-16 : Int), 34⟩, ⟨2, (-14 : Int), 39⟩, ⟨2, (-12 : Int), 44⟩, ⟨2, (-10 : Int), 48⟩, ⟨2, (-8 : Int), 53⟩, ⟨2, (-6 : Int), 56⟩, ⟨2, (-4 : Int), 59⟩, ⟨2, (-2 : Int), 60⟩, ⟨2, 0, 61⟩, ⟨2, 2, 60⟩, ⟨2, 4, 59⟩, ⟨2, 6, 56⟩, ⟨2, 8, 53⟩, ⟨2, 10, 48⟩, ⟨2, 12, 44⟩, ⟨2, 14, 39⟩, ⟨2, 16, 34⟩, ⟨2, 18, 29⟩, ⟨2, 20, 24⟩, ⟨2, 22, 17⟩, ⟨2, 24, 9⟩, ⟨1, 0, 35⟩, ⟨1, 1, 29⟩, ⟨1, 2, 24⟩, ⟨1, 3, 20⟩, ⟨1, 4, 15⟩, ⟨1, 5, 12⟩, ⟨1, 6, 9⟩, ⟨1, 7, 6⟩, ⟨1, 8, 4⟩, ⟨1, 9, 2⟩, ⟨1, 10, 1⟩, ⟨1, 21, 1⟩, ⟨1, 22, 2⟩, ⟨1, 23, 4⟩, ⟨1, 24, 6⟩, ⟨1, 25, 9⟩, ⟨1, 26, 12⟩, ⟨1, 27, 15⟩, ⟨1, 28, 20⟩, ⟨1, 29, 24⟩, ⟨1, 30, 29⟩, ⟨1, 31, 35⟩, ⟨3, 8, 8⟩, ⟨3, 10, 16⟩, ⟨3, 12, 22⟩, ⟨3, 14, 28⟩, ⟨3, 16, 32⟩, ⟨3, 18, 37⟩, ⟨3, 20, 41⟩, ⟨3, 22, 46⟩, ⟨3, 24, 50⟩, ⟨3, 26, 53⟩, ⟨3, 28, 55⟩, ⟨3, 30, 56⟩, ⟨3, 32, 56⟩, ⟨3, 34, 55⟩, ⟨3, 36, 53⟩, ⟨3, 38, 50⟩, ⟨3, 40, 46⟩, ⟨3, 42, 41⟩, ⟨3, 44, 37⟩, ⟨3, 46, 32⟩, ⟨3, 48, 28⟩, ⟨3, 50, 22⟩, ⟨3, 52, 16⟩, ⟨3, 54, 8⟩]

theorem open_dmono32_even_upper_le_50 : ∀ pts : List GridPt, ValidDMonoSet 32 0 pts → pts.length ≤ 50 :=
  checkDMonoUpperCert_sound 32 0 99 openDMono32EvenUpperLines rfl

/-- OPEN FRONTIER: certified bracket 46 <= D_even(33) <= 51. -/
def openDMono33EvenLowerPts : List GridPt :=
  [(0, 12), (0, 18), (1, 23), (1, 29), (2, 6), (2, 24), (3, 5), (3, 11), (4, 28), (5, 31), (6, 18), (6, 22), (7, 7), (8, 2), (8, 12), (9, 29), (10, 0), (10, 24), (11, 1), (11, 5), (12, 30), (14, 28), (16, 0), (16, 32), (18, 4), (20, 2), (21, 27), (21, 31), (22, 8), (22, 32), (23, 3), (24, 20), (24, 30), (25, 25), (26, 10), (26, 14), (27, 1), (28, 4), (29, 21), (29, 27), (30, 8), (30, 26), (31, 3), (31, 9), (32, 14), (32, 20)]

theorem open_dmono33_even_lower_ge_46 : ValidDMonoSet 33 0 openDMono33EvenLowerPts ∧ openDMono33EvenLowerPts.length = 46 :=
  ⟨checkDMonoLowerCert_sound 33 0 openDMono33EvenLowerPts rfl, rfl⟩

/-- OPEN FRONTIER: certified bracket 46 <= D_even(33) <= 51. -/
def openDMono33EvenUpperLines : List DualLine :=
  [⟨0, 0, 1812⟩, ⟨0, 1, 1515⟩, ⟨0, 2, 1245⟩, ⟨0, 3, 1014⟩, ⟨0, 4, 784⟩, ⟨0, 5, 593⟩, ⟨0, 6, 428⟩, ⟨0, 7, 290⟩, ⟨0, 8, 178⟩, ⟨0, 9, 92⟩, ⟨0, 10, 33⟩, ⟨0, 22, 33⟩, ⟨0, 23, 92⟩, ⟨0, 24, 178⟩, ⟨0, 25, 290⟩, ⟨0, 26, 428⟩, ⟨0, 27, 593⟩, ⟨0, 28, 784⟩, ⟨0, 29, 1014⟩, ⟨0, 30, 1245⟩, ⟨0, 31, 1515⟩, ⟨0, 32, 1812⟩, ⟨2, (-24 : Int), 435⟩, ⟨2, (-22 : Int), 817⟩, ⟨2, (-20 : Int), 1146⟩, ⟨2, (-18 : Int), 1423⟩, ⟨2, (-16 : Int), 1647⟩, ⟨2, (-14 : Int), 1877⟩, ⟨2, (-12 : Int), 2108⟩, ⟨2, (-10 : Int), 2339⟩, ⟨2, (-8 : Int), 2576⟩, ⟨2, (-6 : Int), 2760⟩, ⟨2, (-4 : Int), 2892⟩, ⟨2, (-2 : Int), 2971⟩, ⟨2, 0, 2997⟩, ⟨2, 2, 2971⟩, ⟨2, 4, 2892⟩, ⟨2, 6, 2760⟩, ⟨2, 8, 2576⟩, ⟨2, 10, 2339⟩, ⟨2, 12, 2108⟩, ⟨2, 14, 1877⟩, ⟨2, 16, 1647⟩, ⟨2, 18, 1423⟩, ⟨2, 20, 1146⟩, ⟨2, 22, 817⟩, ⟨2, 24, 435⟩, ⟨1, 0, 1812⟩, ⟨1, 1, 1515⟩, ⟨1, 2, 1245⟩, ⟨1, 3, 1014⟩, ⟨1, 4, 784⟩, ⟨1, 5, 593⟩, ⟨1, 6, 428⟩, ⟨1, 7, 290⟩, ⟨1, 8, 178⟩, ⟨1, 9, 92⟩, ⟨1, 10, 33⟩, ⟨1, 22, 33⟩, ⟨1, 23, 92⟩, ⟨1, 24, 178⟩, ⟨1, 25, 290⟩, ⟨1, 26, 428⟩, ⟨1, 27, 593⟩, ⟨1, 28, 784⟩, ⟨1, 29, 1014⟩, ⟨1, 30, 1245⟩, ⟨1, 31, 1515⟩, ⟨1, 32, 1812⟩, ⟨3, 8, 435⟩, ⟨3, 10, 817⟩, ⟨3, 12, 1146⟩, ⟨3, 14, 1423⟩, ⟨3, 16, 1647⟩, ⟨3, 18, 1877⟩, ⟨3, 20, 2108⟩, ⟨3, 22, 2339⟩, ⟨3, 24, 2576⟩, ⟨3, 26, 2760⟩, ⟨3, 28, 2892⟩, ⟨3, 30, 2971⟩, ⟨3, 32, 2997⟩, ⟨3, 34, 2971⟩, ⟨3, 36, 2892⟩, ⟨3, 38, 2760⟩, ⟨3, 40, 2576⟩, ⟨3, 42, 2339⟩, ⟨3, 44, 2108⟩, ⟨3, 46, 1877⟩, ⟨3, 48, 1647⟩, ⟨3, 50, 1423⟩, ⟨3, 52, 1146⟩, ⟨3, 54, 817⟩, ⟨3, 56, 435⟩]

theorem open_dmono33_even_upper_le_51 : ∀ pts : List GridPt, ValidDMonoSet 33 0 pts → pts.length ≤ 51 :=
  checkDMonoUpperCert_sound 33 0 4999 openDMono33EvenUpperLines rfl

/-- OPEN FRONTIER: certified bracket 48 <= D_odd(33) <= 52. -/
def openDMono33OddLowerPts : List GridPt :=
  [(0, 11), (0, 19), (1, 16), (1, 24), (2, 25), (2, 27), (3, 4), (3, 12), (4, 15), (4, 29), (5, 2), (5, 6), (6, 23), (6, 27), (7, 2), (8, 1), (9, 6), (9, 18), (11, 32), (12, 29), (13, 0), (14, 9), (15, 28), (16, 1), (16, 31), (17, 4), (18, 23), (19, 32), (20, 3), (21, 0), (23, 14), (23, 26), (24, 31), (25, 30), (26, 5), (26, 9), (27, 26), (27, 30), (28, 3), (28, 17), (29, 20), (29, 28), (30, 5), (30, 7), (31, 8), (31, 16), (32, 13), (32, 21)]

theorem open_dmono33_odd_lower_ge_48 : ValidDMonoSet 33 1 openDMono33OddLowerPts ∧ openDMono33OddLowerPts.length = 48 :=
  ⟨checkDMonoLowerCert_sound 33 1 openDMono33OddLowerPts rfl, rfl⟩

/-- OPEN FRONTIER: certified bracket 48 <= D_odd(33) <= 52. -/
def openDMono33OddUpperLines : List DualLine :=
  [⟨0, 0, 33⟩, ⟨0, 1, 28⟩, ⟨0, 2, 23⟩, ⟨0, 3, 19⟩, ⟨0, 4, 15⟩, ⟨0, 5, 12⟩, ⟨0, 6, 8⟩, ⟨0, 7, 6⟩, ⟨0, 8, 4⟩, ⟨0, 9, 2⟩, ⟨0, 10, 1⟩, ⟨0, 22, 1⟩, ⟨0, 23, 2⟩, ⟨0, 24, 4⟩, ⟨0, 25, 6⟩, ⟨0, 26, 8⟩, ⟨0, 27, 12⟩, ⟨0, 28, 15⟩, ⟨0, 29, 19⟩, ⟨0, 30, 23⟩, ⟨0, 31, 28⟩, ⟨0, 32, 33⟩, ⟨2, (-25 : Int), 8⟩, ⟨2, (-23 : Int), 16⟩, ⟨2, (-21 : Int), 22⟩, ⟨2, (-19 : Int), 28⟩, ⟨2, (-17 : Int), 33⟩, ⟨2, (-15 : Int), 36⟩, ⟨2, (-13 : Int), 41⟩, ⟨2, (-11 : Int), 45⟩, ⟨2, (-9 : Int), 49⟩, ⟨2, (-7 : Int), 53⟩, ⟨2, (-5 : Int), 55⟩, ⟨2, (-3 : Int), 57⟩, ⟨2, (-1 : Int), 58⟩, ⟨2, 1, 58⟩, ⟨2, 3, 57⟩, ⟨2, 5, 55⟩, ⟨2, 7, 53⟩, ⟨2, 9, 49⟩, ⟨2, 11, 45⟩, ⟨2, 13, 41⟩, ⟨2, 15, 36⟩, ⟨2, 17, 33⟩, ⟨2, 19, 28⟩, ⟨2, 21, 22⟩, ⟨2, 23, 16⟩, ⟨2, 25, 8⟩, ⟨1, 0, 33⟩, ⟨1, 1, 28⟩, ⟨1, 2, 23⟩, ⟨1, 3, 19⟩, ⟨1, 4, 15⟩, ⟨1, 5, 12⟩, ⟨1, 6, 8⟩, ⟨1, 7, 6⟩, ⟨1, 8, 4⟩, ⟨1, 9, 2⟩, ⟨1, 10, 1⟩, ⟨1, 22, 1⟩, ⟨1, 23, 2⟩, ⟨1, 24, 4⟩, ⟨1, 25, 6⟩, ⟨1, 26, 8⟩, ⟨1, 27, 12⟩, ⟨1, 28, 15⟩, ⟨1, 29, 19⟩, ⟨1, 30, 23⟩, ⟨1, 31, 28⟩, ⟨1, 32, 33⟩, ⟨3, 7, 8⟩, ⟨3, 9, 16⟩, ⟨3, 11, 22⟩, ⟨3, 13, 28⟩, ⟨3, 15, 33⟩, ⟨3, 17, 36⟩, ⟨3, 19, 41⟩, ⟨3, 21, 45⟩, ⟨3, 23, 49⟩, ⟨3, 25, 53⟩, ⟨3, 27, 55⟩, ⟨3, 29, 57⟩, ⟨3, 31, 58⟩, ⟨3, 33, 58⟩, ⟨3, 35, 57⟩, ⟨3, 37, 55⟩, ⟨3, 39, 53⟩, ⟨3, 41, 49⟩, ⟨3, 43, 45⟩, ⟨3, 45, 41⟩, ⟨3, 47, 36⟩, ⟨3, 49, 33⟩, ⟨3, 51, 28⟩, ⟨3, 53, 22⟩, ⟨3, 55, 16⟩, ⟨3, 57, 8⟩]

theorem open_dmono33_odd_upper_le_52 : ∀ pts : List GridPt, ValidDMonoSet 33 1 pts → pts.length ≤ 52 :=
  checkDMonoUpperCert_sound 33 1 99 openDMono33OddUpperLines rfl

/-- OPEN FRONTIER: certified bracket 48 <= D_mono(34) <= 53 (even=odd by reflection). -/
def openDMono34EvenLowerPts : List GridPt :=
  [(0, 14), (1, 15), (1, 21), (2, 8), (2, 10), (3, 27), (3, 31), (4, 20), (4, 28), (5, 1), (5, 3), (6, 4), (6, 24), (7, 11), (7, 15), (9, 31), (10, 4), (10, 28), (13, 3), (13, 33), (14, 24), (14, 26), (15, 27), (16, 32), (17, 1), (18, 6), (19, 7), (19, 9), (20, 0), (20, 30), (23, 5), (23, 29), (24, 2), (26, 18), (26, 22), (27, 9), (27, 29), (28, 30), (28, 32), (29, 5), (29, 13), (30, 2), (30, 6), (31, 23), (31, 25), (32, 12), (32, 18), (33, 19)]

theorem open_dmono34_even_lower_ge_48 : ValidDMonoSet 34 0 openDMono34EvenLowerPts ∧ openDMono34EvenLowerPts.length = 48 :=
  ⟨checkDMonoLowerCert_sound 34 0 openDMono34EvenLowerPts rfl, rfl⟩

/-- OPEN FRONTIER: certified bracket 48 <= D_mono(34) <= 53 (even=odd by reflection). -/
def openDMono34EvenUpperLines : List DualLine :=
  [⟨0, 0, 76⟩, ⟨0, 1, 64⟩, ⟨0, 2, 54⟩, ⟨0, 3, 44⟩, ⟨0, 4, 36⟩, ⟨0, 5, 28⟩, ⟨0, 6, 22⟩, ⟨0, 7, 16⟩, ⟨0, 8, 11⟩, ⟨0, 9, 7⟩, ⟨0, 10, 4⟩, ⟨0, 11, 1⟩, ⟨0, 22, 1⟩, ⟨0, 23, 4⟩, ⟨0, 24, 7⟩, ⟨0, 25, 11⟩, ⟨0, 26, 16⟩, ⟨0, 27, 22⟩, ⟨0, 28, 28⟩, ⟨0, 29, 36⟩, ⟨0, 30, 44⟩, ⟨0, 31, 54⟩, ⟨0, 32, 64⟩, ⟨0, 33, 76⟩, ⟨2, (-24 : Int), 16⟩, ⟨2, (-22 : Int), 31⟩, ⟨2, (-20 : Int), 43⟩, ⟨2, (-18 : Int), 54⟩, ⟨2, (-16 : Int), 63⟩, ⟨2, (-14 : Int), 71⟩, ⟨2, (-12 : Int), 80⟩, ⟨2, (-10 : Int), 89⟩, ⟨2, (-8 : Int), 97⟩, ⟨2, (-6 : Int), 103⟩, ⟨2, (-4 : Int), 107⟩, ⟨2, (-2 : Int), 110⟩, ⟨2, 0, 111⟩, ⟨2, 2, 110⟩, ⟨2, 4, 107⟩, ⟨2, 6, 103⟩, ⟨2, 8, 97⟩, ⟨2, 10, 89⟩, ⟨2, 12, 80⟩, ⟨2, 14, 71⟩, ⟨2, 16, 63⟩, ⟨2, 18, 54⟩, ⟨2, 20, 43⟩, ⟨2, 22, 31⟩, ⟨2, 24, 16⟩, ⟨1, 0, 76⟩, ⟨1, 1, 64⟩, ⟨1, 2, 54⟩, ⟨1, 3, 44⟩, ⟨1, 4, 36⟩, ⟨1, 5, 28⟩, ⟨1, 6, 22⟩, ⟨1, 7, 16⟩, ⟨1, 8, 11⟩, ⟨1, 9, 7⟩, ⟨1, 10, 4⟩, ⟨1, 11, 1⟩, ⟨1, 22, 1⟩, ⟨1, 23, 4⟩, ⟨1, 24, 7⟩, ⟨1, 25, 11⟩, ⟨1, 26, 16⟩, ⟨1, 27, 22⟩, ⟨1, 28, 28⟩, ⟨1, 29, 36⟩, ⟨1, 30, 44⟩, ⟨1, 31, 54⟩, ⟨1, 32, 64⟩, ⟨1, 33, 76⟩, ⟨3, 8, 17⟩, ⟨3, 10, 32⟩, ⟨3, 12, 46⟩, ⟨3, 14, 58⟩, ⟨3, 16, 67⟩, ⟨3, 18, 76⟩, ⟨3, 20, 84⟩, ⟨3, 22, 93⟩, ⟨3, 24, 102⟩, ⟨3, 26, 109⟩, ⟨3, 28, 114⟩, ⟨3, 30, 118⟩, ⟨3, 32, 120⟩, ⟨3, 34, 120⟩, ⟨3, 36, 118⟩, ⟨3, 38, 114⟩, ⟨3, 40, 109⟩, ⟨3, 42, 102⟩, ⟨3, 44, 93⟩, ⟨3, 46, 84⟩, ⟨3, 48, 76⟩, ⟨3, 50, 67⟩, ⟨3, 52, 58⟩, ⟨3, 54, 46⟩, ⟨3, 56, 32⟩, ⟨3, 58, 17⟩]

theorem open_dmono34_even_upper_le_53 : ∀ pts : List GridPt, ValidDMonoSet 34 0 pts → pts.length ≤ 53 :=
  checkDMonoUpperCert_sound 34 0 199 openDMono34EvenUpperLines rfl

/-- OPEN FRONTIER: certified bracket 50 <= D_even(35) <= 55. -/
def openDMono35EvenLowerPts : List GridPt :=
  [(0, 4), (0, 24), (1, 9), (1, 29), (2, 18), (3, 11), (3, 33), (4, 6), (4, 26), (5, 3), (5, 15), (6, 22), (6, 26), (7, 7), (7, 11), (8, 32), (8, 34), (9, 3), (10, 24), (11, 1), (12, 6), (12, 34), (14, 2), (15, 27), (16, 30), (18, 4), (19, 7), (20, 32), (22, 0), (22, 28), (23, 33), (24, 10), (25, 31), (26, 0), (26, 2), (27, 23), (27, 27), (28, 8), (28, 12), (29, 19), (29, 31), (30, 8), (30, 28), (31, 1), (31, 23), (32, 16), (33, 5), (33, 25), (34, 10), (34, 30)]

theorem open_dmono35_even_lower_ge_50 : ValidDMonoSet 35 0 openDMono35EvenLowerPts ∧ openDMono35EvenLowerPts.length = 50 :=
  ⟨checkDMonoLowerCert_sound 35 0 openDMono35EvenLowerPts rfl, rfl⟩

/-- OPEN FRONTIER: certified bracket 50 <= D_even(35) <= 55. -/
def openDMono35EvenUpperLines : List DualLine :=
  [⟨0, 0, 18⟩, ⟨0, 1, 15⟩, ⟨0, 2, 13⟩, ⟨0, 3, 11⟩, ⟨0, 4, 9⟩, ⟨0, 5, 7⟩, ⟨0, 6, 5⟩, ⟨0, 7, 4⟩, ⟨0, 8, 3⟩, ⟨0, 9, 2⟩, ⟨0, 10, 1⟩, ⟨0, 24, 1⟩, ⟨0, 25, 2⟩, ⟨0, 26, 3⟩, ⟨0, 27, 4⟩, ⟨0, 28, 5⟩, ⟨0, 29, 7⟩, ⟨0, 30, 9⟩, ⟨0, 31, 11⟩, ⟨0, 32, 13⟩, ⟨0, 33, 15⟩, ⟨0, 34, 18⟩, ⟨2, (-26 : Int), 4⟩, ⟨2, (-24 : Int), 7⟩, ⟨2, (-22 : Int), 11⟩, ⟨2, (-20 : Int), 13⟩, ⟨2, (-18 : Int), 16⟩, ⟨2, (-16 : Int), 18⟩, ⟨2, (-14 : Int), 20⟩, ⟨2, (-12 : Int), 22⟩, ⟨2, (-10 : Int), 24⟩, ⟨2, (-8 : Int), 26⟩, ⟨2, (-6 : Int), 27⟩, ⟨2, (-4 : Int), 28⟩, ⟨2, (-2 : Int), 29⟩, ⟨2, 0, 29⟩, ⟨2, 2, 29⟩, ⟨2, 4, 28⟩, ⟨2, 6, 27⟩, ⟨2, 8, 26⟩, ⟨2, 10, 24⟩, ⟨2, 12, 22⟩, ⟨2, 14, 20⟩, ⟨2, 16, 18⟩, ⟨2, 18, 16⟩, ⟨2, 20, 13⟩, ⟨2, 22, 11⟩, ⟨2, 24, 7⟩, ⟨2, 26, 4⟩, ⟨1, 0, 18⟩, ⟨1, 1, 15⟩, ⟨1, 2, 13⟩, ⟨1, 3, 11⟩, ⟨1, 4, 9⟩, ⟨1, 5, 7⟩, ⟨1, 6, 5⟩, ⟨1, 7, 4⟩, ⟨1, 8, 3⟩, ⟨1, 9, 2⟩, ⟨1, 10, 1⟩, ⟨1, 24, 1⟩, ⟨1, 25, 2⟩, ⟨1, 26, 3⟩, ⟨1, 27, 4⟩, ⟨1, 28, 5⟩, ⟨1, 29, 7⟩, ⟨1, 30, 9⟩, ⟨1, 31, 11⟩, ⟨1, 32, 13⟩, ⟨1, 33, 15⟩, ⟨1, 34, 18⟩, ⟨3, 8, 4⟩, ⟨3, 10, 7⟩, ⟨3, 12, 11⟩, ⟨3, 14, 13⟩, ⟨3, 16, 16⟩, ⟨3, 18, 18⟩, ⟨3, 20, 20⟩, ⟨3, 22, 22⟩, ⟨3, 24, 24⟩, ⟨3, 26, 26⟩, ⟨3, 28, 27⟩, ⟨3, 30, 28⟩, ⟨3, 32, 29⟩, ⟨3, 34, 29⟩, ⟨3, 36, 29⟩, ⟨3, 38, 28⟩, ⟨3, 40, 27⟩, ⟨3, 42, 26⟩, ⟨3, 44, 24⟩, ⟨3, 46, 22⟩, ⟨3, 48, 20⟩, ⟨3, 50, 18⟩, ⟨3, 52, 16⟩, ⟨3, 54, 13⟩, ⟨3, 56, 11⟩, ⟨3, 58, 7⟩, ⟨3, 60, 4⟩]

theorem open_dmono35_even_upper_le_55 : ∀ pts : List GridPt, ValidDMonoSet 35 0 pts → pts.length ≤ 55 :=
  checkDMonoUpperCert_sound 35 0 50 openDMono35EvenUpperLines rfl

/-- OPEN FRONTIER: certified bracket 48 <= D_odd(35) <= 55. -/
def openDMono35OddLowerPts : List GridPt :=
  [(0, 19), (0, 25), (1, 8), (1, 28), (2, 13), (2, 29), (3, 20), (3, 32), (4, 3), (4, 9), (5, 0), (5, 6), (6, 27), (7, 20), (7, 30), (9, 12), (10, 19), (10, 33), (11, 0), (11, 30), (12, 3), (15, 2), (15, 8), (16, 1), (18, 33), (19, 26), (19, 32), (22, 31), (23, 4), (23, 34), (24, 1), (24, 15), (25, 22), (27, 4), (27, 14), (28, 7), (29, 28), (29, 34), (30, 25), (30, 31), (31, 2), (31, 14), (32, 5), (32, 21), (33, 6), (33, 26), (34, 9), (34, 15)]

theorem open_dmono35_odd_lower_ge_48 : ValidDMonoSet 35 1 openDMono35OddLowerPts ∧ openDMono35OddLowerPts.length = 48 :=
  ⟨checkDMonoLowerCert_sound 35 1 openDMono35OddLowerPts rfl, rfl⟩

/-- OPEN FRONTIER: certified bracket 48 <= D_odd(35) <= 55. -/
def openDMono35OddUpperLines : List DualLine :=
  [⟨0, 0, 38⟩, ⟨0, 1, 33⟩, ⟨0, 2, 28⟩, ⟨0, 3, 24⟩, ⟨0, 4, 19⟩, ⟨0, 5, 16⟩, ⟨0, 6, 12⟩, ⟨0, 7, 10⟩, ⟨0, 8, 6⟩, ⟨0, 9, 5⟩, ⟨0, 10, 2⟩, ⟨0, 11, 2⟩, ⟨0, 23, 2⟩, ⟨0, 24, 2⟩, ⟨0, 25, 5⟩, ⟨0, 26, 6⟩, ⟨0, 27, 10⟩, ⟨0, 28, 12⟩, ⟨0, 29, 16⟩, ⟨0, 30, 19⟩, ⟨0, 31, 24⟩, ⟨0, 32, 28⟩, ⟨0, 33, 33⟩, ⟨0, 34, 38⟩, ⟨2, (-25 : Int), 8⟩, ⟨2, (-23 : Int), 15⟩, ⟨2, (-21 : Int), 22⟩, ⟨2, (-19 : Int), 27⟩, ⟨2, (-17 : Int), 32⟩, ⟨2, (-15 : Int), 36⟩, ⟨2, (-13 : Int), 40⟩, ⟨2, (-11 : Int), 45⟩, ⟨2, (-9 : Int), 49⟩, ⟨2, (-7 : Int), 52⟩, ⟨2, (-5 : Int), 55⟩, ⟨2, (-3 : Int), 56⟩, ⟨2, (-1 : Int), 57⟩, ⟨2, 1, 57⟩, ⟨2, 3, 56⟩, ⟨2, 5, 55⟩, ⟨2, 7, 52⟩, ⟨2, 9, 49⟩, ⟨2, 11, 45⟩, ⟨2, 13, 40⟩, ⟨2, 15, 36⟩, ⟨2, 17, 32⟩, ⟨2, 19, 27⟩, ⟨2, 21, 22⟩, ⟨2, 23, 15⟩, ⟨2, 25, 8⟩, ⟨1, 0, 38⟩, ⟨1, 1, 33⟩, ⟨1, 2, 28⟩, ⟨1, 3, 24⟩, ⟨1, 4, 19⟩, ⟨1, 5, 16⟩, ⟨1, 6, 12⟩, ⟨1, 7, 10⟩, ⟨1, 8, 6⟩, ⟨1, 9, 5⟩, ⟨1, 10, 2⟩, ⟨1, 11, 2⟩, ⟨1, 23, 2⟩, ⟨1, 24, 2⟩, ⟨1, 25, 5⟩, ⟨1, 26, 6⟩, ⟨1, 27, 10⟩, ⟨1, 28, 12⟩, ⟨1, 29, 16⟩, ⟨1, 30, 19⟩, ⟨1, 31, 24⟩, ⟨1, 32, 28⟩, ⟨1, 33, 33⟩, ⟨1, 34, 38⟩, ⟨3, 9, 8⟩, ⟨3, 11, 15⟩, ⟨3, 13, 22⟩, ⟨3, 15, 27⟩, ⟨3, 17, 32⟩, ⟨3, 19, 36⟩, ⟨3, 21, 40⟩, ⟨3, 23, 45⟩, ⟨3, 25, 49⟩, ⟨3, 27, 52⟩, ⟨3, 29, 55⟩, ⟨3, 31, 56⟩, ⟨3, 33, 57⟩, ⟨3, 35, 57⟩, ⟨3, 37, 56⟩, ⟨3, 39, 55⟩, ⟨3, 41, 52⟩, ⟨3, 43, 49⟩, ⟨3, 45, 45⟩, ⟨3, 47, 40⟩, ⟨3, 49, 36⟩, ⟨3, 51, 32⟩, ⟨3, 53, 27⟩, ⟨3, 55, 22⟩, ⟨3, 57, 15⟩, ⟨3, 59, 8⟩]

theorem open_dmono35_odd_upper_le_55 : ∀ pts : List GridPt, ValidDMonoSet 35 1 pts → pts.length ≤ 55 :=
  checkDMonoUpperCert_sound 35 1 99 openDMono35OddUpperLines rfl

/-- OPEN FRONTIER: certified bracket 52 <= D_mono(36) <= 56 (even=odd by reflection). -/
def openDMono36EvenLowerPts : List GridPt :=
  [(0, 14), (0, 18), (1, 19), (1, 25), (2, 8), (2, 12), (3, 23), (3, 31), (4, 28), (5, 5), (5, 7), (6, 2), (6, 26), (7, 33), (8, 4), (8, 34), (9, 11), (10, 20), (10, 32), (13, 35), (14, 20), (15, 1), (15, 3), (16, 0), (16, 8), (17, 5), (18, 30), (19, 27), (19, 35), (20, 32), (20, 34), (21, 15), (22, 0), (25, 3), (25, 15), (26, 24), (27, 1), (27, 31), (28, 2), (29, 9), (29, 33), (30, 28), (30, 30), (31, 7), (32, 4), (32, 12), (33, 23), (33, 27), (34, 10), (34, 16), (35, 17), (35, 21)]

theorem open_dmono36_even_lower_ge_52 : ValidDMonoSet 36 0 openDMono36EvenLowerPts ∧ openDMono36EvenLowerPts.length = 52 :=
  ⟨checkDMonoLowerCert_sound 36 0 openDMono36EvenLowerPts rfl, rfl⟩

/-- OPEN FRONTIER: certified bracket 52 <= D_mono(36) <= 56 (even=odd by reflection). -/
def openDMono36EvenUpperLines : List DualLine :=
  [⟨0, 0, 181⟩, ⟨0, 1, 155⟩, ⟨0, 2, 131⟩, ⟨0, 3, 109⟩, ⟨0, 4, 89⟩, ⟨0, 5, 71⟩, ⟨0, 6, 54⟩, ⟨0, 7, 40⟩, ⟨0, 8, 28⟩, ⟨0, 9, 18⟩, ⟨0, 10, 10⟩, ⟨0, 11, 4⟩, ⟨0, 24, 4⟩, ⟨0, 25, 10⟩, ⟨0, 26, 18⟩, ⟨0, 27, 28⟩, ⟨0, 28, 40⟩, ⟨0, 29, 54⟩, ⟨0, 30, 71⟩, ⟨0, 31, 89⟩, ⟨0, 32, 109⟩, ⟨0, 33, 131⟩, ⟨0, 34, 155⟩, ⟨0, 35, 181⟩, ⟨2, (-26 : Int), 38⟩, ⟨2, (-24 : Int), 73⟩, ⟨2, (-22 : Int), 103⟩, ⟨2, (-20 : Int), 129⟩, ⟨2, (-18 : Int), 151⟩, ⟨2, (-16 : Int), 169⟩, ⟨2, (-14 : Int), 190⟩, ⟨2, (-12 : Int), 210⟩, ⟨2, (-10 : Int), 232⟩, ⟨2, (-8 : Int), 250⟩, ⟨2, (-6 : Int), 264⟩, ⟨2, (-4 : Int), 274⟩, ⟨2, (-2 : Int), 280⟩, ⟨2, 0, 282⟩, ⟨2, 2, 280⟩, ⟨2, 4, 274⟩, ⟨2, 6, 264⟩, ⟨2, 8, 250⟩, ⟨2, 10, 232⟩, ⟨2, 12, 210⟩, ⟨2, 14, 190⟩, ⟨2, 16, 169⟩, ⟨2, 18, 151⟩, ⟨2, 20, 129⟩, ⟨2, 22, 103⟩, ⟨2, 24, 73⟩, ⟨2, 26, 38⟩, ⟨1, 0, 181⟩, ⟨1, 1, 155⟩, ⟨1, 2, 131⟩, ⟨1, 3, 109⟩, ⟨1, 4, 89⟩, ⟨1, 5, 71⟩, ⟨1, 6, 54⟩, ⟨1, 7, 40⟩, ⟨1, 8, 28⟩, ⟨1, 9, 18⟩, ⟨1, 10, 10⟩, ⟨1, 11, 4⟩, ⟨1, 24, 4⟩, ⟨1, 25, 10⟩, ⟨1, 26, 18⟩, ⟨1, 27, 28⟩, ⟨1, 28, 40⟩, ⟨1, 29, 54⟩, ⟨1, 30, 71⟩, ⟨1, 31, 89⟩, ⟨1, 32, 109⟩, ⟨1, 33, 131⟩, ⟨1, 34, 155⟩, ⟨1, 35, 181⟩, ⟨3, 8, 40⟩, ⟨3, 10, 77⟩, ⟨3, 12, 109⟩, ⟨3, 14, 137⟩, ⟨3, 16, 161⟩, ⟨3, 18, 181⟩, ⟨3, 20, 202⟩, ⟨3, 22, 222⟩, ⟨3, 24, 242⟩, ⟨3, 26, 262⟩, ⟨3, 28, 278⟩, ⟨3, 30, 290⟩, ⟨3, 32, 298⟩, ⟨3, 34, 302⟩, ⟨3, 36, 302⟩, ⟨3, 38, 298⟩, ⟨3, 40, 290⟩, ⟨3, 42, 278⟩, ⟨3, 44, 262⟩, ⟨3, 46, 242⟩, ⟨3, 48, 222⟩, ⟨3, 50, 202⟩, ⟨3, 52, 181⟩, ⟨3, 54, 161⟩, ⟨3, 56, 137⟩, ⟨3, 58, 109⟩, ⟨3, 60, 77⟩, ⟨3, 62, 40⟩]

theorem open_dmono36_even_upper_le_56 : ∀ pts : List GridPt, ValidDMonoSet 36 0 pts → pts.length ≤ 56 :=
  checkDMonoUpperCert_sound 36 0 499 openDMono36EvenUpperLines rfl
end Phase2DiscoveryCertificates

end VLMath
