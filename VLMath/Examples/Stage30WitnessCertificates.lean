import VLMath.Core.Stage30WitnessBridge

/-!
Auto-emitted Stage 30 Computational Witness Certificates verified live by Lean 4.36.0 kernel (0 sorry, 0 custom axioms).
-/

namespace VLMath.Examples.Stage30WitnessCertificates
open VLMath.Stage30ComputationSoundness
open VLMath.Stage30WitnessBridge

/-- Pigeonhole Principle PHP(4,3) UNSAT certified from trimmed Rust vl-core RUP core. -/
def php43_unsat_certified_formula : CNF := [
  [⟨0, true⟩, ⟨1, true⟩, ⟨2, true⟩],
  [⟨3, true⟩, ⟨4, true⟩, ⟨5, true⟩],
  [⟨6, true⟩, ⟨7, true⟩, ⟨8, true⟩],
  [⟨9, true⟩, ⟨10, true⟩, ⟨11, true⟩],
  [⟨0, false⟩, ⟨3, false⟩],
  [⟨0, false⟩, ⟨6, false⟩],
  [⟨0, false⟩, ⟨9, false⟩],
  [⟨3, false⟩, ⟨6, false⟩],
  [⟨3, false⟩, ⟨9, false⟩],
  [⟨6, false⟩, ⟨9, false⟩],
  [⟨1, false⟩, ⟨4, false⟩],
  [⟨1, false⟩, ⟨7, false⟩],
  [⟨1, false⟩, ⟨10, false⟩],
  [⟨4, false⟩, ⟨7, false⟩],
  [⟨4, false⟩, ⟨10, false⟩],
  [⟨7, false⟩, ⟨10, false⟩],
  [⟨2, false⟩, ⟨5, false⟩],
  [⟨2, false⟩, ⟨8, false⟩],
  [⟨2, false⟩, ⟨11, false⟩],
  [⟨5, false⟩, ⟨8, false⟩],
  [⟨5, false⟩, ⟨11, false⟩],
  [⟨8, false⟩, ⟨11, false⟩]
]

def php43_unsat_certified_steps : List (Clause × List UPHint) := [
  ([⟨4, false⟩, ⟨8, true⟩, ⟨11, true⟩], [UPHint.unit 13 ⟨7, false⟩, UPHint.unit 14 ⟨10, false⟩, UPHint.unit 2 ⟨6, true⟩, UPHint.unit 3 ⟨9, true⟩, UPHint.conflict 9]),
  ([⟨2, false⟩], [UPHint.unit 17 ⟨5, false⟩, UPHint.unit 18 ⟨8, false⟩, UPHint.unit 19 ⟨11, false⟩, UPHint.unit 0 ⟨4, false⟩, UPHint.unit 2 ⟨3, true⟩, UPHint.unit 8 ⟨6, false⟩, UPHint.unit 9 ⟨9, false⟩, UPHint.unit 3 ⟨7, true⟩, UPHint.unit 4 ⟨10, true⟩, UPHint.conflict 16]),
  ([⟨4, true⟩, ⟨7, false⟩], [UPHint.unit 0 ⟨2, false⟩, UPHint.unit 13 ⟨1, false⟩, UPHint.unit 17 ⟨10, false⟩, UPHint.unit 2 ⟨0, true⟩, UPHint.unit 6 ⟨3, false⟩, UPHint.unit 8 ⟨9, false⟩, UPHint.unit 3 ⟨5, true⟩, UPHint.unit 5 ⟨11, true⟩, UPHint.conflict 22]),
  ([⟨4, true⟩, ⟨11, false⟩], [UPHint.unit 0 ⟨7, false⟩, UPHint.unit 23 ⟨5, false⟩, UPHint.unit 24 ⟨8, false⟩, UPHint.unit 5 ⟨6, true⟩, UPHint.unit 4 ⟨3, true⟩, UPHint.conflict 10]),
  ([⟨3, false⟩, ⟨11, true⟩], [UPHint.unit 2 ⟨2, false⟩, UPHint.unit 8 ⟨0, false⟩, UPHint.unit 12 ⟨9, false⟩, UPHint.unit 4 ⟨1, true⟩, UPHint.unit 7 ⟨10, true⟩, UPHint.conflict 16]),
  ([⟨4, true⟩], [UPHint.unit 3 ⟨2, false⟩, UPHint.unit 2 ⟨7, false⟩, UPHint.unit 1 ⟨11, false⟩, UPHint.unit 0 ⟨3, false⟩, UPHint.unit 6 ⟨5, true⟩, UPHint.unit 24 ⟨8, false⟩, UPHint.unit 7 ⟨6, true⟩, UPHint.unit 10 ⟨0, false⟩, UPHint.unit 14 ⟨9, false⟩, UPHint.unit 5 ⟨1, true⟩, UPHint.unit 8 ⟨10, true⟩, UPHint.conflict 17]),
  ([], [UPHint.unit 4 ⟨2, false⟩, UPHint.unit 0 ⟨4, true⟩, UPHint.unit 16 ⟨1, false⟩, UPHint.unit 19 ⟨7, false⟩, UPHint.unit 20 ⟨10, false⟩, UPHint.unit 6 ⟨0, true⟩, UPHint.unit 11 ⟨6, false⟩, UPHint.unit 12 ⟨9, false⟩, UPHint.unit 8 ⟨8, true⟩, UPHint.unit 9 ⟨11, true⟩, UPHint.conflict 27])
]

theorem php43_unsat_certified : ¬ Satisfiable php43_unsat_certified_formula :=
  checkHintedRUP_unsat_sound (F := php43_unsat_certified_formula) (steps := php43_unsat_certified_steps) rfl

/-- Ramsey R(3,3)=6 (K_6) UNSAT certified from trimmed Rust vl-core RUP core. -/
def ramsey_r33_k6_unsat_certified_formula : CNF := [
  [⟨0, false⟩, ⟨1, false⟩, ⟨5, false⟩],
  [⟨0, false⟩, ⟨2, false⟩, ⟨6, false⟩],
  [⟨0, false⟩, ⟨3, false⟩, ⟨7, false⟩],
  [⟨0, false⟩, ⟨4, false⟩, ⟨8, false⟩],
  [⟨1, false⟩, ⟨2, false⟩, ⟨9, false⟩],
  [⟨1, false⟩, ⟨3, false⟩, ⟨10, false⟩],
  [⟨1, false⟩, ⟨4, false⟩, ⟨11, false⟩],
  [⟨2, false⟩, ⟨3, false⟩, ⟨12, false⟩],
  [⟨2, false⟩, ⟨4, false⟩, ⟨13, false⟩],
  [⟨3, false⟩, ⟨4, false⟩, ⟨14, false⟩],
  [⟨5, false⟩, ⟨6, false⟩, ⟨9, false⟩],
  [⟨5, false⟩, ⟨7, false⟩, ⟨10, false⟩],
  [⟨5, false⟩, ⟨8, false⟩, ⟨11, false⟩],
  [⟨6, false⟩, ⟨7, false⟩, ⟨12, false⟩],
  [⟨6, false⟩, ⟨8, false⟩, ⟨13, false⟩],
  [⟨7, false⟩, ⟨8, false⟩, ⟨14, false⟩],
  [⟨9, false⟩, ⟨10, false⟩, ⟨12, false⟩],
  [⟨9, false⟩, ⟨11, false⟩, ⟨13, false⟩],
  [⟨10, false⟩, ⟨11, false⟩, ⟨14, false⟩],
  [⟨12, false⟩, ⟨13, false⟩, ⟨14, false⟩],
  [⟨0, true⟩, ⟨1, true⟩, ⟨5, true⟩],
  [⟨0, true⟩, ⟨2, true⟩, ⟨6, true⟩],
  [⟨0, true⟩, ⟨3, true⟩, ⟨7, true⟩],
  [⟨0, true⟩, ⟨4, true⟩, ⟨8, true⟩],
  [⟨1, true⟩, ⟨2, true⟩, ⟨9, true⟩],
  [⟨1, true⟩, ⟨3, true⟩, ⟨10, true⟩],
  [⟨1, true⟩, ⟨4, true⟩, ⟨11, true⟩],
  [⟨2, true⟩, ⟨3, true⟩, ⟨12, true⟩],
  [⟨2, true⟩, ⟨4, true⟩, ⟨13, true⟩],
  [⟨3, true⟩, ⟨4, true⟩, ⟨14, true⟩],
  [⟨5, true⟩, ⟨6, true⟩, ⟨9, true⟩],
  [⟨5, true⟩, ⟨7, true⟩, ⟨10, true⟩],
  [⟨5, true⟩, ⟨8, true⟩, ⟨11, true⟩],
  [⟨6, true⟩, ⟨7, true⟩, ⟨12, true⟩],
  [⟨6, true⟩, ⟨8, true⟩, ⟨13, true⟩],
  [⟨7, true⟩, ⟨8, true⟩, ⟨14, true⟩],
  [⟨9, true⟩, ⟨10, true⟩, ⟨12, true⟩],
  [⟨9, true⟩, ⟨11, true⟩, ⟨13, true⟩],
  [⟨10, true⟩, ⟨11, true⟩, ⟨14, true⟩],
  [⟨12, true⟩, ⟨13, true⟩, ⟨14, true⟩],
  [⟨1, false⟩, ⟨0, true⟩],
  [⟨2, false⟩, ⟨1, true⟩],
  [⟨3, false⟩, ⟨2, true⟩],
  [⟨4, false⟩, ⟨3, true⟩],
  [⟨2, true⟩],
  [⟨1, true⟩, ⟨2, true⟩, ⟨6, false⟩, ⟨5, true⟩],
  [⟨1, false⟩, ⟨2, false⟩, ⟨6, false⟩, ⟨5, true⟩],
  [⟨2, true⟩, ⟨3, true⟩, ⟨7, false⟩, ⟨6, true⟩],
  [⟨2, false⟩, ⟨3, false⟩, ⟨7, false⟩, ⟨6, true⟩],
  [⟨3, true⟩, ⟨4, true⟩, ⟨8, false⟩, ⟨7, true⟩],
  [⟨3, false⟩, ⟨4, false⟩, ⟨8, false⟩, ⟨7, true⟩]
]

def ramsey_r33_k6_unsat_certified_steps : List (Clause × List UPHint) := [
  ([], [UPHint.unit 44 ⟨2, true⟩, UPHint.unit 41 ⟨1, true⟩, UPHint.unit 4 ⟨9, false⟩, UPHint.unit 40 ⟨0, true⟩, UPHint.unit 0 ⟨5, false⟩, UPHint.unit 1 ⟨6, false⟩, UPHint.conflict 30])
]

theorem ramsey_r33_k6_unsat_certified : ¬ Satisfiable ramsey_r33_k6_unsat_certified_formula :=
  checkHintedRUP_unsat_sound (F := ramsey_r33_k6_unsat_certified_formula) (steps := ramsey_r33_k6_unsat_certified_steps) rfl

/-- Schur S(3)=13 (n=14, 3 colors) UNSAT certified from trimmed Rust vl-core RUP core. -/
def schur_s3_n14_unsat_certified_formula : CNF := [
  [⟨0, true⟩, ⟨1, true⟩, ⟨2, true⟩],
  [⟨0, false⟩, ⟨1, false⟩],
  [⟨0, false⟩, ⟨2, false⟩],
  [⟨1, false⟩, ⟨2, false⟩],
  [⟨3, true⟩, ⟨4, true⟩, ⟨5, true⟩],
  [⟨3, false⟩, ⟨4, false⟩],
  [⟨3, false⟩, ⟨5, false⟩],
  [⟨4, false⟩, ⟨5, false⟩],
  [⟨6, true⟩, ⟨7, true⟩, ⟨8, true⟩],
  [⟨6, false⟩, ⟨7, false⟩],
  [⟨6, false⟩, ⟨8, false⟩],
  [⟨7, false⟩, ⟨8, false⟩],
  [⟨9, true⟩, ⟨10, true⟩, ⟨11, true⟩],
  [⟨9, false⟩, ⟨10, false⟩],
  [⟨9, false⟩, ⟨11, false⟩],
  [⟨10, false⟩, ⟨11, false⟩],
  [⟨12, true⟩, ⟨13, true⟩, ⟨14, true⟩],
  [⟨12, false⟩, ⟨13, false⟩],
  [⟨12, false⟩, ⟨14, false⟩],
  [⟨13, false⟩, ⟨14, false⟩],
  [⟨15, true⟩, ⟨16, true⟩, ⟨17, true⟩],
  [⟨15, false⟩, ⟨16, false⟩],
  [⟨15, false⟩, ⟨17, false⟩],
  [⟨16, false⟩, ⟨17, false⟩],
  [⟨18, true⟩, ⟨19, true⟩, ⟨20, true⟩],
  [⟨18, false⟩, ⟨19, false⟩],
  [⟨18, false⟩, ⟨20, false⟩],
  [⟨19, false⟩, ⟨20, false⟩],
  [⟨21, true⟩, ⟨22, true⟩, ⟨23, true⟩],
  [⟨21, false⟩, ⟨22, false⟩],
  [⟨21, false⟩, ⟨23, false⟩],
  [⟨22, false⟩, ⟨23, false⟩],
  [⟨24, true⟩, ⟨25, true⟩, ⟨26, true⟩],
  [⟨24, false⟩, ⟨25, false⟩],
  [⟨24, false⟩, ⟨26, false⟩],
  [⟨25, false⟩, ⟨26, false⟩],
  [⟨27, true⟩, ⟨28, true⟩, ⟨29, true⟩],
  [⟨27, false⟩, ⟨28, false⟩],
  [⟨27, false⟩, ⟨29, false⟩],
  [⟨28, false⟩, ⟨29, false⟩],
  [⟨30, true⟩, ⟨31, true⟩, ⟨32, true⟩],
  [⟨30, false⟩, ⟨31, false⟩],
  [⟨30, false⟩, ⟨32, false⟩],
  [⟨31, false⟩, ⟨32, false⟩],
  [⟨33, true⟩, ⟨34, true⟩, ⟨35, true⟩],
  [⟨33, false⟩, ⟨34, false⟩],
  [⟨33, false⟩, ⟨35, false⟩],
  [⟨34, false⟩, ⟨35, false⟩],
  [⟨36, true⟩, ⟨37, true⟩, ⟨38, true⟩],
  [⟨36, false⟩, ⟨37, false⟩],
  [⟨36, false⟩, ⟨38, false⟩],
  [⟨37, false⟩, ⟨38, false⟩],
  [⟨39, true⟩, ⟨40, true⟩, ⟨41, true⟩],
  [⟨39, false⟩, ⟨40, false⟩],
  [⟨39, false⟩, ⟨41, false⟩],
  [⟨40, false⟩, ⟨41, false⟩],
  [⟨0, false⟩, ⟨3, false⟩],
  [⟨1, false⟩, ⟨4, false⟩],
  [⟨2, false⟩, ⟨5, false⟩],
  [⟨0, false⟩, ⟨3, false⟩, ⟨6, false⟩],
  [⟨1, false⟩, ⟨4, false⟩, ⟨7, false⟩],
  [⟨2, false⟩, ⟨5, false⟩, ⟨8, false⟩],
  [⟨0, false⟩, ⟨6, false⟩, ⟨9, false⟩],
  [⟨1, false⟩, ⟨7, false⟩, ⟨10, false⟩],
  [⟨2, false⟩, ⟨8, false⟩, ⟨11, false⟩],
  [⟨0, false⟩, ⟨9, false⟩, ⟨12, false⟩],
  [⟨1, false⟩, ⟨10, false⟩, ⟨13, false⟩],
  [⟨2, false⟩, ⟨11, false⟩, ⟨14, false⟩],
  [⟨0, false⟩, ⟨12, false⟩, ⟨15, false⟩],
  [⟨1, false⟩, ⟨13, false⟩, ⟨16, false⟩],
  [⟨2, false⟩, ⟨14, false⟩, ⟨17, false⟩],
  [⟨0, false⟩, ⟨15, false⟩, ⟨18, false⟩],
  [⟨1, false⟩, ⟨16, false⟩, ⟨19, false⟩],
  [⟨2, false⟩, ⟨17, false⟩, ⟨20, false⟩],
  [⟨0, false⟩, ⟨18, false⟩, ⟨21, false⟩],
  [⟨1, false⟩, ⟨19, false⟩, ⟨22, false⟩],
  [⟨2, false⟩, ⟨20, false⟩, ⟨23, false⟩],
  [⟨0, false⟩, ⟨21, false⟩, ⟨24, false⟩],
  [⟨1, false⟩, ⟨22, false⟩, ⟨25, false⟩],
  [⟨2, false⟩, ⟨23, false⟩, ⟨26, false⟩],
  [⟨0, false⟩, ⟨24, false⟩, ⟨27, false⟩],
  [⟨1, false⟩, ⟨25, false⟩, ⟨28, false⟩],
  [⟨2, false⟩, ⟨26, false⟩, ⟨29, false⟩],
  [⟨0, false⟩, ⟨27, false⟩, ⟨30, false⟩],
  [⟨1, false⟩, ⟨28, false⟩, ⟨31, false⟩],
  [⟨2, false⟩, ⟨29, false⟩, ⟨32, false⟩],
  [⟨0, false⟩, ⟨30, false⟩, ⟨33, false⟩],
  [⟨1, false⟩, ⟨31, false⟩, ⟨34, false⟩],
  [⟨2, false⟩, ⟨32, false⟩, ⟨35, false⟩],
  [⟨0, false⟩, ⟨33, false⟩, ⟨36, false⟩],
  [⟨1, false⟩, ⟨34, false⟩, ⟨37, false⟩],
  [⟨2, false⟩, ⟨35, false⟩, ⟨38, false⟩],
  [⟨0, false⟩, ⟨36, false⟩, ⟨39, false⟩],
  [⟨1, false⟩, ⟨37, false⟩, ⟨40, false⟩],
  [⟨2, false⟩, ⟨38, false⟩, ⟨41, false⟩],
  [⟨3, false⟩, ⟨9, false⟩],
  [⟨4, false⟩, ⟨10, false⟩],
  [⟨5, false⟩, ⟨11, false⟩],
  [⟨3, false⟩, ⟨6, false⟩, ⟨12, false⟩],
  [⟨4, false⟩, ⟨7, false⟩, ⟨13, false⟩],
  [⟨5, false⟩, ⟨8, false⟩, ⟨14, false⟩],
  [⟨3, false⟩, ⟨9, false⟩, ⟨15, false⟩],
  [⟨4, false⟩, ⟨10, false⟩, ⟨16, false⟩],
  [⟨5, false⟩, ⟨11, false⟩, ⟨17, false⟩],
  [⟨3, false⟩, ⟨12, false⟩, ⟨18, false⟩],
  [⟨4, false⟩, ⟨13, false⟩, ⟨19, false⟩],
  [⟨5, false⟩, ⟨14, false⟩, ⟨20, false⟩],
  [⟨3, false⟩, ⟨15, false⟩, ⟨21, false⟩],
  [⟨4, false⟩, ⟨16, false⟩, ⟨22, false⟩],
  [⟨5, false⟩, ⟨17, false⟩, ⟨23, false⟩],
  [⟨3, false⟩, ⟨18, false⟩, ⟨24, false⟩],
  [⟨4, false⟩, ⟨19, false⟩, ⟨25, false⟩],
  [⟨5, false⟩, ⟨20, false⟩, ⟨26, false⟩],
  [⟨3, false⟩, ⟨21, false⟩, ⟨27, false⟩],
  [⟨4, false⟩, ⟨22, false⟩, ⟨28, false⟩],
  [⟨5, false⟩, ⟨23, false⟩, ⟨29, false⟩],
  [⟨3, false⟩, ⟨24, false⟩, ⟨30, false⟩],
  [⟨4, false⟩, ⟨25, false⟩, ⟨31, false⟩],
  [⟨5, false⟩, ⟨26, false⟩, ⟨32, false⟩],
  [⟨3, false⟩, ⟨27, false⟩, ⟨33, false⟩],
  [⟨4, false⟩, ⟨28, false⟩, ⟨34, false⟩],
  [⟨5, false⟩, ⟨29, false⟩, ⟨35, false⟩],
  [⟨3, false⟩, ⟨30, false⟩, ⟨36, false⟩],
  [⟨4, false⟩, ⟨31, false⟩, ⟨37, false⟩],
  [⟨5, false⟩, ⟨32, false⟩, ⟨38, false⟩],
  [⟨3, false⟩, ⟨33, false⟩, ⟨39, false⟩],
  [⟨4, false⟩, ⟨34, false⟩, ⟨40, false⟩],
  [⟨5, false⟩, ⟨35, false⟩, ⟨41, false⟩],
  [⟨6, false⟩, ⟨15, false⟩],
  [⟨7, false⟩, ⟨16, false⟩],
  [⟨8, false⟩, ⟨17, false⟩],
  [⟨6, false⟩, ⟨9, false⟩, ⟨18, false⟩],
  [⟨7, false⟩, ⟨10, false⟩, ⟨19, false⟩],
  [⟨8, false⟩, ⟨11, false⟩, ⟨20, false⟩],
  [⟨6, false⟩, ⟨12, false⟩, ⟨21, false⟩],
  [⟨7, false⟩, ⟨13, false⟩, ⟨22, false⟩],
  [⟨8, false⟩, ⟨14, false⟩, ⟨23, false⟩],
  [⟨6, false⟩, ⟨15, false⟩, ⟨24, false⟩],
  [⟨7, false⟩, ⟨16, false⟩, ⟨25, false⟩],
  [⟨8, false⟩, ⟨17, false⟩, ⟨26, false⟩],
  [⟨6, false⟩, ⟨18, false⟩, ⟨27, false⟩],
  [⟨7, false⟩, ⟨19, false⟩, ⟨28, false⟩],
  [⟨8, false⟩, ⟨20, false⟩, ⟨29, false⟩],
  [⟨6, false⟩, ⟨21, false⟩, ⟨30, false⟩],
  [⟨7, false⟩, ⟨22, false⟩, ⟨31, false⟩],
  [⟨8, false⟩, ⟨23, false⟩, ⟨32, false⟩],
  [⟨6, false⟩, ⟨24, false⟩, ⟨33, false⟩],
  [⟨7, false⟩, ⟨25, false⟩, ⟨34, false⟩],
  [⟨8, false⟩, ⟨26, false⟩, ⟨35, false⟩],
  [⟨6, false⟩, ⟨27, false⟩, ⟨36, false⟩],
  [⟨7, false⟩, ⟨28, false⟩, ⟨37, false⟩],
  [⟨8, false⟩, ⟨29, false⟩, ⟨38, false⟩],
  [⟨6, false⟩, ⟨30, false⟩, ⟨39, false⟩],
  [⟨7, false⟩, ⟨31, false⟩, ⟨40, false⟩],
  [⟨8, false⟩, ⟨32, false⟩, ⟨41, false⟩],
  [⟨9, false⟩, ⟨21, false⟩],
  [⟨10, false⟩, ⟨22, false⟩],
  [⟨11, false⟩, ⟨23, false⟩],
  [⟨9, false⟩, ⟨12, false⟩, ⟨24, false⟩],
  [⟨10, false⟩, ⟨13, false⟩, ⟨25, false⟩],
  [⟨11, false⟩, ⟨14, false⟩, ⟨26, false⟩],
  [⟨9, false⟩, ⟨15, false⟩, ⟨27, false⟩],
  [⟨10, false⟩, ⟨16, false⟩, ⟨28, false⟩],
  [⟨11, false⟩, ⟨17, false⟩, ⟨29, false⟩],
  [⟨9, false⟩, ⟨18, false⟩, ⟨30, false⟩],
  [⟨10, false⟩, ⟨19, false⟩, ⟨31, false⟩],
  [⟨11, false⟩, ⟨20, false⟩, ⟨32, false⟩],
  [⟨9, false⟩, ⟨21, false⟩, ⟨33, false⟩],
  [⟨10, false⟩, ⟨22, false⟩, ⟨34, false⟩],
  [⟨11, false⟩, ⟨23, false⟩, ⟨35, false⟩],
  [⟨9, false⟩, ⟨24, false⟩, ⟨36, false⟩],
  [⟨10, false⟩, ⟨25, false⟩, ⟨37, false⟩],
  [⟨11, false⟩, ⟨26, false⟩, ⟨38, false⟩],
  [⟨9, false⟩, ⟨27, false⟩, ⟨39, false⟩],
  [⟨10, false⟩, ⟨28, false⟩, ⟨40, false⟩],
  [⟨11, false⟩, ⟨29, false⟩, ⟨41, false⟩],
  [⟨12, false⟩, ⟨27, false⟩],
  [⟨13, false⟩, ⟨28, false⟩],
  [⟨14, false⟩, ⟨29, false⟩],
  [⟨12, false⟩, ⟨15, false⟩, ⟨30, false⟩],
  [⟨13, false⟩, ⟨16, false⟩, ⟨31, false⟩],
  [⟨14, false⟩, ⟨17, false⟩, ⟨32, false⟩],
  [⟨12, false⟩, ⟨18, false⟩, ⟨33, false⟩],
  [⟨13, false⟩, ⟨19, false⟩, ⟨34, false⟩],
  [⟨14, false⟩, ⟨20, false⟩, ⟨35, false⟩],
  [⟨12, false⟩, ⟨21, false⟩, ⟨36, false⟩],
  [⟨13, false⟩, ⟨22, false⟩, ⟨37, false⟩],
  [⟨14, false⟩, ⟨23, false⟩, ⟨38, false⟩],
  [⟨12, false⟩, ⟨24, false⟩, ⟨39, false⟩],
  [⟨13, false⟩, ⟨25, false⟩, ⟨40, false⟩],
  [⟨14, false⟩, ⟨26, false⟩, ⟨41, false⟩],
  [⟨15, false⟩, ⟨33, false⟩],
  [⟨16, false⟩, ⟨34, false⟩],
  [⟨17, false⟩, ⟨35, false⟩],
  [⟨15, false⟩, ⟨18, false⟩, ⟨36, false⟩],
  [⟨16, false⟩, ⟨19, false⟩, ⟨37, false⟩],
  [⟨17, false⟩, ⟨20, false⟩, ⟨38, false⟩],
  [⟨15, false⟩, ⟨21, false⟩, ⟨39, false⟩],
  [⟨16, false⟩, ⟨22, false⟩, ⟨40, false⟩],
  [⟨17, false⟩, ⟨23, false⟩, ⟨41, false⟩],
  [⟨18, false⟩, ⟨39, false⟩],
  [⟨19, false⟩, ⟨40, false⟩],
  [⟨20, false⟩, ⟨41, false⟩],
  [⟨0, true⟩],
  [⟨1, false⟩],
  [⟨4, false⟩, ⟨0, true⟩],
  [⟨7, false⟩, ⟨0, true⟩, ⟨3, true⟩],
  [⟨10, false⟩, ⟨0, true⟩, ⟨3, true⟩, ⟨6, true⟩],
  [⟨13, false⟩, ⟨0, true⟩, ⟨3, true⟩, ⟨6, true⟩, ⟨9, true⟩],
  [⟨16, false⟩, ⟨0, true⟩, ⟨3, true⟩, ⟨6, true⟩, ⟨9, true⟩, ⟨12, true⟩],
  [⟨19, false⟩, ⟨0, true⟩, ⟨3, true⟩, ⟨6, true⟩, ⟨9, true⟩, ⟨12, true⟩, ⟨15, true⟩],
  [⟨22, false⟩, ⟨0, true⟩, ⟨3, true⟩, ⟨6, true⟩, ⟨9, true⟩, ⟨12, true⟩, ⟨15, true⟩, ⟨18, true⟩],
  [⟨25, false⟩, ⟨0, true⟩, ⟨3, true⟩, ⟨6, true⟩, ⟨9, true⟩, ⟨12, true⟩, ⟨15, true⟩, ⟨18, true⟩, ⟨21, true⟩],
  [⟨28, false⟩, ⟨0, true⟩, ⟨3, true⟩, ⟨6, true⟩, ⟨9, true⟩, ⟨12, true⟩, ⟨15, true⟩, ⟨18, true⟩, ⟨21, true⟩, ⟨24, true⟩],
  [⟨31, false⟩, ⟨0, true⟩, ⟨3, true⟩, ⟨6, true⟩, ⟨9, true⟩, ⟨12, true⟩, ⟨15, true⟩, ⟨18, true⟩, ⟨21, true⟩, ⟨24, true⟩, ⟨27, true⟩],
  [⟨34, false⟩, ⟨0, true⟩, ⟨3, true⟩, ⟨6, true⟩, ⟨9, true⟩, ⟨12, true⟩, ⟨15, true⟩, ⟨18, true⟩, ⟨21, true⟩, ⟨24, true⟩, ⟨27, true⟩, ⟨30, true⟩],
  [⟨37, false⟩, ⟨0, true⟩, ⟨3, true⟩, ⟨6, true⟩, ⟨9, true⟩, ⟨12, true⟩, ⟨15, true⟩, ⟨18, true⟩, ⟨21, true⟩, ⟨24, true⟩, ⟨27, true⟩, ⟨30, true⟩, ⟨33, true⟩],
  [⟨40, false⟩, ⟨0, true⟩, ⟨3, true⟩, ⟨6, true⟩, ⟨9, true⟩, ⟨12, true⟩, ⟨15, true⟩, ⟨18, true⟩, ⟨21, true⟩, ⟨24, true⟩, ⟨27, true⟩, ⟨30, true⟩, ⟨33, true⟩, ⟨36, true⟩],
  [⟨2, false⟩],
  [⟨5, false⟩],
  [⟨8, false⟩, ⟨4, true⟩],
  [⟨11, false⟩, ⟨4, true⟩, ⟨7, true⟩],
  [⟨14, false⟩, ⟨4, true⟩, ⟨7, true⟩, ⟨10, true⟩],
  [⟨17, false⟩, ⟨4, true⟩, ⟨7, true⟩, ⟨10, true⟩, ⟨13, true⟩],
  [⟨20, false⟩, ⟨4, true⟩, ⟨7, true⟩, ⟨10, true⟩, ⟨13, true⟩, ⟨16, true⟩],
  [⟨23, false⟩, ⟨4, true⟩, ⟨7, true⟩, ⟨10, true⟩, ⟨13, true⟩, ⟨16, true⟩, ⟨19, true⟩],
  [⟨26, false⟩, ⟨4, true⟩, ⟨7, true⟩, ⟨10, true⟩, ⟨13, true⟩, ⟨16, true⟩, ⟨19, true⟩, ⟨22, true⟩],
  [⟨29, false⟩, ⟨4, true⟩, ⟨7, true⟩, ⟨10, true⟩, ⟨13, true⟩, ⟨16, true⟩, ⟨19, true⟩, ⟨22, true⟩, ⟨25, true⟩],
  [⟨32, false⟩, ⟨4, true⟩, ⟨7, true⟩, ⟨10, true⟩, ⟨13, true⟩, ⟨16, true⟩, ⟨19, true⟩, ⟨22, true⟩, ⟨25, true⟩, ⟨28, true⟩],
  [⟨35, false⟩, ⟨4, true⟩, ⟨7, true⟩, ⟨10, true⟩, ⟨13, true⟩, ⟨16, true⟩, ⟨19, true⟩, ⟨22, true⟩, ⟨25, true⟩, ⟨28, true⟩, ⟨31, true⟩],
  [⟨38, false⟩, ⟨4, true⟩, ⟨7, true⟩, ⟨10, true⟩, ⟨13, true⟩, ⟨16, true⟩, ⟨19, true⟩, ⟨22, true⟩, ⟨25, true⟩, ⟨28, true⟩, ⟨31, true⟩, ⟨34, true⟩],
  [⟨41, false⟩, ⟨4, true⟩, ⟨7, true⟩, ⟨10, true⟩, ⟨13, true⟩, ⟨16, true⟩, ⟨19, true⟩, ⟨22, true⟩, ⟨25, true⟩, ⟨28, true⟩, ⟨31, true⟩, ⟨34, true⟩, ⟨37, true⟩]
]

def schur_s3_n14_unsat_certified_steps : List (Clause × List UPHint) := [
  ([⟨20, true⟩, ⟨21, false⟩, ⟨26, true⟩], [UPHint.unit 203 ⟨0, true⟩, UPHint.unit 219 ⟨5, false⟩, UPHint.unit 56 ⟨3, false⟩, UPHint.unit 74 ⟨18, false⟩, UPHint.unit 77 ⟨24, false⟩, UPHint.unit 4 ⟨4, true⟩, UPHint.unit 24 ⟨19, true⟩, UPHint.unit 32 ⟨25, true⟩, UPHint.conflict 111]),
  ([⟨11, false⟩, ⟨14, false⟩, ⟨17, true⟩, ⟨20, true⟩], [UPHint.unit 204 ⟨0, true⟩, UPHint.unit 220 ⟨5, false⟩, UPHint.unit 158 ⟨23, false⟩, UPHint.unit 161 ⟨26, false⟩, UPHint.unit 179 ⟨29, false⟩, UPHint.unit 0 ⟨21, false⟩, UPHint.unit 57 ⟨3, false⟩, UPHint.unit 29 ⟨22, true⟩, UPHint.unit 5 ⟨4, true⟩, UPHint.unit 109 ⟨16, false⟩, UPHint.unit 115 ⟨28, false⟩, UPHint.unit 21 ⟨15, true⟩, UPHint.unit 37 ⟨27, true⟩, UPHint.unit 72 ⟨18, false⟩, UPHint.unit 81 ⟨24, false⟩, UPHint.unit 25 ⟨19, true⟩, UPHint.unit 33 ⟨25, true⟩, UPHint.conflict 112]),
  ([⟨11, false⟩, ⟨17, true⟩, ⟨19, false⟩, ⟨20, true⟩], [UPHint.unit 205 ⟨0, true⟩, UPHint.unit 221 ⟨5, false⟩, UPHint.unit 159 ⟨23, false⟩, UPHint.unit 0 ⟨14, false⟩, UPHint.unit 58 ⟨3, false⟩, UPHint.unit 6 ⟨4, true⟩, UPHint.unit 107 ⟨13, false⟩, UPHint.unit 18 ⟨12, true⟩, UPHint.unit 70 ⟨15, false⟩, UPHint.unit 22 ⟨16, true⟩, UPHint.unit 110 ⟨22, false⟩, UPHint.unit 197 ⟨37, false⟩, UPHint.unit 30 ⟨21, true⟩, UPHint.unit 1 ⟨26, true⟩, UPHint.unit 187 ⟨36, false⟩, UPHint.unit 174 ⟨38, false⟩, UPHint.conflict 50]),
  ([⟨8, false⟩, ⟨11, false⟩], [UPHint.unit 206 ⟨0, true⟩, UPHint.unit 133 ⟨17, false⟩, UPHint.unit 136 ⟨20, false⟩, UPHint.unit 223 ⟨4, true⟩, UPHint.unit 160 ⟨23, false⟩, UPHint.unit 0 ⟨19, false⟩, UPHint.unit 27 ⟨18, true⟩, UPHint.unit 77 ⟨21, false⟩, UPHint.unit 74 ⟨15, false⟩, UPHint.unit 31 ⟨22, true⟩, UPHint.unit 23 ⟨16, true⟩, UPHint.conflict 111]),
  ([⟨8, false⟩, ⟨9, false⟩, ⟨18, false⟩], [UPHint.unit 207 ⟨0, true⟩, UPHint.unit 134 ⟨17, false⟩, UPHint.unit 224 ⟨4, true⟩, UPHint.unit 159 ⟨21, false⟩, UPHint.unit 168 ⟨30, false⟩, UPHint.unit 75 ⟨15, false⟩, UPHint.unit 69 ⟨12, false⟩, UPHint.unit 24 ⟨16, true⟩, UPHint.unit 112 ⟨22, false⟩, UPHint.unit 32 ⟨23, true⟩, UPHint.unit 149 ⟨32, false⟩, UPHint.unit 140 ⟨14, false⟩, UPHint.unit 44 ⟨31, true⟩, UPHint.unit 20 ⟨13, true⟩, UPHint.conflict 184]),
  ([⟨8, false⟩, ⟨12, true⟩, ⟨16, false⟩, ⟨18, true⟩, ⟨21, true⟩], [UPHint.unit 208 ⟨0, true⟩, UPHint.unit 225 ⟨4, true⟩, UPHint.unit 113 ⟨22, false⟩, UPHint.unit 33 ⟨23, true⟩, UPHint.unit 150 ⟨32, false⟩, UPHint.unit 141 ⟨14, false⟩, UPHint.unit 21 ⟨13, true⟩, UPHint.unit 110 ⟨19, false⟩, UPHint.unit 182 ⟨28, false⟩, UPHint.unit 185 ⟨31, false⟩, UPHint.unit 29 ⟨20, true⟩, UPHint.unit 45 ⟨30, true⟩, UPHint.unit 147 ⟨29, false⟩, UPHint.unit 88 ⟨27, false⟩, UPHint.conflict 41]),
  ([⟨8, false⟩, ⟨13, false⟩, ⟨18, true⟩, ⟨27, true⟩], [UPHint.unit 226 ⟨4, true⟩, UPHint.unit 111 ⟨19, false⟩, UPHint.unit 183 ⟨28, false⟩, UPHint.unit 42 ⟨29, true⟩, UPHint.unit 30 ⟨20, true⟩, UPHint.conflict 148]),
  ([⟨8, false⟩], [UPHint.unit 210 ⟨0, true⟩, UPHint.unit 137 ⟨17, false⟩, UPHint.unit 227 ⟨4, true⟩, UPHint.unit 3 ⟨11, false⟩, UPHint.unit 103 ⟨10, false⟩, UPHint.unit 19 ⟨9, true⟩, UPHint.unit 162 ⟨21, false⟩, UPHint.unit 2 ⟨18, false⟩, UPHint.unit 72 ⟨12, false⟩, UPHint.unit 1 ⟨16, false⟩, UPHint.unit 27 ⟨15, true⟩, UPHint.unit 168 ⟨27, false⟩, UPHint.unit 0 ⟨13, false⟩, UPHint.unit 23 ⟨14, true⟩, UPHint.unit 185 ⟨29, false⟩, UPHint.unit 143 ⟨23, false⟩, UPHint.unit 43 ⟨28, true⟩, UPHint.unit 35 ⟨22, true⟩, UPHint.conflict 121]),
  ([⟨15, false⟩, ⟨20, false⟩, ⟨22, false⟩, ⟨27, false⟩], [UPHint.unit 211 ⟨0, true⟩, UPHint.unit 0 ⟨8, false⟩, UPHint.unit 136 ⟨6, false⟩, UPHint.unit 164 ⟨10, false⟩, UPHint.unit 91 ⟨30, false⟩, UPHint.unit 169 ⟨9, false⟩, UPHint.unit 16 ⟨7, true⟩, UPHint.unit 20 ⟨11, true⟩, UPHint.unit 152 ⟨31, false⟩, UPHint.unit 174 ⟨32, false⟩, UPHint.conflict 48]),
  ([⟨14, false⟩, ⟨16, true⟩, ⟨20, false⟩, ⟨22, false⟩], [UPHint.unit 212 ⟨0, true⟩, UPHint.unit 228 ⟨5, false⟩, UPHint.unit 1 ⟨8, false⟩, UPHint.unit 187 ⟨29, false⟩, UPHint.unit 65 ⟨3, false⟩, UPHint.unit 13 ⟨4, true⟩, UPHint.unit 123 ⟨28, false⟩, UPHint.unit 45 ⟨27, true⟩, UPHint.unit 92 ⟨30, false⟩, UPHint.unit 0 ⟨15, false⟩, UPHint.unit 29 ⟨17, true⟩, UPHint.unit 190 ⟨32, false⟩, UPHint.unit 205 ⟨38, false⟩, UPHint.unit 49 ⟨31, true⟩, UPHint.unit 132 ⟨37, false⟩, UPHint.unit 153 ⟨7, false⟩, UPHint.unit 57 ⟨36, true⟩, UPHint.unit 17 ⟨6, true⟩, UPHint.conflict 158]),
  ([⟨14, true⟩, ⟨22, false⟩, ⟨27, false⟩, ⟨38, true⟩], [UPHint.unit 2 ⟨8, false⟩, UPHint.unit 186 ⟨12, false⟩, UPHint.unit 26 ⟨13, true⟩, UPHint.unit 145 ⟨7, false⟩, UPHint.unit 196 ⟨37, false⟩, UPHint.unit 18 ⟨6, true⟩, UPHint.unit 58 ⟨36, true⟩, UPHint.conflict 159]),
  ([⟨9, false⟩, ⟨14, true⟩, ⟨22, false⟩], [UPHint.unit 214 ⟨0, true⟩, UPHint.unit 230 ⟨5, false⟩, UPHint.unit 3 ⟨8, false⟩, UPHint.unit 106 ⟨3, false⟩, UPHint.unit 73 ⟨6, false⟩, UPHint.unit 76 ⟨12, false⟩, UPHint.unit 15 ⟨4, true⟩, UPHint.unit 19 ⟨7, true⟩, UPHint.unit 27 ⟨13, true⟩, UPHint.conflict 110]),
  ([⟨14, true⟩, ⟨15, false⟩], [UPHint.unit 215 ⟨0, true⟩, UPHint.unit 231 ⟨5, false⟩, UPHint.unit 4 ⟨8, false⟩, UPHint.unit 140 ⟨6, false⟩, UPHint.unit 80 ⟨12, false⟩, UPHint.unit 68 ⟨3, false⟩, UPHint.unit 20 ⟨7, true⟩, UPHint.unit 28 ⟨13, true⟩, UPHint.unit 16 ⟨4, true⟩, UPHint.conflict 111]),
  ([⟨16, true⟩, ⟨20, false⟩, ⟨22, false⟩], [UPHint.unit 216 ⟨0, true⟩, UPHint.unit 232 ⟨5, false⟩, UPHint.unit 3 ⟨14, false⟩, UPHint.unit 169 ⟨10, false⟩, UPHint.unit 1 ⟨9, false⟩, UPHint.unit 69 ⟨3, false⟩, UPHint.unit 0 ⟨15, false⟩, UPHint.unit 25 ⟨11, true⟩, UPHint.unit 17 ⟨4, true⟩, UPHint.unit 33 ⟨17, true⟩, UPHint.unit 176 ⟨29, false⟩, UPHint.unit 127 ⟨28, false⟩, UPHint.unit 209 ⟨38, false⟩, UPHint.unit 49 ⟨27, true⟩, UPHint.conflict 2]),
  ([⟨13, true⟩, ⟨14, true⟩, ⟨16, true⟩, ⟨22, false⟩], [UPHint.unit 217 ⟨0, true⟩, UPHint.unit 233 ⟨5, false⟩, UPHint.unit 30 ⟨12, true⟩, UPHint.unit 1 ⟨15, false⟩, UPHint.unit 170 ⟨10, false⟩, UPHint.unit 2 ⟨9, false⟩, UPHint.unit 70 ⟨3, false⟩, UPHint.unit 190 ⟨27, false⟩, UPHint.unit 34 ⟨17, true⟩, UPHint.unit 26 ⟨11, true⟩, UPHint.unit 18 ⟨4, true⟩, UPHint.unit 177 ⟨29, false⟩, UPHint.unit 128 ⟨28, false⟩, UPHint.conflict 50]),
  ([⟨16, true⟩, ⟨18, true⟩, ⟨22, false⟩], [UPHint.unit 218 ⟨0, true⟩, UPHint.unit 234 ⟨5, false⟩, UPHint.unit 1 ⟨20, false⟩, UPHint.unit 39 ⟨19, true⟩, UPHint.unit 171 ⟨10, false⟩, UPHint.unit 71 ⟨3, false⟩, UPHint.unit 216 ⟨40, false⟩, UPHint.unit 19 ⟨4, true⟩, UPHint.unit 129 ⟨28, false⟩, UPHint.unit 120 ⟨13, false⟩, UPHint.unit 126 ⟨25, false⟩, UPHint.unit 0 ⟨14, true⟩, UPHint.unit 193 ⟨29, false⟩, UPHint.unit 51 ⟨27, true⟩, UPHint.unit 95 ⟨24, false⟩, UPHint.unit 47 ⟨26, true⟩, UPHint.unit 205 ⟨41, false⟩, UPHint.unit 175 ⟨11, false⟩, UPHint.unit 67 ⟨39, true⟩, UPHint.unit 27 ⟨9, true⟩, UPHint.conflict 188]),
  ([⟨7, false⟩, ⟨9, false⟩, ⟨14, false⟩, ⟨16, true⟩, ⟨23, false⟩, ⟨27, false⟩], [UPHint.unit 219 ⟨0, true⟩, UPHint.unit 177 ⟨15, false⟩, UPHint.unit 189 ⟨39, false⟩, UPHint.unit 99 ⟨30, false⟩, UPHint.unit 36 ⟨17, true⟩, UPHint.unit 215 ⟨41, false⟩, UPHint.unit 197 ⟨32, false⟩, UPHint.unit 68 ⟨40, true⟩, UPHint.unit 56 ⟨31, true⟩, UPHint.conflict 169]),
  ([⟨16, true⟩, ⟨18, true⟩, ⟨21, true⟩], [UPHint.unit 220 ⟨0, true⟩, UPHint.unit 236 ⟨5, false⟩, UPHint.unit 9 ⟨8, false⟩, UPHint.unit 1 ⟨22, false⟩, UPHint.unit 73 ⟨3, false⟩, UPHint.unit 45 ⟨23, true⟩, UPHint.unit 21 ⟨4, true⟩, UPHint.unit 174 ⟨11, false⟩, UPHint.unit 113 ⟨10, false⟩, UPHint.unit 29 ⟨9, true⟩, UPHint.unit 79 ⟨6, false⟩, UPHint.unit 82 ⟨12, false⟩, UPHint.unit 25 ⟨7, true⟩, UPHint.unit 116 ⟨13, false⟩, UPHint.unit 33 ⟨14, true⟩, UPHint.unit 195 ⟨29, false⟩, UPHint.unit 204 ⟨38, false⟩, UPHint.unit 0 ⟨27, false⟩, UPHint.unit 53 ⟨28, true⟩, UPHint.unit 137 ⟨34, false⟩, UPHint.unit 167 ⟨37, false⟩, UPHint.unit 158 ⟨19, false⟩, UPHint.unit 65 ⟨36, true⟩, UPHint.unit 41 ⟨20, true⟩, UPHint.unit 106 ⟨33, false⟩, UPHint.unit 201 ⟨35, false⟩, UPHint.conflict 61]),
  ([⟨18, true⟩, ⟨21, true⟩], [UPHint.unit 221 ⟨0, true⟩, UPHint.unit 237 ⟨5, false⟩, UPHint.unit 10 ⟨8, false⟩, UPHint.unit 0 ⟨16, true⟩, UPHint.unit 74 ⟨3, false⟩, UPHint.unit 147 ⟨7, false⟩, UPHint.unit 22 ⟨4, true⟩, UPHint.unit 26 ⟨6, true⟩, UPHint.unit 114 ⟨10, false⟩, UPHint.unit 126 ⟨22, false⟩, UPHint.unit 80 ⟨9, false⟩, UPHint.unit 46 ⟨23, true⟩, UPHint.unit 30 ⟨11, true⟩, UPHint.conflict 175]),
  ([⟨11, false⟩, ⟨14, false⟩, ⟨21, false⟩], [UPHint.unit 222 ⟨0, true⟩, UPHint.unit 238 ⟨5, false⟩, UPHint.unit 179 ⟨26, false⟩, UPHint.unit 197 ⟨29, false⟩, UPHint.unit 96 ⟨24, false⟩, UPHint.unit 75 ⟨3, false⟩, UPHint.unit 18 ⟨20, true⟩, UPHint.unit 51 ⟨25, true⟩, UPHint.unit 23 ⟨4, true⟩, UPHint.unit 203 ⟨35, false⟩, UPHint.unit 185 ⟨32, false⟩, UPHint.unit 136 ⟨31, false⟩, UPHint.unit 59 ⟨30, true⟩, UPHint.unit 105 ⟨33, false⟩, UPHint.unit 102 ⟨27, false⟩, UPHint.unit 63 ⟨34, true⟩, UPHint.unit 55 ⟨28, true⟩, UPHint.conflict 139]),
  ([⟨11, false⟩, ⟨17, false⟩, ⟨18, true⟩, ⟨27, true⟩], [UPHint.unit 12 ⟨8, false⟩, UPHint.unit 183 ⟨29, false⟩, UPHint.unit 1 ⟨21, true⟩, UPHint.unit 56 ⟨28, true⟩, UPHint.unit 0 ⟨14, false⟩, UPHint.unit 197 ⟨13, false⟩, UPHint.unit 36 ⟨12, true⟩, UPHint.unit 154 ⟨6, false⟩, UPHint.unit 205 ⟨36, false⟩, UPHint.unit 28 ⟨7, true⟩, UPHint.unit 170 ⟨37, false⟩, UPHint.unit 161 ⟨19, false⟩, UPHint.unit 68 ⟨38, true⟩, UPHint.unit 44 ⟨20, true⟩, UPHint.conflict 216]),
  ([⟨11, false⟩, ⟨16, false⟩, ⟨18, true⟩], [UPHint.unit 13 ⟨8, false⟩, UPHint.unit 150 ⟨7, false⟩, UPHint.unit 2 ⟨21, true⟩, UPHint.unit 242 ⟨4, true⟩, UPHint.unit 29 ⟨6, true⟩, UPHint.unit 1 ⟨14, false⟩, UPHint.unit 155 ⟨12, false⟩, UPHint.unit 164 ⟨30, false⟩, UPHint.unit 37 ⟨13, true⟩, UPHint.unit 126 ⟨19, false⟩, UPHint.unit 201 ⟨31, false⟩, UPHint.unit 45 ⟨20, true⟩, UPHint.unit 61 ⟨32, true⟩, UPHint.conflict 187]),
  ([⟨18, true⟩], [UPHint.unit 225 ⟨0, true⟩, UPHint.unit 241 ⟨5, false⟩, UPHint.unit 14 ⟨8, false⟩, UPHint.unit 3 ⟨21, true⟩, UPHint.unit 78 ⟨3, false⟩, UPHint.unit 177 ⟨9, false⟩, UPHint.unit 26 ⟨4, true⟩, UPHint.unit 118 ⟨10, false⟩, UPHint.unit 34 ⟨11, true⟩, UPHint.unit 0 ⟨16, false⟩, UPHint.unit 2 ⟨14, false⟩, UPHint.unit 9 ⟨15, false⟩, UPHint.unit 42 ⟨17, true⟩, UPHint.unit 1 ⟨27, true⟩, UPHint.unit 105 ⟨30, false⟩, UPHint.unit 198 ⟨12, false⟩, UPHint.unit 38 ⟨13, true⟩, UPHint.unit 127 ⟨19, false⟩, UPHint.unit 121 ⟨7, false⟩, UPHint.unit 46 ⟨20, true⟩, UPHint.unit 30 ⟨6, true⟩, UPHint.unit 188 ⟨32, false⟩, UPHint.unit 218 ⟨38, false⟩, UPHint.unit 171 ⟨36, false⟩, UPHint.unit 62 ⟨31, true⟩, UPHint.unit 70 ⟨37, true⟩, UPHint.conflict 145]),
  ([⟨14, true⟩, ⟨27, false⟩], [UPHint.unit 226 ⟨0, true⟩, UPHint.unit 242 ⟨5, false⟩, UPHint.unit 15 ⟨8, false⟩, UPHint.unit 0 ⟨18, true⟩, UPHint.unit 199 ⟨12, false⟩, UPHint.unit 79 ⟨3, false⟩, UPHint.unit 163 ⟨6, false⟩, UPHint.unit 39 ⟨13, true⟩, UPHint.unit 27 ⟨4, true⟩, UPHint.unit 31 ⟨7, true⟩, UPHint.conflict 122]),
  ([⟨13, false⟩, ⟨27, true⟩], [UPHint.unit 227 ⟨0, true⟩, UPHint.unit 243 ⟨5, false⟩, UPHint.unit 16 ⟨8, false⟩, UPHint.unit 1 ⟨18, true⟩, UPHint.unit 201 ⟨28, false⟩, UPHint.unit 60 ⟨29, true⟩, UPHint.unit 80 ⟨3, false⟩, UPHint.unit 98 ⟨21, false⟩, UPHint.unit 95 ⟨15, false⟩, UPHint.unit 28 ⟨4, true⟩, UPHint.unit 120 ⟨10, false⟩, UPHint.unit 123 ⟨7, false⟩, UPHint.unit 32 ⟨6, true⟩, UPHint.unit 86 ⟨9, false⟩, UPHint.unit 36 ⟨11, true⟩, UPHint.unit 181 ⟨23, false⟩, UPHint.unit 187 ⟨17, false⟩, UPHint.unit 52 ⟨22, true⟩, UPHint.unit 44 ⟨16, true⟩, UPHint.conflict 132]),
  ([⟨14, true⟩], [UPHint.unit 228 ⟨0, true⟩, UPHint.unit 244 ⟨5, false⟩, UPHint.unit 2 ⟨18, true⟩, UPHint.unit 1 ⟨27, false⟩, UPHint.unit 81 ⟨3, false⟩, UPHint.unit 99 ⟨21, false⟩, UPHint.unit 0 ⟨13, false⟩, UPHint.unit 29 ⟨4, true⟩, UPHint.unit 41 ⟨12, true⟩, UPHint.unit 121 ⟨10, false⟩, UPHint.unit 90 ⟨9, false⟩, UPHint.unit 37 ⟨11, true⟩, UPHint.unit 182 ⟨23, false⟩, UPHint.unit 53 ⟨22, true⟩, UPHint.unit 10 ⟨16, true⟩, UPHint.conflict 133]),
  ([⟨28, false⟩], [UPHint.unit 229 ⟨0, true⟩, UPHint.unit 245 ⟨5, false⟩, UPHint.unit 18 ⟨8, false⟩, UPHint.unit 3 ⟨18, true⟩, UPHint.unit 0 ⟨14, true⟩, UPHint.unit 82 ⟨3, false⟩, UPHint.unit 100 ⟨21, false⟩, UPHint.unit 97 ⟨15, false⟩, UPHint.unit 30 ⟨4, true⟩, UPHint.unit 122 ⟨10, false⟩, UPHint.unit 140 ⟨22, false⟩, UPHint.unit 146 ⟨34, false⟩, UPHint.unit 54 ⟨23, true⟩, UPHint.unit 183 ⟨11, false⟩, UPHint.unit 213 ⟨38, false⟩, UPHint.unit 38 ⟨9, true⟩, UPHint.unit 88 ⟨6, false⟩, UPHint.unit 34 ⟨7, true⟩, UPHint.unit 155 ⟨16, false⟩, UPHint.unit 176 ⟨37, false⟩, UPHint.unit 46 ⟨17, true⟩, UPHint.unit 74 ⟨36, true⟩, UPHint.unit 219 ⟨35, false⟩, UPHint.unit 115 ⟨33, false⟩, UPHint.conflict 70]),
  ([], [UPHint.unit 230 ⟨0, true⟩, UPHint.unit 19 ⟨8, false⟩, UPHint.unit 4 ⟨18, true⟩, UPHint.unit 1 ⟨14, true⟩, UPHint.unit 0 ⟨28, false⟩, UPHint.unit 101 ⟨21, false⟩, UPHint.unit 227 ⟨39, false⟩, UPHint.unit 98 ⟨15, false⟩, UPHint.unit 205 ⟨29, false⟩, UPHint.unit 63 ⟨27, true⟩, UPHint.unit 110 ⟨30, false⟩, UPHint.unit 167 ⟨6, false⟩, UPHint.unit 35 ⟨7, true⟩, UPHint.unit 156 ⟨16, false⟩, UPHint.unit 47 ⟨17, true⟩, UPHint.unit 208 ⟨32, false⟩, UPHint.unit 67 ⟨31, true⟩, UPHint.unit 171 ⟨22, false⟩, UPHint.unit 180 ⟨40, false⟩, UPHint.unit 55 ⟨23, true⟩, UPHint.unit 79 ⟨41, true⟩, UPHint.conflict 226])
]

theorem schur_s3_n14_unsat_certified : ¬ Satisfiable schur_s3_n14_unsat_certified_formula :=
  checkHintedRUP_unsat_sound (F := schur_s3_n14_unsat_certified_formula) (steps := schur_s3_n14_unsat_certified_steps) rfl

/-- BB5-class 2-adic even-invariant counter machine certified non-halting. -/
def bb5_even_invariant_non_halting_machine : FiniteModMachine := {
  divisor := 2,
  rules := [
    { mul := 4, add := 0, deltaB := 1, isHalt := false },
    { mul := 3, add := (-1 : Int), deltaB := (-1 : Int), isHalt := false }
  ]
}

def bb5_even_invariant_non_halting_inv : List Int := [0]

theorem bb5_even_invariant_non_halting :
    ∀ n : Nat,
      let st := fmIterState bb5_even_invariant_non_halting_machine n (6, 0)
      fmIsHalt bb5_even_invariant_non_halting_machine st.1 = false ∧ 0 ≤ st.2 :=
  checkModNonHaltingCert_sound bb5_even_invariant_non_halting_machine 2 6 0 0 bb5_even_invariant_non_halting_inv rfl

/-- BB6-class 3-adic closed-attractor counter machine certified non-halting. -/
def bb6_triadic_attractor_non_halting_machine : FiniteModMachine := {
  divisor := 3,
  rules := [
    { mul := 6, add := 0, deltaB := 1, isHalt := false },
    { mul := 6, add := 3, deltaB := 2, isHalt := false },
    { mul := 3, add := 3, deltaB := (-1 : Int), isHalt := false }
  ]
}

def bb6_triadic_attractor_non_halting_inv : List Int := [0, 1]

theorem bb6_triadic_attractor_non_halting :
    ∀ n : Nat,
      let st := fmIterState bb6_triadic_attractor_non_halting_machine n (7, 0)
      fmIsHalt bb6_triadic_attractor_non_halting_machine st.1 = false ∧ 0 ≤ st.2 :=
  checkModNonHaltingCert_sound bb6_triadic_attractor_non_halting_machine 3 7 0 0 bb6_triadic_attractor_non_halting_inv rfl

/-- Delayed-entry (entryStep=2) 2-adic counter machine certified non-halting. -/
def bb6_delayed_entry_non_halting_machine : FiniteModMachine := {
  divisor := 2,
  rules := [
    { mul := 4, add := 0, deltaB := 1, isHalt := false },
    { mul := 3, add := (-1 : Int), deltaB := (-1 : Int), isHalt := false }
  ]
}

def bb6_delayed_entry_non_halting_inv : List Int := [0]

theorem bb6_delayed_entry_non_halting :
    ∀ n : Nat,
      let st := fmIterState bb6_delayed_entry_non_halting_machine n (5, 2)
      fmIsHalt bb6_delayed_entry_non_halting_machine st.1 = false ∧ 0 ≤ st.2 :=
  checkModNonHaltingCert_sound bb6_delayed_entry_non_halting_machine 2 5 2 2 bb6_delayed_entry_non_halting_inv rfl

end VLMath.Examples.Stage30WitnessCertificates
