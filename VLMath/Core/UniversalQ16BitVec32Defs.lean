import VLMath.Core.UniversalQ16TransformerDefs

/-!
# Shared Definitions for Int32 / BitVec32 No-Overflow & Block-Diagonal Q16 Orthogonality

Pure core Lean 4.36.0 (zero Mathlib, zero `sorry`, zero custom axioms).
Bridges the unbounded `Int` proofs in `UniversalQ16TransformerSoundness` to the exact
32-bit signed two's-complement hardware semantics of `universal_q16_rup_core.v`,
Rust `vl-core::q16_rup`, and 0-import `vl_wasm.wasm`.
-/

namespace VLMath

namespace Phase1Hardening

open UniversalQ16

/-- Exact 32-bit signed two's-complement minimum `-2^31`. -/
def i32Min : Int := -2147483648

/-- Exact 32-bit signed two's-complement maximum `2^31 - 1`. -/
def i32Max : Int := 2147483647

/-- Exact 32-bit modulus `2^32`. -/
def i32Mod : Int := 4294967296

/-- Predicate asserting an integer lies strictly inside signed 32-bit two's-complement range. -/
def InI32 (x : Int) : Prop := i32Min ≤ x ∧ x ≤ i32Max

/-- Signed 32-bit two's-complement wrapping operator (exact Verilog `signed [31:0]` / Rust `i32::wrapping_*`). -/
def wrapI32 (x : Int) : Int := ((x + 2147483648) % i32Mod) - 2147483648

/-- Continuous Q16.16 unit-interval state invariant `∀ l, 0 ≤ a l ≤ 65536` (covers both boolean and fractional states). -/
def InQ16UnitRange (a : Nat → Int) : Prop :=
  ∀ l, 0 ≤ a l ∧ a l ≤ q16One

/-- Exact integer inner product for arbitrary-length Q16.16 vectors. -/
def intDot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + intDot xs ys

/-- Exact Q16.16 arithmetic right shift by 16 (`>> 16` = floor division by `2^16 = 65536`). -/
def q16Shift16 (acc : Int) : Int := Int.fdiv acc q16One

end Phase1Hardening

end VLMath
