/-!
# Auto-Emitted Core Lean 4.36.0 Soundness Certificate for Chrono-Rosetta Loop Virtual Layers

Pure Core Lean 4.36.0 (zero Mathlib imports, zero `sorry`, zero `native_decide`, zero float axioms).
Certifies:
  1. Mass conservation law `r1 + r2 + r3` of the discovered `Z_AFFINE` fiber for all `k : Nat`.
  2. Closed-form `O(1)` time-warp soundness `zStepIter k s = zWarp k s` for all `k : Nat`.
  3. Exact 4-bit nibble-rotate GF(2) XOR-parity conservation.
-/

namespace VLMath.Auto.ChronoVLLoop

structure ZFiberState where
  r1 : Int
  r2 : Int
  r3 : Int
  deriving DecidableEq

/-- Exact 1-step Virtual-Layer transition discovered from raw bytecode loop. -/
def zStep (s : ZFiberState) : ZFiberState :=
  { r1 := s.r1 + s.r2
    r2 := s.r2 + 1
    r3 := s.r3 - s.r2 - 1 }

/-- Exact k-step iteration of `zStep` (pure core Lean, zero Mathlib). -/
def zStepIter : Nat → ZFiberState → ZFiberState
  | 0, s => s
  | k + 1, s => zStepIter k (zStep s)

/-- Exact closed-form k-step Time-Warp formula: `r1_k = r1 + k*r2 + k*(k-1)/2`. -/
def zWarp (k : Nat) (s : ZFiberState) : ZFiberState :=
  let ki : Int := (k : Int)
  let tri : Int := ki * (ki - 1) / 2
  { r1 := s.r1 + ki * s.r2 + tri
    r2 := s.r2 + ki
    r3 := s.r3 - ki * s.r2 - tri - ki }

/-- Discovered `Z_AFFINE` conservation law `w = [1, 1, 1]` preserved on every step. -/
theorem zStep_conserves_mass (s : ZFiberState) :
    (zStep s).r1 + (zStep s).r2 + (zStep s).r3 = s.r1 + s.r2 + s.r3 := by
  simp only [zStep]
  omega

/-- Inductive k-step mass conservation for ALL `k : Nat`. -/
theorem zStep_iter_conserves_mass (k : Nat) (s : ZFiberState) :
    (zStepIter k s).r1 + (zStepIter k s).r2 + (zStepIter k s).r3 = s.r1 + s.r2 + s.r3 := by
  induction k generalizing s with
  | zero => rfl
  | succ n ih =>
      simp only [zStepIter]
      rw [ih (zStep s)]
      exact zStep_conserves_mass s

private theorem tri_succ (n : Nat) :
    ((n + 1 : Nat) : Int) * (((n + 1 : Nat) : Int) - 1) / 2 =
    ((n : Int) * ((n : Int) - 1) / 2) + (n : Int) := by
  have h1 : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
  rw [h1]
  have h2 : ((n : Int) + 1) * (((n : Int) + 1) - 1) = (n : Int) * ((n : Int) - 1) + 2 * (n : Int) := by
    have ha : ((n : Int) + 1) - 1 = (n : Int) := by omega
    rw [ha, Int.add_mul, Int.mul_sub, Int.mul_one, Int.one_mul]
    omega
  rw [h2, Int.add_mul_ediv_left _ _ (by omega : (2 : Int) ≠ 0)]

/-- Main soundness theorem: for ALL `k : Nat`, `zStepIter k s = zWarp k s` (0-bit exact). -/
theorem zWarp_sound (k : Nat) (s : ZFiberState) :
    zStepIter k s = zWarp k s := by
  induction k generalizing s with
  | zero =>
      simp [zStepIter, zWarp]
  | succ n ih =>
      simp only [zStepIter]
      rw [ih (zStep s)]
      unfold zWarp zStep
      have htri := tri_succ n
      have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      have hmulL : ((n + 1 : Nat) : Int) * s.r2 = (n : Int) * s.r2 + s.r2 := by
        rw [hcast, Int.add_mul, Int.one_mul]
      have hmulR : (n : Int) * (s.r2 + 1) = (n : Int) * s.r2 + (n : Int) := by
        rw [Int.mul_add, Int.mul_one]
      simp only
      congr 1 <;> omega

/-- Exact 4-bit nibble-rotate GF(2) parity conservation. -/
def rol4 (b0 b1 b2 b3 : Bool) : Bool × Bool × Bool × Bool := (b3, b0, b1, b2)

theorem rol4_conserves_xor_parity (b0 b1 b2 b3 : Bool) :
    let (c0, c1, c2, c3) := rol4 b0 b1 b2 b3
    xor (xor c0 c1) (xor c2 c3) = xor (xor b0 b1) (xor b2 b3) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

end VLMath.Auto.ChronoVLLoop
