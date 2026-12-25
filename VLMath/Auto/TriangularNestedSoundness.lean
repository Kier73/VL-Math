/-!
# Core Lean 4.36.0 Soundness Certificate for Recursive Scale-2 RG on Triangular Nested Loops

Pure Core Lean 4.36.0 (zero Mathlib imports, zero `sorry`, zero `native_decide`, zero float axioms).
Proves both:
  1. Scale-1 inner virtual layer: `innerSum i i = (i + 1) * (3 * i + 2) / 2`.
  2. Scale-2 outer virtual layer: `outerExec m = m * m * (m + 1) / 2`.
  3. Exact degree-2 cycle count formula for the triangular nested bytecode program.
-/

namespace VLMath.Auto.TriangularNested

/-- Exact 1-outer-iteration inner-loop accumulation: `∑_{j=0}^{i} (i + j + 1)`. -/
def innerSum : Nat → Nat → Nat
  | i, 0     => i + 1
  | i, j + 1 => innerSum i j + (i + (j + 1) + 1)

/-- Closed form of the Scale-1 inner Virtual Layer: `(i + 1) * (3 * i + 2) / 2`. -/
def innerClosed (i : Nat) : Nat := (i + 1) * (3 * i + 2) / 2

/-- Recursive outer-loop execution over `m` iterations (starting from `i = 0`). -/
def outerExec : Nat → Nat
  | 0     => 0
  | m + 1 => outerExec m + innerSum m m

/-- Closed form of the Scale-2 outer Virtual Layer: `m^2 * (m + 1) / 2`. -/
def outerWarp (m : Nat) : Nat := m * m * (m + 1) / 2

/-- Exact cycle count execution of the triangular nested bytecode loop (5 cycles/outer + 5*(i+1) cycles/inner). -/
def outerCycles : Nat → Nat
  | 0     => 0
  | m + 1 => outerCycles m + 5 + 5 * (m + 1)

/-- Closed form of Scale-2 cycle count warp: `5 * m + 5 * (m * (m + 1) / 2)`. -/
def outerCyclesWarp (m : Nat) : Nat := 5 * m + 5 * (m * (m + 1) / 2)

private theorem even_inner_num (i : Nat) : ((i + 1) * (3 * i + 2)) % 2 = 0 := by
  have h := Nat.mod_two_eq_zero_or_one i
  rcases h with h0 | h1
  · have : 3 * i + 2 = 2 * (3 * (i / 2) + 1) := by omega
    rw [this, ← Nat.mul_assoc, Nat.mul_comm (i + 1) 2, Nat.mul_assoc]
    omega
  · have : i + 1 = 2 * (i / 2 + 1) := by omega
    rw [this, Nat.mul_assoc]
    omega

private theorem even_outer_num (m : Nat) : (m * m * (m + 1)) % 2 = 0 := by
  have h := Nat.mod_two_eq_zero_or_one m
  rcases h with h0 | h1
  · have : m = 2 * (m / 2) := by omega
    rw [this]
    have hmul : 2 * (m / 2) * (2 * (m / 2)) * (2 * (m / 2) + 1) =
                2 * ((m / 2) * (2 * (m / 2)) * (2 * (m / 2) + 1)) := by
      simp [Nat.mul_assoc]
    rw [hmul]
    omega
  · have : m + 1 = 2 * (m / 2 + 1) := by omega
    rw [this, Nat.mul_comm (m * m) (2 * (m / 2 + 1)), Nat.mul_assoc]
    omega

private theorem even_tri_num (m : Nat) : (m * (m + 1)) % 2 = 0 := by
  have h := Nat.mod_two_eq_zero_or_one m
  rcases h with h0 | h1
  · have : m = 2 * (m / 2) := by omega
    rw [this, Nat.mul_assoc]
    omega
  · have : m + 1 = 2 * (m / 2 + 1) := by omega
    rw [this, Nat.mul_comm m (2 * (m / 2 + 1)), Nat.mul_assoc]
    omega

private theorem innerSum_aux (i j : Nat) :
    2 * innerSum i j = (j + 1) * (2 * i + j + 2) := by
  induction j with
  | zero =>
      unfold innerSum
      omega
  | succ k ih =>
      unfold innerSum
      rw [Nat.mul_add, ih]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega

/-- Scale-1 inner virtual layer soundness: `innerSum i i = (i + 1) * (3 * i + 2) / 2`. -/
theorem innerSum_eq_closed (i : Nat) : innerSum i i = innerClosed i := by
  unfold innerClosed
  have h1 := innerSum_aux i i
  have h2 : 2 * i + i + 2 = 3 * i + 2 := by omega
  rw [h2] at h1
  omega

/-- Scale-2 outer virtual layer soundness: for ALL `m : Nat`, `outerExec m = m^2 * (m + 1) / 2`. -/
theorem outerWarp_sound (m : Nat) : outerExec m = outerWarp m := by
  induction m with
  | zero => rfl
  | succ n ih =>
      show outerExec n + innerSum n n = outerWarp (n + 1)
      rw [ih, innerSum_eq_closed]
      unfold outerWarp innerClosed
      have hE1 := even_outer_num n
      have hE2 := even_inner_num n
      have hE3 := even_outer_num (n + 1)
      have h3 : n * (3 * n) = 3 * (n * n) := by
        rw [Nat.mul_left_comm]
      have hAlg : (n + 1) * (n + 1) * (n + 1 + 1) = n * n * (n + 1) + (n + 1) * (3 * n + 2) := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, h3]
        omega
      omega

/-- Scale-2 exact cycle-count warp soundness for ALL `m : Nat`. -/
theorem outerCyclesWarp_sound (m : Nat) : outerCycles m = outerCyclesWarp m := by
  induction m with
  | zero => rfl
  | succ n ih =>
      show outerCycles n + 5 + 5 * (n + 1) = outerCyclesWarp (n + 1)
      rw [ih]
      unfold outerCyclesWarp
      have hE1 := even_tri_num n
      have hE2 := even_tri_num (n + 1)
      have hAlg : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      omega

end VLMath.Auto.TriangularNested
