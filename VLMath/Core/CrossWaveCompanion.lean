import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic

/-!
# Cross-Wave Innovation, Obstruction Refusal, Koopman & Companion-Matrix Lift Soundness

Formally certifies the exact algebraic invariants underlying the Stage 20 Cross-Wave Bridge
and Nonlinear Boolean ANF-Koopman Lift across `In-Formation-Space`, `Intelligent-Emulation`,
`temp`, and `The Virtual Layer`:

1. **Right-Kernel Innovation Soundness (`right_kernel_innovation_outside_row_span`):**
   If $v \in F^n$ annihilates every previously admitted row $A_i$ ($\langle A_i, v \rangle = 0$)
   and $\langle r_{\text{new}}, v \rangle \neq 0$, then $r_{\text{new}}$ does not lie in
   $\operatorname{RowSpan}(A)$.
2. **Global Constraint Obstruction Soundness (`obstruction_witness_refutes_existence`):**
   If $\sum_i \lambda_i A_{i,j} = 0$ for all $j$ while $\sum_i \lambda_i b_i \neq 0$, then
   $A x = b$ has no solution $x \in F^n$.
3. **Exact Koopman / Companion Intertwining for Arbitrary Horizons (`koopman_lift_iterated_commutation`):**
   If $\Phi \circ T = K \circ \Phi$ and $\pi \circ \Phi = h$, then for all $N \in \mathbb{N}$,
   $\pi(K^{[N]}(\Phi(x))) = h(T^{[N]}(x))$.
4. **Companion-Matrix Bit-Trace Lift Exactness (`companion_shift_exact_recurrence`):**
   For any $\mathbb{F}_2$ linear recurrence of order $k \ge 1$ with taps $c : \operatorname{Fin} k \to \mathbb{F}_2$,
   the VLKC companion step $A_c$ satisfies $(A_c^{[t]}(x_0))_0 = b(t + k - 1)$ for all $t \in \mathbb{N}$.
-/

namespace VLMath
namespace CrossWaveCompanion

open Finset

/-! ## 1. Exact Dot Product & Right-Kernel Innovation Soundness -/

/-- Exact dot product on `Fin n → R` over any semiring `R`. -/
def dot {R : Type*} [CommSemiring R] {n : Nat} (u v : Fin n → R) : R :=
  ∑ j : Fin n, u j * v j

/-- Linear combination of `m` rows `A : Fin m → Fin n → R` with weights `coeff : Fin m → R`. -/
def rowCombine {R : Type*} [CommSemiring R] {m n : Nat}
    (A : Fin m → Fin n → R) (coeff : Fin m → R) : Fin n → R :=
  fun j => ∑ i : Fin m, coeff i * A i j

/-- Bilinearity identity: `dot (rowCombine A coeff) v = ∑ i, coeff i * dot (A i) v`. -/
theorem dot_rowCombine {R : Type*} [CommSemiring R] {m n : Nat}
    (A : Fin m → Fin n → R) (coeff : Fin m → R) (v : Fin n → R) :
    dot (rowCombine A coeff) v = ∑ i : Fin m, coeff i * dot (A i) v := by
  unfold dot rowCombine
  calc
    ∑ j : Fin n, (∑ i : Fin m, coeff i * A i j) * v j
      = ∑ j : Fin n, ∑ i : Fin m, (coeff i * A i j) * v j := by
          refine Finset.sum_congr rfl ?_
          intro j _
          exact Finset.sum_mul _ _ _
    _ = ∑ i : Fin m, ∑ j : Fin n, (coeff i * A i j) * v j := Finset.sum_comm
    _ = ∑ i : Fin m, ∑ j : Fin n, coeff i * (A i j * v j) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          refine Finset.sum_congr rfl ?_
          intro j _
          exact mul_assoc _ _ _
    _ = ∑ i : Fin m, coeff i * ∑ j : Fin n, A i j * v j := by
          refine Finset.sum_congr rfl ?_
          intro i _
          exact (Finset.mul_sum _ _ _).symm

/-- **Right-Kernel Innovation Soundness:**
    If `v` is in the right kernel of all previously admitted rows `A` (`∀ i, dot (A i) v = 0`)
    and `dot r_new v ≠ 0`, then `r_new` cannot lie in the row span of `A`. -/
theorem right_kernel_innovation_outside_row_span {R : Type*} [CommSemiring R] {m n : Nat}
    (A : Fin m → Fin n → R) (r_new v : Fin n → R)
    (h_ker : ∀ i : Fin m, dot (A i) v = 0)
    (h_inn : dot r_new v ≠ 0) :
    ∀ coeff : Fin m → R, rowCombine A coeff ≠ r_new := by
  intro coeff h_eq
  apply h_inn
  rw [← h_eq, dot_rowCombine]
  refine Finset.sum_eq_zero ?_
  intro i _
  rw [h_ker i, mul_zero]

/-! ## 2. Global Linear Constraint Obstruction Refusal Soundness -/

/-- **Obstruction Witness Refutation:**
    If a dual vector `lam` satisfies `rowCombine A lam = 0` (i.e. `∑ i, lam i * A i j = 0` for all `j`)
    and `dot lam b ≠ 0`, then no `x : Fin n → R` can satisfy `∀ i, dot (A i) x = b i`. -/
theorem obstruction_witness_refutes_existence {R : Type*} [CommSemiring R] {m n : Nat}
    (A : Fin m → Fin n → R) (b : Fin m → R) (lam : Fin m → R)
    (h_zero : ∀ j : Fin n, rowCombine A lam j = 0)
    (h_contra : dot lam b ≠ 0) :
    ¬ ∃ x : Fin n → R, ∀ i : Fin m, dot (A i) x = b i := by
  rintro ⟨x, hx⟩
  apply h_contra
  have h1 : dot lam b = ∑ i : Fin m, lam i * dot (A i) x := by
    change ∑ i : Fin m, lam i * b i = ∑ i : Fin m, lam i * dot (A i) x
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [hx i]
  rw [h1, ← dot_rowCombine]
  unfold dot
  refine Finset.sum_eq_zero ?_
  intro j _
  rw [h_zero j, zero_mul]

/-! ## 3. General Iterated Koopman / Intertwining Lift Commutation -/

/-- Exact `N`-fold function iteration `f^[N] x`. -/
def iterateN {α : Type*} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iterateN f n (f x)

/-- Exact state-level intertwining for any horizon `N`:
    `Φ ∘ T = K ∘ Φ` implies `Φ(T^[N](x)) = K^[N](Φ(x))`. -/
theorem intertwining_iterateN {X V : Type*}
    (T : X → X) (K : V → V) (Φ : X → V)
    (h_step : ∀ x : X, Φ (T x) = K (Φ x)) :
    ∀ (N : Nat) (x : X), Φ (iterateN T N x) = iterateN K N (Φ x)
  | 0, _ => rfl
  | n + 1, x => by
    simp only [iterateN]
    rw [intertwining_iterateN T K Φ h_step n (T x), h_step x]

/-- **Koopman & Companion Lift Horizon Commutation Theorem:**
    For any nonlinear transition `T`, observable `h`, feature lift `Φ`, linear/affine operator `K`,
    and linear readout `π` with `Φ ∘ T = K ∘ Φ` and `π ∘ Φ = h`, stepping `K` for `N` ticks
    matches stepping `T` for `N` ticks exactly for every `N : Nat`. -/
theorem koopman_lift_iterated_commutation {X V Y : Type*}
    (T : X → X) (K : V → V) (Φ : X → V) (h : X → Y) (π : V → Y)
    (h_step : ∀ x : X, Φ (T x) = K (Φ x))
    (h_obs : ∀ x : X, π (Φ x) = h x)
    (N : Nat) (x : X) :
    π (iterateN K N (Φ x)) = h (iterateN T N x) := by
  rw [← intertwining_iterateN T K Φ h_step N x, h_obs]

/-! ## 4. Exact `F_2` Companion-Matrix Bit-Trace Lift (`BitTraceModel -> VLKC gf2_affine`) -/

/-- The binary field `GF(2)`. -/
abbrev F2 := ZMod 2

/-- One companion-matrix transition over `GF(2)` for order `k`:
    `(A_c x)_0 = ∑ j, c_j * x_j`, and `(A_c x)_{j+1} = x_j` (shift register). -/
def companionStep {k : Nat} (c : Fin k → F2) (x : Fin k → F2) : Fin k → F2 :=
  fun i =>
    if h0 : i.val = 0 then
      dot c x
    else
      x ⟨i.val - 1, by omega⟩

/-- Exact recurrence bit sequence `b : Nat → F2` defined by seed `seed : Fin k → F2`
    and feedback taps `c : Fin k → F2` (`b(n + k) = ∑ j, c_j * b(n + k - 1 - j)`). -/
def gf2RecurrenceSeq {k : Nat} (hk : 0 < k) (c seed : Fin k → F2) : Nat → F2
  | n =>
    if hlt : n < k then
      seed ⟨n, hlt⟩
    else
      ∑ j : Fin k, c j * gf2RecurrenceSeq hk c seed (n - 1 - j.val)
termination_by n => n
decreasing_by
  have hj : j.val < k := j.isLt
  omega

/-- Sliding-window state vector at step `t`: `windowState(t)_j = b(t + k - 1 - j)`. -/
def windowState {k : Nat} (hk : 0 < k) (c seed : Fin k → F2) (t : Nat) : Fin k → F2 :=
  fun j => gf2RecurrenceSeq hk c seed (t + k - 1 - j.val)

/-- One-step exact commutation between `companionStep c` and `windowState`:
    `companionStep c (windowState t) = windowState (t + 1)`. -/
theorem companionStep_windowState {k : Nat} (hk : 0 < k) (c seed : Fin k → F2) (t : Nat) :
    companionStep c (windowState hk c seed t) = windowState hk c seed (t + 1) := by
  funext i
  unfold companionStep windowState
  split_ifs with h0
  · -- Coordinate 0: dot c (windowState t) = b(t + k)
    have hi : t + 1 + k - 1 - i.val = t + k := by omega
    rw [hi]
    conv_rhs => unfold gf2RecurrenceSeq
    have hnotlt : ¬ (t + k < k) := by omega
    simp only [hnotlt, ↓reduceDIte]
    unfold dot
    rfl
  · -- Shifted coordinates i > 0: windowState(t)_{i-1} = windowState(t+1)_i
    have hidx : t + k - 1 - (i.val - 1) = t + 1 + k - 1 - i.val := by
      have hi : i.val < k := i.isLt
      omega
    rw [hidx]

/-- Helper: `iterateN f (n + 1) x = f (iterateN f n x)`. -/
theorem iterateN_succ_right {α : Type*} (f : α → α) :
    ∀ (n : Nat) (x : α), iterateN f (n + 1) x = f (iterateN f n x)
  | 0, _ => rfl
  | n + 1, x => by
    simp only [iterateN]
    exact iterateN_succ_right f n (f x)

/-- Exact `t`-step iteration of `companionStep` recovers `windowState t` from `windowState 0`. -/
theorem iterateN_companionStep_windowState {k : Nat} (hk : 0 < k) (c seed : Fin k → F2) :
    ∀ t : Nat, iterateN (companionStep c) t (windowState hk c seed 0) = windowState hk c seed t
  | 0 => rfl
  | t + 1 => by
    rw [iterateN_succ_right (companionStep c) t (windowState hk c seed 0)]
    rw [iterateN_companionStep_windowState hk c seed t]
    exact companionStep_windowState hk c seed t

/-- **VLKC Companion-Matrix Exactness Theorem:**
    Stepping the companion matrix `A_c` by `t` ticks from `x0 = windowState 0` and reading bit 0
    reproduces `gf2RecurrenceSeq(t + k - 1)` identically for EVERY horizon `t : Nat`. -/
theorem companion_shift_exact_recurrence {k : Nat} (hk : 0 < k) (c seed : Fin k → F2) (t : Nat) :
    iterateN (companionStep c) t (windowState hk c seed 0) ⟨0, hk⟩
      = gf2RecurrenceSeq hk c seed (t + k - 1) := by
  rw [iterateN_companionStep_windowState hk c seed t]
  simp [windowState]

end CrossWaveCompanion
end VLMath
