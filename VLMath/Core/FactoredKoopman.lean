import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import VLMath.Core.CrossWaveCompanion

/-!
# Stage 21 — Factored Multi-Capsule Koopman & Prime-Field `F_p` Carleman Lift Soundness

Formally certifies the exact algebraic invariants of Stage 21 (`U_{1.1}`):

1. **Product / Multi-Factor Koopman Horizon Commutation (`factored_koopman_iterated_commutation`):**
   If a coupled nonlinear system `T : X → X` admits `r` invariant quotient factors
   `(π_j, T_j)` (`π_j ∘ T = T_j ∘ π_j`), each equipped with a bounded-dimension Koopman lift
   `(Φ_j, K_j, ρ_j)` (`Φ_j ∘ T_j = K_j ∘ Φ_j`, `ρ_j ∘ Φ_j = g_j`), and the global observable
   factors through a readout combinator `h(x) = C(fun j => g_j (π_j x))`, then stepping all `r`
   capsules independently by any horizon `N : Nat` and combining reproduces `h(T^[N](x))` identically.
2. **Semidirect / Triangular Skew-Product Koopman Commutation (`skew_product_koopman_commutation`):**
   Specializes to coupled triangular systems `T(b, f) = (T_B(b), T_F(b, f))` where a shared base
   drives multiple nonlinear fibers, proving exact horizon commutation for all `N : Nat`.
3. **Exact `F_p` Matrix-Powering & Binary Repeated Squaring (`matPowFpFast_eq_matPowFp`):**
   Proves that `O(log N)` binary repeated squaring over `ZMod p` equals exact linear matrix
   powering `M^N` for every `N : Nat` and every modulus `p : Nat`.
4. **Modular `F_p` Polynomial Carleman Intertwining (`carleman_fp_iterated_commutation`):**
   If a polynomial feature map `Φ : X → (Fin m → ZMod p)` intertwines `T` with matrix `M`
   (`Φ(T x) = M · Φ(x)` mod `p`), then for ALL horizons `N : Nat`,
   `Φ(T^[N](x)) = matPowFpFast M N · Φ(x)` mod `p`, and every linear observable readout agrees
   identically.
-/

namespace VLMath
namespace FactoredKoopman

open Finset
open VLMath.CrossWaveCompanion

/-! ## 1. Factored Multi-Capsule & Triangular Skew-Product Koopman Commutation -/

/-- Exact factor-quotient intertwining over any horizon `N`:
    if `π ∘ T = T_j ∘ π`, then `π (T^[N] x) = T_j^[N] (π x)`. -/
theorem factor_quotient_iterateN {X Xj : Type*}
    (T : X → X) (Tj : Xj → Xj) (π : X → Xj)
    (h_quot : ∀ x : X, π (T x) = Tj (π x))
    (N : Nat) (x : X) :
    π (iterateN T N x) = iterateN Tj N (π x) :=
  intertwining_iterateN T Tj π h_quot N x

/-- **Factored Multi-Capsule Koopman Horizon Commutation Theorem:**
    Given `r` invariant factor dynamics `(π j, T_factor j)` each lifted to a capsule `(Φ j, K j, ρ j)`
    and an arbitrary Boolean/algebraic readout combinator `C`, stepping each factor capsule
    independently to horizon `N` and combining equals `h (T^[N] x)` for EVERY `N : Nat`. -/
theorem factored_koopman_iterated_commutation
    {r : Nat} {X Z : Type*}
    {Xf Vf Yf : Fin r → Type*}
    (T : X → X)
    (π : ∀ j : Fin r, X → Xf j)
    (Tf : ∀ j : Fin r, Xf j → Xf j)
    (Φ : ∀ j : Fin r, Xf j → Vf j)
    (Kf : ∀ j : Fin r, Vf j → Vf j)
    (gf : ∀ j : Fin r, Xf j → Yf j)
    (ρ : ∀ j : Fin r, Vf j → Yf j)
    (C : (∀ j : Fin r, Yf j) → Z)
    (h : X → Z)
    (h_quot : ∀ (j : Fin r) (x : X), π j (T x) = Tf j (π j x))
    (h_lift : ∀ (j : Fin r) (u : Xf j), Φ j (Tf j u) = Kf j (Φ j u))
    (h_read : ∀ (j : Fin r) (u : Xf j), ρ j (Φ j u) = gf j u)
    (h_comb : ∀ x : X, h x = C (fun j => gf j (π j x)))
    (N : Nat) (x : X) :
    C (fun j => ρ j (iterateN (Kf j) N (Φ j (π j x)))) = h (iterateN T N x) := by
  rw [h_comb (iterateN T N x)]
  congr 1
  funext j
  rw [koopman_lift_iterated_commutation (Tf j) (Kf j) (Φ j) (gf j) (ρ j) (h_lift j) (h_read j) N (π j x)]
  rw [factor_quotient_iterateN T (Tf j) (π j) (h_quot j) N x]

/-- Triangular skew-product transition `T(b, f1, f2) = (T_B b, T_1 b f1, T_2 b f2)` where a shared
    base drives two nonlinear fibers without cross-coupling between `f1` and `f2`. -/
def skewProductStep {B F1 F2 : Type*}
    (TB : B → B) (T1 : B → F1 → F1) (T2 : B → F2 → F2) :
    B × F1 × F2 → B × F1 × F2
  | (b, f1, f2) => (TB b, T1 b f1, T2 b f2)

/-- Coupled fiber projection 1: `(b, f1, f2) ↦ (b, f1)`. -/
def projFiber1 {B F1 F2 : Type*} : B × F1 × F2 → B × F1
  | (b, f1, _) => (b, f1)

/-- Coupled fiber projection 2: `(b, f1, f2) ↦ (b, f2)`. -/
def projFiber2 {B F1 F2 : Type*} : B × F1 × F2 → B × F2
  | (b, _, f2) => (b, f2)

/-- Induced skew-product transition on a single fiber `B × F`. -/
def fiberStep {B F : Type*} (TB : B → B) (TF : B → F → F) : B × F → B × F
  | (b, f) => (TB b, TF b f)

/-- **Triangular / Semidirect Skew-Product Koopman Commutation Theorem:**
    Even when two fibers share a nonlinear base `B` (`S_1 ∩ S_2 = B ≠ ∅`), factoring into two
    smaller skew-product Koopman capsules `K_{B ⋊ F1}` and `K_{B ⋊ F2}` preserves exact
    combined readout `C(g1(b_N, f1_N), g2(b_N, f2_N))` for ALL horizons `N : Nat`. -/
theorem skew_product_koopman_commutation
    {B F1 F2 V1 V2 Y1 Y2 Z : Type*}
    (TB : B → B) (T1 : B → F1 → F1) (T2 : B → F2 → F2)
    (Φ1 : B × F1 → V1) (K1 : V1 → V1) (g1 : B × F1 → Y1) (ρ1 : V1 → Y1)
    (Φ2 : B × F2 → V2) (K2 : V2 → V2) (g2 : B × F2 → Y2) (ρ2 : V2 → Y2)
    (C : Y1 → Y2 → Z)
    (h_lift1 : ∀ p : B × F1, Φ1 (fiberStep TB T1 p) = K1 (Φ1 p))
    (h_read1 : ∀ p : B × F1, ρ1 (Φ1 p) = g1 p)
    (h_lift2 : ∀ p : B × F2, Φ2 (fiberStep TB T2 p) = K2 (Φ2 p))
    (h_read2 : ∀ p : B × F2, ρ2 (Φ2 p) = g2 p)
    (N : Nat) (x : B × F1 × F2) :
    C (ρ1 (iterateN K1 N (Φ1 (projFiber1 x))))
      (ρ2 (iterateN K2 N (Φ2 (projFiber2 x))))
      = C (g1 (projFiber1 (iterateN (skewProductStep TB T1 T2) N x)))
          (g2 (projFiber2 (iterateN (skewProductStep TB T1 T2) N x))) := by
  have hq1 : ∀ s : B × F1 × F2,
      projFiber1 (skewProductStep TB T1 T2 s) = fiberStep TB T1 (projFiber1 s) := by
    rintro ⟨b, f1, f2⟩
    rfl
  have hq2 : ∀ s : B × F1 × F2,
      projFiber2 (skewProductStep TB T1 T2 s) = fiberStep TB T2 (projFiber2 s) := by
    rintro ⟨b, f1, f2⟩
    rfl
  rw [koopman_lift_iterated_commutation (fiberStep TB T1) K1 Φ1 g1 ρ1 h_lift1 h_read1 N (projFiber1 x)]
  rw [koopman_lift_iterated_commutation (fiberStep TB T2) K2 Φ2 g2 ρ2 h_lift2 h_read2 N (projFiber2 x)]
  rw [factor_quotient_iterateN (skewProductStep TB T1 T2) (fiberStep TB T1) projFiber1 hq1 N x]
  rw [factor_quotient_iterateN (skewProductStep TB T1 T2) (fiberStep TB T2) projFiber2 hq2 N x]

/-! ## 2. Exact Modular `F_p` Matrix Algebra, Repeated Squaring & Carleman Intertwining -/

/-- Exact `m × m` identity matrix over `ZMod p`. -/
def matIdFp (p m : Nat) : Fin m → Fin m → ZMod p :=
  fun i j => if i = j then 1 else 0

/-- Exact `m × m` matrix multiplication over `ZMod p`. -/
def matMulFp {p m : Nat} (A B : Fin m → Fin m → ZMod p) : Fin m → Fin m → ZMod p :=
  fun i j => ∑ k : Fin m, A i k * B k j

/-- Exact matrix-vector product over `ZMod p`. -/
def matVecFp {p m : Nat} (A : Fin m → Fin m → ZMod p) (v : Fin m → ZMod p) : Fin m → ZMod p :=
  fun i => ∑ j : Fin m, A i j * v j

theorem matMulFp_assoc {p m : Nat} (A B C : Fin m → Fin m → ZMod p) :
    matMulFp (matMulFp A B) C = matMulFp A (matMulFp B C) := by
  funext i j
  unfold matMulFp
  calc
    ∑ k : Fin m, (∑ l : Fin m, A i l * B l k) * C k j
      = ∑ k : Fin m, ∑ l : Fin m, (A i l * B l k) * C k j := by
          refine Finset.sum_congr rfl ?_
          intro k _
          exact Finset.sum_mul _ _ _
    _ = ∑ l : Fin m, ∑ k : Fin m, (A i l * B l k) * C k j := Finset.sum_comm
    _ = ∑ l : Fin m, ∑ k : Fin m, A i l * (B l k * C k j) := by
          refine Finset.sum_congr rfl ?_
          intro l _
          refine Finset.sum_congr rfl ?_
          intro k _
          exact mul_assoc _ _ _
    _ = ∑ l : Fin m, A i l * ∑ k : Fin m, B l k * C k j := by
          refine Finset.sum_congr rfl ?_
          intro l _
          exact (Finset.mul_sum _ _ _).symm

theorem matMulFp_id_left {p m : Nat} (A : Fin m → Fin m → ZMod p) :
    matMulFp (matIdFp p m) A = A := by
  funext i j
  unfold matMulFp matIdFp
  simp

theorem matMulFp_id_right {p m : Nat} (A : Fin m → Fin m → ZMod p) :
    matMulFp A (matIdFp p m) = A := by
  funext i j
  unfold matMulFp matIdFp
  simp

theorem matVecFp_id {p m : Nat} (v : Fin m → ZMod p) :
    matVecFp (matIdFp p m) v = v := by
  funext i
  unfold matVecFp matIdFp
  simp

theorem matVecFp_matMulFp {p m : Nat}
    (A B : Fin m → Fin m → ZMod p) (v : Fin m → ZMod p) :
    matVecFp (matMulFp A B) v = matVecFp A (matVecFp B v) := by
  funext i
  unfold matVecFp matMulFp
  calc
    ∑ j : Fin m, (∑ k : Fin m, A i k * B k j) * v j
      = ∑ j : Fin m, ∑ k : Fin m, (A i k * B k j) * v j := by
          refine Finset.sum_congr rfl ?_
          intro j _
          exact Finset.sum_mul _ _ _
    _ = ∑ k : Fin m, ∑ j : Fin m, (A i k * B k j) * v j := Finset.sum_comm
    _ = ∑ k : Fin m, ∑ j : Fin m, A i k * (B k j * v j) := by
          refine Finset.sum_congr rfl ?_
          intro k _
          refine Finset.sum_congr rfl ?_
          intro j _
          exact mul_assoc _ _ _
    _ = ∑ k : Fin m, A i k * ∑ j : Fin m, B k j * v j := by
          refine Finset.sum_congr rfl ?_
          intro k _
          exact (Finset.mul_sum _ _ _).symm

/-- Linear recursive matrix power `M^N` over `ZMod p`. -/
def matPowFp {p m : Nat} (M : Fin m → Fin m → ZMod p) : Nat → Fin m → Fin m → ZMod p
  | 0 => matIdFp p m
  | n + 1 => matMulFp M (matPowFp M n)

theorem matPowFp_add {p m : Nat} (M : Fin m → Fin m → ZMod p) :
    ∀ a b : Nat, matPowFp M (a + b) = matMulFp (matPowFp M a) (matPowFp M b)
  | 0, b => by
      simp [matPowFp, matMulFp_id_left]
  | a + 1, b => by
      rw [Nat.succ_add]
      simp only [matPowFp]
      rw [matPowFp_add M a b, matMulFp_assoc]

theorem matPowFp_two_mul {p m : Nat} (M : Fin m → Fin m → ZMod p) (n : Nat) :
    matPowFp M (2 * n) = matPowFp (matMulFp M M) n := by
  induction n with
  | zero =>
      simp [matPowFp]
  | succ k ih =>
      have h1 : 2 * (k + 1) = 2 + 2 * k := by omega
      rw [h1, matPowFp_add, ih]
      simp [matPowFp, matMulFp_id_right]

/-- `O(log N)` binary repeated-squaring matrix power over `ZMod p`
    (matching Python, Rust `vl-core`, and 0-import `vl-wasm`). -/
def matPowFpFast {p m : Nat} (M : Fin m → Fin m → ZMod p) : Nat → Fin m → Fin m → ZMod p
  | 0 => matIdFp p m
  | n + 1 =>
      let k := n + 1
      let half := matPowFpFast (matMulFp M M) (k / 2)
      if k % 2 = 0 then half else matMulFp M half
termination_by n => n
decreasing_by
  omega

/-- **Exact Binary Repeated-Squaring Soundness Theorem:**
    `matPowFpFast M N = matPowFp M N` for EVERY `N : Nat` and EVERY modulus `p : Nat`. -/
theorem matPowFpFast_eq_matPowFp {p m : Nat} :
    ∀ (N : Nat) (M : Fin m → Fin m → ZMod p), matPowFpFast M N = matPowFp M N
  | 0, M => by
      simp [matPowFpFast, matPowFp]
  | n + 1, M => by
      unfold matPowFpFast
      dsimp only
      have ih := matPowFpFast_eq_matPowFp ((n + 1) / 2) (matMulFp M M)
      rw [ih, ← matPowFp_two_mul]
      split_ifs with heven
      · have hdiv : 2 * ((n + 1) / 2) = n + 1 := by omega
        rw [hdiv]
      · have hodd : n + 1 = 1 + 2 * ((n + 1) / 2) := by omega
        have hstep : matPowFp M (1 + 2 * ((n + 1) / 2)) =
            matMulFp M (matPowFp M (2 * ((n + 1) / 2))) := by
          rw [matPowFp_add]
          simp [matPowFp, matMulFp_id_right]
        rw [← hstep, ← hodd]
termination_by N => N
decreasing_by
  omega

/-- Iterated `matVecFp M` matches multiplying by `matPowFp M N`. -/
theorem iterateN_matVecFp_eq_matPowFp {p m : Nat}
    (M : Fin m → Fin m → ZMod p) :
    ∀ (N : Nat) (v : Fin m → ZMod p),
      iterateN (matVecFp M) N v = matVecFp (matPowFp M N) v
  | 0, v => by
      simp [iterateN, matPowFp, matVecFp_id]
  | n + 1, v => by
      rw [iterateN_succ_right (matVecFp M) n v]
      rw [iterateN_matVecFp_eq_matPowFp M n v]
      simp only [matPowFp]
      rw [matVecFp_matMulFp]

/-- **Modular `F_p` Polynomial Carleman Intertwining Theorem (All Horizons `N : Nat`):**
    If a monomial/polynomial feature map `Φ : X → (Fin m → ZMod p)` intertwines a nonlinear
    polynomial map `T : X → X` with Carleman matrix `M : Fin m → Fin m → ZMod p`
    (`∀ x, Φ (T x) = matVecFp M (Φ x)`), then for EVERY horizon `N : Nat` and EVERY state `x : X`:
    `Φ (T^[N] x) = matVecFp (matPowFpFast M N) (Φ x)`. -/
theorem carleman_fp_iterated_commutation {p m : Nat} {X : Type*}
    (T : X → X)
    (Φ : X → Fin m → ZMod p)
    (M : Fin m → Fin m → ZMod p)
    (h_carleman : ∀ x : X, Φ (T x) = matVecFp M (Φ x))
    (N : Nat) (x : X) :
    Φ (iterateN T N x) = matVecFp (matPowFpFast M N) (Φ x) := by
  rw [intertwining_iterateN T (matVecFp M) Φ h_carleman N x]
  rw [iterateN_matVecFp_eq_matPowFp M N (Φ x)]
  rw [matPowFpFast_eq_matPowFp N M]

/-- Corollary: any `F_p`-linear observable readout `c` (e.g. selecting coordinate `x_t` from `Φ`)
    agrees identically between `O(log N)` repeated squaring and `N`-step nonlinear dynamics. -/
theorem carleman_fp_readout_exact {p m : Nat} {X : Type*}
    (T : X → X)
    (Φ : X → Fin m → ZMod p)
    (M : Fin m → Fin m → ZMod p)
    (c : Fin m → ZMod p)
    (h_carleman : ∀ x : X, Φ (T x) = matVecFp M (Φ x))
    (N : Nat) (x : X) :
    dot c (matVecFp (matPowFpFast M N) (Φ x)) = dot c (Φ (iterateN T N x)) := by
  rw [carleman_fp_iterated_commutation T Φ M h_carleman N x]

end FactoredKoopman
end VLMath
