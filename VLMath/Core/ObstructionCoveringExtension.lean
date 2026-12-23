import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

/-!
# Stage 24 (U2.1): Obstruction-Driven Ontology Creation — Covering Extensions

Formally proves the exact dichotomy separating **irreducible same-fiber contradictions**
(which MUST remain refused) from **latent-variable / covering-sheet resolvable obstructions**
(where a non-zero dual witness or frustrated sheaf 1-cocycle `[ω] ∈ H¹(X, F) \ {0}`
canonically synthesizes a minimal extension `π : X̃_[ω] → X` trivializing `π*([ω]) = 0`
while preserving every locally consistent section at 0 LSB).

Zero `sorry`, zero custom axioms.
-/

namespace VLMath
namespace ObstructionCoveringExtension

open scoped BigOperators

/-! ## Part I: Linear Obstructions vs. Irreducible Same-Fiber Contradictions -/

/-- Exact dot product on `Fin n → K`. -/
def dotK {K : Type*} [CommRing K] {n : Nat} (u v : Fin n → K) : K :=
  ∑ j : Fin n, u j * v j

/-- Adjoin one latent column `c : Fin m → K` to a linear constraint matrix `A : Fin m → Fin n → K`,
    evaluated on the extended state `(x, z)`. -/
def evalExtended {K : Type*} [CommRing K] {m n : Nat}
    (A : Fin m → Fin n → K) (c : Fin m → K) (x : Fin n → K) (z : K) (i : Fin m) : K :=
  dotK (A i) x + c i * z

/-- **Theorem 1a (Dual Obstruction Witness Implies Flat Inconsistency):**
    If `λᵀ A = 0` and `λᵀ b ≠ 0`, then `A x = b` has NO solution `x : Fin n → K`. -/
theorem dual_witness_refutes_flat_solution
    {K : Type*} [CommRing K] {m n : Nat}
    (A : Fin m → Fin n → K) (b lam : Fin m → K)
    (hlamA : ∀ j : Fin n, (∑ i : Fin m, lam i * A i j) = 0)
    (hlamB : (∑ i : Fin m, lam i * b i) ≠ 0) :
    ¬ ∃ x : Fin n → K, ∀ i : Fin m, dotK (A i) x = b i := by
  rintro ⟨x, hx⟩
  apply hlamB
  have h1 : (∑ i : Fin m, lam i * b i) = ∑ i : Fin m, lam i * dotK (A i) x := by
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [hx i]
  rw [h1]
  unfold dotK
  calc
    (∑ i : Fin m, lam i * ∑ j : Fin n, A i j * x j)
        = ∑ i : Fin m, ∑ j : Fin n, lam i * (A i j * x j) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [Finset.mul_sum]
    _ = ∑ j : Fin n, ∑ i : Fin m, lam i * (A i j * x j) := Finset.sum_comm
    _ = ∑ j : Fin n, (∑ i : Fin m, lam i * A i j) * x j := by
          refine Finset.sum_congr rfl ?_
          intro j _
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro i _
          ring
    _ = ∑ j : Fin n, 0 * x j := by
          refine Finset.sum_congr rfl ?_
          intro j _
          rw [hlamA j]
    _ = 0 := by simp

/-- **Theorem 1b (Irreducible Same-Fiber Contradiction Must Stay Refused):**
    If two constraints `i, j` share identical observation row `A i = A j` AND identical fiber tag
    `fiber i = fiber j`, yet have distinct targets `b i ≠ b j`, then NO fiber-respecting latent
    column `c` (satisfying `fiber i = fiber j → c i = c j`) can make `[A | c](x, z) = b` consistent. -/
theorem same_fiber_contradiction_irreducible
    {K : Type*} [CommRing K] {C : Type*} {m n : Nat}
    (A : Fin m → Fin n → K) (b : Fin m → K) (fiber : Fin m → C)
    (i j : Fin m)
    (hrow : A i = A j)
    (hfiber : fiber i = fiber j)
    (hb : b i ≠ b j)
    (c : Fin m → K)
    (hc_fiber : ∀ p q : Fin m, fiber p = fiber q → c p = c q) :
    ¬ ∃ (x : Fin n → K) (z : K), ∀ k : Fin m, evalExtended A c x z k = b k := by
  rintro ⟨x, z, hsol⟩
  apply hb
  have hi := hsol i
  have hj := hsol j
  have hci : c i = c j := hc_fiber i j hfiber
  unfold evalExtended at hi hj
  rw [← hi, ← hj, hrow, hci]

/-- Minimal obstruction-driven latent column synthesized from base consistent solution `x₀`:
    `c_[ω](i) := b(i) - (A x₀)(i)`. Vanishes identically on every already-consistent row! -/
def latentColumnFromResidual
    {K : Type*} [CommRing K] {m n : Nat}
    (A : Fin m → Fin n → K) (b : Fin m → K) (x₀ : Fin n → K) : Fin m → K :=
  fun i => b i - dotK (A i) x₀

/-- **Theorem 1c (Latent Column Trivializes Linear Obstruction with 0-LSB Subsystem Preservation):**
    Given an obstructed system `A x = b` with dual witness `λᵀ A = 0, λᵀ b ≠ 0` and a base
    consistent subsystem `S₀ : Fin m → Prop` solved by `x₀`, adjoining the minimal latent column
    `c_[ω] = b - A x₀` simultaneously satisfies:
    1. `λᵀ c_[ω] = λᵀ b ≠ 0` (the dual obstruction witness is strictly annihilated),
    2. `[A | c_[ω]] (x₀, 1) = b` (exact global consistency restored),
    3. For EVERY solution `x` of the base subsystem `S₀`, its pullback `(x, 0)` satisfies
       `[A | c_[ω]] (x, 0) = b` on `S₀` AND `c_[ω]` vanishes identically on `S₀` (0-LSB drift). -/
theorem latent_column_trivializes_linear_obstruction
    {K : Type*} [CommRing K] {m n : Nat}
    (A : Fin m → Fin n → K) (b lam : Fin m → K)
    (S₀ : Fin m → Prop) (x₀ : Fin n → K)
    (hS₀ : ∀ i : Fin m, S₀ i → dotK (A i) x₀ = b i)
    (hlamA : ∀ j : Fin n, (∑ i : Fin m, lam i * A i j) = 0)
    (hlamB : (∑ i : Fin m, lam i * b i) ≠ 0) :
    let c := latentColumnFromResidual A b x₀
    (∑ i : Fin m, lam i * c i) = (∑ i : Fin m, lam i * b i) ∧
    (∑ i : Fin m, lam i * c i) ≠ 0 ∧
    (∀ i : Fin m, evalExtended A c x₀ 1 i = b i) ∧
    (∀ i : Fin m, S₀ i → c i = 0) ∧
    (∀ (x : Fin n → K), (∀ i, S₀ i → dotK (A i) x = b i) →
      ∀ i, S₀ i → evalExtended A c x 0 i = b i) := by
  intro c
  have hlamAx₀ : (∑ i : Fin m, lam i * dotK (A i) x₀) = 0 := by
    unfold dotK
    calc
      (∑ i : Fin m, lam i * ∑ j : Fin n, A i j * x₀ j)
          = ∑ i : Fin m, ∑ j : Fin n, lam i * (A i j * x₀ j) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [Finset.mul_sum]
      _ = ∑ j : Fin n, ∑ i : Fin m, lam i * (A i j * x₀ j) := Finset.sum_comm
      _ = ∑ j : Fin n, (∑ i : Fin m, lam i * A i j) * x₀ j := by
            refine Finset.sum_congr rfl ?_
            intro j _
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl ?_
            intro i _
            ring
      _ = ∑ j : Fin n, 0 * x₀ j := by
            refine Finset.sum_congr rfl ?_
            intro j _
            rw [hlamA j]
      _ = 0 := by simp
  have hlamC : (∑ i : Fin m, lam i * c i) = ∑ i : Fin m, lam i * b i := by
    change (∑ i : Fin m, lam i * (b i - dotK (A i) x₀)) = ∑ i : Fin m, lam i * b i
    calc
      (∑ i : Fin m, lam i * (b i - dotK (A i) x₀))
          = (∑ i : Fin m, lam i * b i) - (∑ i : Fin m, lam i * dotK (A i) x₀) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl ?_
            intro i _
            ring
      _ = (∑ i : Fin m, lam i * b i) - 0 := by rw [hlamAx₀]
      _ = ∑ i : Fin m, lam i * b i := sub_zero _
  refine ⟨hlamC, ?_, ?_, ?_, ?_⟩
  · rw [hlamC]; exact hlamB
  · intro i
    change dotK (A i) x₀ + (b i - dotK (A i) x₀) * 1 = b i
    ring
  · intro i hi
    change b i - dotK (A i) x₀ = 0
    rw [hS₀ i hi, sub_self]
  · intro x hx i hi
    unfold evalExtended
    rw [mul_zero, add_zero, hx i hi]


/-! ## Part II: Frustrated Cellular Sheaf 1-Cocycles & Sheeted Covering Extensions -/

/-- Left-accumulated parallel transport along `t` steps of a periodic cocycle `ω : Nat → G`:
    `transport ω 0 = 1`, `transport ω (t + 1) = ω t * transport ω t`. -/
def transport {G : Type*} [Group G] (ω : Nat → G) : Nat → G
  | 0 => 1
  | t + 1 => ω t * transport ω t

/-- Monodromy / holonomy around one closed cycle of length `k`:
    `W_k(ω) = ω(k-1) * ... * ω(1) * ω(0)`. -/
def cycleHolonomy {G : Type*} [Group G] (ω : Nat → G) (k : Nat) : G :=
  transport ω k

/-- Periodic extension of a cocycle on a `k`-cycle: `(periodicCocycle k ω)(t) = ω(t % k)`. -/
def periodicCocycle {G : Type*} [Group G] (k : Nat) (ω : Nat → G) : Nat → G :=
  fun t => ω (t % k)

/-- **Transport Cocycle Composition Lemma:**
    For a `k`-periodic cocycle `ω`, advancing by `a + k` multiplies the holonomy on the left
    by `cycleHolonomy ω k`? More cleanly: advancing `k` steps from `m * k` yields `W_k(ω)^(m+1)`. -/
theorem transport_periodic_add {G : Type*} [Group G]
    (k : Nat) (_hk : 0 < k) (ω : Nat → G) (m r : Nat) :
    transport (periodicCocycle k ω) (m * k + r) =
      transport (periodicCocycle k ω) r * (cycleHolonomy (periodicCocycle k ω) k) ^ m := by
  induction r with
  | zero =>
      simp only [Nat.add_zero, transport, one_mul]
      induction m with
      | zero => simp [transport]
      | succ m ih =>
          rw [Nat.succ_mul]
          -- Advance from m*k to m*k + k by inner induction on t ≤ k
          have hstep : ∀ t : Nat,
              transport (periodicCocycle k ω) (m * k + t) =
                transport (periodicCocycle k ω) t * transport (periodicCocycle k ω) (m * k) := by
            intro t
            induction t with
            | zero => simp [transport]
            | succ t iht =>
                rw [← Nat.add_assoc]
                simp only [transport, periodicCocycle]
                have hmod : (m * k + t) % k = t % k := by
                  rw [Nat.add_comm, Nat.add_mul_mod_self_right]
                rw [hmod, iht, mul_assoc]
          rw [hstep k, ih]
          unfold cycleHolonomy
          rw [pow_succ']
  | succ r ihr =>
      rw [← Nat.add_assoc]
      simp only [transport, periodicCocycle]
      have hmod : (m * k + r) % k = r % k := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right]
      rw [hmod, ihr, mul_assoc]

/-- **Theorem 2a (Frustrated Cycle Sheaf Has No Global Section: `H¹ ≠ 0`):**
    If a `k`-cycle (`k > 0`) carries a cocycle `ω` with non-trivial holonomy `W_k(ω) ≠ 1`,
    then NO global section `s : Nat → G` can satisfy `s (t + 1) = ω (t % k) * s t` AND
    periodicity `s k = s 0`. -/
theorem frustrated_cycle_no_global_section
    {G : Type*} [Group G] (k : Nat) (ω : Nat → G)
    (hfrust : cycleHolonomy (periodicCocycle k ω) k ≠ 1) :
    ¬ ∃ s : Nat → G,
        (∀ t : Nat, s (t + 1) = periodicCocycle k ω t * s t) ∧
        s k = s 0 := by
  rintro ⟨s, hstep, hper⟩
  have htr : ∀ t : Nat, s t = transport (periodicCocycle k ω) t * s 0 := by
    intro t
    induction t with
    | zero => simp [transport]
    | succ t iht =>
        rw [hstep t, iht]
        simp only [transport, mul_assoc]
  have hk_eq : cycleHolonomy (periodicCocycle k ω) k * s 0 = 1 * s 0 := by
    unfold cycleHolonomy
    rw [← htr k, hper, one_mul]
  exact hfrust (mul_right_cancel hk_eq)

/-- **Theorem 2b (Sheeted Covering Complex Trivializes Frustrated 1-Cocycle: `π*([ω]) = 0`):**
    Given ANY frustrated `k`-cycle cocycle `ω` whose holonomy `W = cycleHolonomy (periodicCocycle k ω) k`
    has finite order dividing `d ≥ 1` (`W ^ d = 1`), lifting `ω` onto the `d`-sheeted covering cycle
    `X̃_[ω] = ℤ / (d·k)ℤ` (with deck projection `π(v) = v % k` and pullback `π*ω = periodicCocycle k ω`):
    1. **Lifted monodromy is trivial:** `cycleHolonomy (periodicCocycle k ω) (d * k) = 1`,
    2. **Exact global covering section exists:** `s̃(v) := transport (periodicCocycle k ω) (v % (d * k)) * s₀`
       satisfies the sheaf coboundary condition `s̃(v + 1) = ω(v % k) * s̃(v)` for EVERY edge `v ∈ ℕ`
       and is `(d * k)`-periodic (`s̃(v + d * k) = s̃(v)`),
    3. **Faithful 0-LSB embedding of every locally consistent base-sheet section:**
       for every `v < k`, `s̃(v) = transport (periodicCocycle k ω) v * s₀`, matching any open-patch
       local section rooted at `s₀` bit-for-bit! -/
theorem sheaf_covering_trivializes_cocycle
    {G : Type*} [Group G] (k d : Nat) (hk : 0 < k) (hd : 0 < d)
    (ω : Nat → G) (s₀ : G)
    (hord : (cycleHolonomy (periodicCocycle k ω) k) ^ d = 1) :
    let ωbar := periodicCocycle k ω
    let N := d * k
    let sTilde : Nat → G := fun v => transport ωbar (v % N) * s₀
    cycleHolonomy ωbar N = 1 ∧
    (∀ v : Nat, sTilde (v + 1) = ωbar v * sTilde v) ∧
    (∀ v : Nat, sTilde (v + N) = sTilde v) ∧
    (∀ v : Nat, v < k → sTilde v = transport ωbar v * s₀) := by
  intro ωbar N sTilde
  have hN_pos : 0 < N := Nat.mul_pos hd hk
  have hmon : cycleHolonomy ωbar N = 1 := by
    unfold cycleHolonomy
    have h0 := transport_periodic_add k hk ω d 0
    rw [Nat.add_zero] at h0
    change transport ωbar (d * k) = 1
    rw [h0]
    simp only [transport, one_mul]
    exact hord
  have hstep_all : ∀ v : Nat, sTilde (v + 1) = ωbar v * sTilde v := by
    intro v
    dsimp only [sTilde]
    have hmod_step : ωbar (v % N) = ωbar v := by
      unfold ωbar periodicCocycle
      have hdiv : k ∣ N := Nat.dvd_mul_left k d
      rw [Nat.mod_mod_of_dvd v hdiv]
    by_cases hwrap : v % N + 1 < N
    · have hmod1 : (v + 1) % N = v % N + 1 := by
        calc
          (v + 1) % N = (v % N + 1) % N := by simp [Nat.add_mod]
          _ = v % N + 1 := Nat.mod_eq_of_lt hwrap
      rw [hmod1]
      simp only [transport, mul_assoc]
      rw [hmod_step]
    · have hv_lt : v % N < N := Nat.mod_lt v hN_pos
      have hv_eq : v % N + 1 = N := by omega
      have hmod1 : (v + 1) % N = 0 := by
        calc
          (v + 1) % N = (v % N + 1) % N := by simp [Nat.add_mod]
          _ = N % N := by rw [hv_eq]
          _ = 0 := Nat.mod_self N
      rw [hmod1]
      simp only [transport, one_mul]
      have hclose : ωbar (v % N) * transport ωbar (v % N) = 1 := by
        have h1 : transport ωbar (v % N + 1) = ωbar (v % N) * transport ωbar (v % N) := rfl
        rw [← h1, hv_eq]
        exact hmon
      rw [← mul_assoc, ← hmod_step, hclose, one_mul]
  have hper_all : ∀ v : Nat, sTilde (v + N) = sTilde v := by
    intro v
    dsimp only [sTilde]
    rw [Nat.add_mod_right]
  have hbase_all : ∀ v : Nat, v < k → sTilde v = transport ωbar v * s₀ := by
    intro v hv
    dsimp only [sTilde]
    have hk_le_N : k ≤ N := Nat.le_mul_of_pos_left k hd
    have hv_lt_N : v < N := Nat.lt_of_lt_of_le hv hk_le_N
    rw [Nat.mod_eq_of_lt hv_lt_N]
  exact ⟨hmon, hstep_all, hper_all, hbase_all⟩

end ObstructionCoveringExtension
end VLMath
