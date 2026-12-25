import Mathlib.LinearAlgebra.Quotient.Basic

universe u v w

/-!
# Operator-Quotient Descent & Invariant-Subspace Obstruction

Formalizes the cross-source research hypothesis in `docs/FRONTIER_MATH_SYNTHESIS.md`
connecting Anthropic's `isp-hilbert-spaces` invariant-subspace-free operator program
with VL-MATH's observer quotients, `Structural-Vision`, and `Navigable-Compute`.

## Main Theorems
1. `exists_descended_operator_iff_ker_invariant`:
   A linear operator `T : V →ₗ[R] V` descends through a surjective linear observer
   `O : V →ₗ[R] W` (`∃ T̄, T̄ ∘ O = O ∘ T`) if and only if `ker(O)` is `T`-invariant
   (`∀ v ∈ ker(O), T v ∈ ker(O)`).
2. `descended_operator_unique`:
   When `O` is surjective, the descended operator `T̄` is unique.
3. `invariantSubspaceFree_observer_dichotomy` (Anthropic `l²` Bridge):
   If `T` has no non-trivial `T`-invariant submodules (`∀ U, T(U) ⊆ U → U = ⊥ ∨ U = ⊤`),
   then ANY linear observer `O` with `T`-invariant kernel must be either **injective**
   (`ker(O) = ⊥`, full state visibility) or **trivial** (`ker(O) = ⊤`, identically zero).
4. `krylovKer_invariant_of_step_eq` & `krylovKer_greatest_invariant_sub_ker`:
   Once the descending Krylov observer kernel chain `ker(O) ∩ ker(O∘T) ∩ ... ∩ ker(O∘T^d)`
   stabilizes at step `d`, it is `T`-invariant and equals the greatest `T`-invariant
   submodule contained in `ker(O)`.
-/

namespace VLMath

namespace OperatorQuotientDescent

variable {R : Type u} [Ring R]
variable {V : Type v} [AddCommGroup V] [Module R V]
variable {W : Type w} [AddCommGroup W] [Module R W]

/-- A submodule `U` is `T`-invariant if `T` maps every element of `U` back into `U`. -/
def IsTInvariant (T : V →ₗ[R] V) (U : Submodule R V) : Prop :=
  ∀ v ∈ U, T v ∈ U

/-- `T` has no non-trivial `T`-invariant submodules (algebraic form of the ISP hypothesis). -/
def HasNoNonTrivialInvariantSubmodule (T : V →ₗ[R] V) : Prop :=
  ∀ U : Submodule R V, IsTInvariant T U → U = ⊥ ∨ U = ⊤

/--
Exact Descent Criterion: a linear operator `T : V →ₗ[R] V` descends through a
surjective linear observer `O : V →ₗ[R] W` if and only if `ker(O)` is `T`-invariant.
-/
theorem exists_descended_operator_iff_ker_invariant
    (T : V →ₗ[R] V) (O : V →ₗ[R] W) (hSurj : Function.Surjective O) :
    (∃ Tbar : W →ₗ[R] W, Tbar.comp O = O.comp T) ↔
      IsTInvariant T (LinearMap.ker O) := by
  constructor
  · rintro ⟨Tbar, hComm⟩ v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have h1 : (Tbar.comp O) v = (O.comp T) v := by rw [hComm]
    simpa [LinearMap.comp_apply, hv] using h1.symm
  · intro hInv
    -- Factor `O ∘ T` through `V ⧸ ker(O)`, then transport across the isomorphism `V ⧸ ker(O) ≃ₗ[R] W`.
    have hKerSub : LinearMap.ker O ≤ LinearMap.ker (O.comp T) := by
      intro v hv
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      exact hInv v hv
    let quotMap : (V ⧸ LinearMap.ker O) →ₗ[R] W :=
      Submodule.liftQ (LinearMap.ker O) (O.comp T) hKerSub
    let liftO : (V ⧸ LinearMap.ker O) →ₗ[R] W :=
      Submodule.liftQ (LinearMap.ker O) O le_rfl
    have hLiftInj : Function.Injective liftO := by
      rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ]
      simp
    have hLiftSurj : Function.Surjective liftO := by
      intro w
      rcases hSurj w with ⟨v, rfl⟩
      exact ⟨Submodule.Quotient.mk v, rfl⟩
    let fullIso : (V ⧸ LinearMap.ker O) ≃ₗ[R] W :=
      LinearEquiv.ofBijective liftO ⟨hLiftInj, hLiftSurj⟩
    refine ⟨quotMap.comp fullIso.symm.toLinearMap, ?_⟩
    ext v
    have hIsoEq : fullIso (Submodule.Quotient.mk v) = O v := rfl
    have hSymm : fullIso.symm (O v) = Submodule.Quotient.mk v := by
      rw [← hIsoEq, LinearEquiv.symm_apply_apply]
    simp [LinearMap.comp_apply, hSymm, quotMap]

/-- Uniqueness of the descended operator for a surjective linear observer. -/
theorem descended_operator_unique
    (T : V →ₗ[R] V) (O : V →ₗ[R] W) (hSurj : Function.Surjective O)
    {T1 T2 : W →ₗ[R] W}
    (h1 : T1.comp O = O.comp T) (h2 : T2.comp O = O.comp T) :
    T1 = T2 := by
  ext w
  rcases hSurj w with ⟨v, rfl⟩
  have e1 : T1 (O v) = O (T v) := LinearMap.congr_fun h1 v
  have e2 : T2 (O v) = O (T v) := LinearMap.congr_fun h2 v
  exact e1.trans e2.symm

/--
Invariant-Subspace-Free Observer Dichotomy (Anthropic `l²` Bridge):
If `T` admits no non-trivial `T`-invariant submodules, then ANY linear observer `O`
with `T`-invariant kernel is either injective (full state visibility) or zero (trivial).
In particular, no proper non-trivial quotient can descend through `T`.
-/
theorem invariantSubspaceFree_observer_dichotomy
    (T : V →ₗ[R] V) (O : V →ₗ[R] W)
    (hNoInv : HasNoNonTrivialInvariantSubmodule T)
    (hKerInv : IsTInvariant T (LinearMap.ker O)) :
    Function.Injective O ∨ O = 0 := by
  rcases hNoInv (LinearMap.ker O) hKerInv with hBot | hTop
  · left
    exact LinearMap.ker_eq_bot.1 hBot
  · right
    exact LinearMap.ker_eq_top.1 hTop

/-- Iterate a linear endomorphism `T` for `k` steps (`T^[k]`). -/
def iterLinear (T : V →ₗ[R] V) : Nat → V →ₗ[R] V
  | 0 => LinearMap.id
  | k + 1 => (iterLinear T k).comp T

@[simp]
theorem iterLinear_zero (T : V →ₗ[R] V) (v : V) : iterLinear T 0 v = v := rfl

@[simp]
theorem iterLinear_succ (T : V →ₗ[R] V) (k : Nat) (v : V) :
    iterLinear T (k + 1) v = iterLinear T k (T v) := rfl

/--
The `d`-step Krylov observer kernel: vectors invisible to `O, O∘T, ..., O∘T^d`.
-/
def krylovKer (T : V →ₗ[R] V) (O : V →ₗ[R] W) (d : Nat) : Submodule R V :=
  ⨅ k : Fin (d + 1), LinearMap.ker (O.comp (iterLinear T k.val))

theorem mem_krylovKer_iff (T : V →ₗ[R] V) (O : V →ₗ[R] W) (d : Nat) (v : V) :
    v ∈ krylovKer T O d ↔ ∀ k ≤ d, O (iterLinear T k v) = 0 := by
  simp only [krylovKer, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply]
  constructor
  · intro h k hk
    exact h ⟨k, Nat.lt_succ_of_le hk⟩
  · intro h ⟨k, hk⟩
    exact h k (Nat.le_of_lt_succ hk)

theorem krylovKer_antitone (T : V →ₗ[R] V) (O : V →ₗ[R] W) {d1 d2 : Nat} (h : d1 ≤ d2) :
    krylovKer T O d2 ≤ krylovKer T O d1 := by
  intro v hv
  rw [mem_krylovKer_iff] at hv ⊢
  intro k hk
  exact hv k (le_trans hk h)

/--
When the descending Krylov kernel chain stabilizes at step `d` (`krylovKer (d+1) = krylovKer d`),
`krylovKer T O d` is `T`-invariant!
-/
theorem krylovKer_invariant_of_step_eq (T : V →ₗ[R] V) (O : V →ₗ[R] W) (d : Nat)
    (hStab : krylovKer T O (d + 1) = krylovKer T O d) :
    IsTInvariant T (krylovKer T O d) := by
  intro v hv
  have hv1 : v ∈ krylovKer T O (d + 1) := by
    rw [hStab]
    exact hv
  rw [mem_krylovKer_iff] at hv1 ⊢
  intro k hk
  have hSucc := hv1 (k + 1) (Nat.succ_le_succ hk)
  simpa [iterLinear_succ] using hSucc

/--
Greatest-invariant-subspace optimality: at stabilization, `krylovKer T O d` contains
every `T`-invariant submodule `U ≤ ker(O)`.
-/
theorem krylovKer_greatest_invariant_sub_ker (T : V →ₗ[R] V) (O : V →ₗ[R] W) (d : Nat)
    (U : Submodule R V) (hUInv : IsTInvariant T U) (hUKer : U ≤ LinearMap.ker O) :
    U ≤ krylovKer T O d := by
  intro v hv
  rw [mem_krylovKer_iff]
  have hIter : ∀ k u, u ∈ U → iterLinear T k u ∈ U := by
    intro k
    induction k with
    | zero => intro u hu; exact hu
    | succ k ih => intro u hu; exact ih (T u) (hUInv u hu)
  intro k _
  exact LinearMap.mem_ker.1 (hUKer (hIter k v hv))

end OperatorQuotientDescent

end VLMath
