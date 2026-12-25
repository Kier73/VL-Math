import VLMath.Core.FutureRefinementOperator
import VLMath.Core.DistinguishingWitness
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

universe u v wIndex wAction

/-!
# Finite Stabilization (Moore Bound) for Action-Future Observers

Resolves the finite-stabilization open question in `docs/FRONTIER_MATH_SYNTHESIS.md`
and formally certifies the `rounds ≤ state_count - 1` bound asserted in
`experiments/finite_observer_refinement.py` and `temp-main/tempsynth/finite_observer.py`.

## Main Theorems
1. `boundedActionFuture_stable_after_step_eq`:
   If horizon `d + 1` agrees with horizon `d`, then every horizon `d + k` agrees with `d`,
   and horizon `d` coincides with the complete infinite-horizon `actionFutureFamily`.
2. `classCount_lt_of_strict_refinement`:
   Every strict refinement step between horizon `d` and horizon `d + 1` strictly increases
   the number of equivalence classes in the finite state partition.
3. `finite_actionFuture_stabilizes`:
   On any finite carrier `Fintype S.Carrier`, the bounded action-future relation at horizon
   `Fintype.card S.Carrier - 1` coincides identically with complete action-future equivalence.
4. `exists_short_distinguishing_witness_finite`:
   If two states in a finite system of size `n` are not future-equivalent, there exists a
   distinguishing action word of length at most `n - 1`.
-/

namespace VLMath

namespace RepresentationFamily

variable {S : Structure.{u}} {Index : Type wIndex}
variable (F : RepresentationFamily.{u, v, wIndex} S Index)

/--
Once one refinement step introduces no new distinctions (`≡_{d+1} ↔ ≡_d`),
every larger finite horizon `d + k` coincides with horizon `d`.
-/
theorem boundedActionFuture_stable_after_step_eq {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier) (d : Nat)
    (hEq : ∀ x y,
      (F.boundedActionFutureFamily step (d + 1)).indistinguishable x y ↔
        (F.boundedActionFutureFamily step d).indistinguishable x y) :
    ∀ k x y,
      (F.boundedActionFutureFamily step (d + k)).indistinguishable x y ↔
        (F.boundedActionFutureFamily step d).indistinguishable x y := by
  intro k
  induction k with
  | zero =>
      intro x y
      rfl
  | succ k ih =>
      intro x y
      have hStep :
          (F.boundedActionFutureFamily step (d + (k + 1))).indistinguishable x y ↔
            F.actionRefinementOperator step
              (fun a b => (F.boundedActionFutureFamily step (d + k)).indistinguishable a b)
              x y := by
        have hAssoc : d + (k + 1) = (d + k) + 1 := (Nat.add_assoc d k 1).symm
        rw [hAssoc]
        exact F.boundedActionFuture_succ_iff step (d + k) x y
      rw [hStep]
      constructor
      · rintro ⟨hPres, hNext⟩
        apply (hEq x y).1
        apply (F.boundedActionFuture_succ_iff step d x y).2
        exact ⟨hPres, fun label => (ih _ _).1 (hNext label)⟩
      · intro hD
        have hD1 := (hEq x y).2 hD
        rcases (F.boundedActionFuture_succ_iff step d x y).1 hD1 with ⟨hPres, hNext⟩
        exact ⟨hPres, fun label => (ih _ _).2 (hNext label)⟩

/--
If horizon `d + 1` coincides with horizon `d`, then horizon `d` already equals
the complete unbounded action-future equivalence relation.
-/
theorem boundedActionFuture_eq_actionFuture_of_step_eq {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier) (d : Nat)
    (hEq : ∀ x y,
      (F.boundedActionFutureFamily step (d + 1)).indistinguishable x y ↔
        (F.boundedActionFutureFamily step d).indistinguishable x y)
    (x y : S.Carrier) :
    (F.boundedActionFutureFamily step d).indistinguishable x y ↔
      (F.actionFutureFamily step).indistinguishable x y := by
  rw [F.actionFuture_iff_all_bounded step x y]
  constructor
  · intro hD m
    by_cases hmd : m ≤ d
    · exact F.boundedActionFuture_monotone step hmd hD
    · have hdm : d ≤ m := Nat.le_of_not_ge hmd
      have hm : m = d + (m - d) := (Nat.add_sub_of_le hdm).symm
      rw [hm]
      exact (F.boundedActionFuture_stable_after_step_eq step d hEq (m - d) x y).2 hD
  · intro hAll
    exact hAll d

section FiniteCarrier

open scoped Classical

variable [Fintype S.Carrier]

/-- The equivalence class of state `x` at finite horizon `d` as a `Finset`. -/
noncomputable def horizonClass {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier) (d : Nat) (x : S.Carrier) :
    Finset S.Carrier :=
  Finset.univ.filter (fun y => (F.boundedActionFutureFamily step d).indistinguishable x y)

/-- The finite partition of `S.Carrier` into horizon-`d` equivalence classes. -/
noncomputable def horizonPartition {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier) (d : Nat) :
    Finset (Finset S.Carrier) :=
  Finset.univ.image (F.horizonClass step d)

/-- Exact number of horizon-`d` equivalence classes. -/
noncomputable def horizonClassCount {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier) (d : Nat) : Nat :=
  (F.horizonPartition step d).card

theorem mem_horizonClass_iff {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier) (d : Nat) (x y : S.Carrier) :
    y ∈ F.horizonClass step d x ↔
      (F.boundedActionFutureFamily step d).indistinguishable x y := by
  simp [horizonClass]

theorem self_mem_horizonClass {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier) (d : Nat) (x : S.Carrier) :
    x ∈ F.horizonClass step d x := by
  rw [F.mem_horizonClass_iff]
  intro _
  rfl

theorem horizonClass_eq_iff {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier) (d : Nat) (x y : S.Carrier) :
    F.horizonClass step d x = F.horizonClass step d y ↔
      (F.boundedActionFutureFamily step d).indistinguishable x y := by
  constructor
  · intro hEq
    have hy : y ∈ F.horizonClass step d x := by
      rw [hEq]
      exact F.self_mem_horizonClass step d y
    exact (F.mem_horizonClass_iff step d x y).1 hy
  · intro hInd
    ext z
    simp only [F.mem_horizonClass_iff]
    constructor
    · intro hxz idx
      exact (hInd idx).symm.trans (hxz idx)
    · intro hyz idx
      exact (hInd idx).trans (hyz idx)

theorem horizonClassCount_le_card {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier) (d : Nat) :
    F.horizonClassCount step d ≤ Fintype.card S.Carrier := by
  unfold horizonClassCount horizonPartition
  calc
    (Finset.univ.image (F.horizonClass step d)).card ≤ (Finset.univ : Finset S.Carrier).card :=
      Finset.card_image_le
    _ = Fintype.card S.Carrier := Finset.card_univ

theorem horizonClassCount_pos_of_nonempty {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier) (d : Nat) [Nonempty S.Carrier] :
    1 ≤ F.horizonClassCount step d := by
  obtain ⟨x0⟩ := ‹Nonempty S.Carrier›
  have hmem : F.horizonClass step d x0 ∈ F.horizonPartition step d :=
    Finset.mem_image.2 ⟨x0, Finset.mem_univ x0, rfl⟩
  exact Finset.card_pos.2 ⟨_, hmem⟩

/-- Coarsening map from horizon-(d+1) classes to their unique enclosing horizon-d class. -/
private noncomputable def coarsenClass {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier) (d : Nat) (C : Finset S.Carrier) :
    Finset S.Carrier :=
  Finset.univ.filter (fun z => ∃ w ∈ C, (F.boundedActionFutureFamily step d).indistinguishable w z)

private theorem coarsenClass_horizonClass_succ {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier) (d : Nat) (x : S.Carrier) :
    F.coarsenClass step d (F.horizonClass step (d + 1) x) = F.horizonClass step d x := by
  ext z
  simp only [coarsenClass, horizonClass, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, hxw1, hwzd⟩
    have hxwd : (F.boundedActionFutureFamily step d).indistinguishable x w :=
      F.boundedActionFuture_monotone step (Nat.le_succ d) hxw1
    intro idx
    exact (hxwd idx).trans (hwzd idx)
  · intro hxzd
    exact ⟨x, fun _ => rfl, hxzd⟩

/--
Every strict refinement step between horizon `d` and horizon `d + 1` strictly
increases the partition class count.
-/
theorem horizonClassCount_lt_of_strict_refinement {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier) (d : Nat)
    (hStrict : ¬ ∀ x y,
      (F.boundedActionFutureFamily step (d + 1)).indistinguishable x y ↔
        (F.boundedActionFutureFamily step d).indistinguishable x y) :
    F.horizonClassCount step d < F.horizonClassCount step (d + 1) := by
  -- Extract a witness pair (x0, y0) equivalent at horizon d but separated at horizon d + 1
  have hWitness :
      ∃ x0 y0,
        (F.boundedActionFutureFamily step d).indistinguishable x0 y0 ∧
        ¬ (F.boundedActionFutureFamily step (d + 1)).indistinguishable x0 y0 := by
    apply Classical.byContradiction
    intro hNo
    apply hStrict
    intro x y
    constructor
    · exact F.boundedActionFuture_monotone step (Nat.le_succ d)
    · intro hD
      apply Classical.byContradiction
      intro hNotD1
      exact hNo ⟨x, y, hD, hNotD1⟩
  rcases hWitness with ⟨x0, y0, hEqD, hNeqD1⟩
  let cx := F.horizonClass step (d + 1) x0
  let cy := F.horizonClass step (d + 1) y0
  have hcx_mem : cx ∈ F.horizonPartition step (d + 1) :=
    Finset.mem_image.2 ⟨x0, Finset.mem_univ x0, rfl⟩
  have hcy_mem : cy ∈ F.horizonPartition step (d + 1) :=
    Finset.mem_image.2 ⟨y0, Finset.mem_univ y0, rfl⟩
  have hne : cx ≠ cy := by
    intro hEq
    exact hNeqD1 ((F.horizonClass_eq_iff step (d + 1) x0 y0).1 hEq)
  -- Removing `cy` still maps onto ALL of `horizonPartition step d` under `coarsenClass step d`!
  have hSub :
      F.horizonPartition step d ⊆
        ((F.horizonPartition step (d + 1)).erase cy).image (F.coarsenClass step d) := by
    intro D hD
    rcases Finset.mem_image.1 hD with ⟨z, _, rfl⟩
    by_cases hz : F.horizonClass step (d + 1) z = cy
    · refine Finset.mem_image.2 ⟨cx, Finset.mem_erase.2 ⟨hne, hcx_mem⟩, ?_⟩
      rw [F.coarsenClass_horizonClass_succ step d x0]
      have hyz1 : (F.boundedActionFutureFamily step (d + 1)).indistinguishable y0 z :=
        (F.horizonClass_eq_iff step (d + 1) y0 z).1 hz.symm
      have hyzd : (F.boundedActionFutureFamily step d).indistinguishable y0 z :=
        F.boundedActionFuture_monotone step (Nat.le_succ d) hyz1
      have hxzd : (F.boundedActionFutureFamily step d).indistinguishable x0 z :=
        fun idx => (hEqD idx).trans (hyzd idx)
      exact (F.horizonClass_eq_iff step d x0 z).2 hxzd
    · refine Finset.mem_image.2
        ⟨F.horizonClass step (d + 1) z,
          Finset.mem_erase.2 ⟨hz, Finset.mem_image.2 ⟨z, Finset.mem_univ z, rfl⟩⟩,
          F.coarsenClass_horizonClass_succ step d z⟩
  have hLe :
      F.horizonClassCount step d ≤ ((F.horizonPartition step (d + 1)).erase cy).card := by
    unfold horizonClassCount
    exact le_trans (Finset.card_le_card hSub) Finset.card_image_le
  have hEraseLt :
      ((F.horizonPartition step (d + 1)).erase cy).card <
        (F.horizonPartition step (d + 1)).card :=
    Finset.card_erase_lt_of_mem hcy_mem
  exact lt_of_le_of_lt hLe hEraseLt

/--
If no stabilization occurs strictly before step `k`, then the partition class count
has increased by at least `k` from horizon `0`.
-/
private theorem horizonClassCount_ge_of_no_early_stab {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier) :
    ∀ k,
      (∀ d < k, ¬ ∀ x y,
        (F.boundedActionFutureFamily step (d + 1)).indistinguishable x y ↔
          (F.boundedActionFutureFamily step d).indistinguishable x y) →
      F.horizonClassCount step 0 + k ≤ F.horizonClassCount step k := by
  intro k
  induction k with
  | zero =>
      intro _
      exact Nat.le_refl _
  | succ k ih =>
      intro hNo
      have hPrev : F.horizonClassCount step 0 + k ≤ F.horizonClassCount step k :=
        ih (fun d hd => hNo d (Nat.lt_succ_of_lt hd))
      have hLt : F.horizonClassCount step k < F.horizonClassCount step (k + 1) :=
        F.horizonClassCount_lt_of_strict_refinement step k (hNo k (Nat.lt_succ_self k))
      omega

/--
Sharp Moore Stabilization Theorem: on any finite state space, finite-horizon
observer equivalence stabilizes no later than horizon `|S| - κ(0)` (and hence
no later than `|S| - 1`).
-/
theorem finite_actionFuture_stabilizes_sharp {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier) (x y : S.Carrier) :
    (F.boundedActionFutureFamily step (Fintype.card S.Carrier - F.horizonClassCount step 0)).indistinguishable x y ↔
      (F.actionFutureFamily step).indistinguishable x y := by
  let k := Fintype.card S.Carrier - F.horizonClassCount step 0
  -- There must exist some `d ≤ k` where horizon `d + 1` equals horizon `d`!
  have hExistsStab :
      ∃ d ≤ k, ∀ a b,
        (F.boundedActionFutureFamily step (d + 1)).indistinguishable a b ↔
          (F.boundedActionFutureFamily step d).indistinguishable a b := by
    apply Classical.byContradiction
    intro hNo
    have hStrictAll : ∀ d < k + 1, ¬ ∀ a b,
        (F.boundedActionFutureFamily step (d + 1)).indistinguishable a b ↔
          (F.boundedActionFutureFamily step d).indistinguishable a b := by
      intro d hd hEq
      exact hNo ⟨d, Nat.le_of_lt_succ hd, hEq⟩
    have hGrow := F.horizonClassCount_ge_of_no_early_stab step (k + 1) hStrictAll
    have hBound := F.horizonClassCount_le_card step (k + 1)
    have hC0Le := F.horizonClassCount_le_card step 0
    omega
  rcases hExistsStab with ⟨d, hdk, hEqD⟩
  constructor
  · intro hK
    have hD : (F.boundedActionFutureFamily step d).indistinguishable x y :=
      F.boundedActionFuture_monotone step hdk hK
    exact (F.boundedActionFuture_eq_actionFuture_of_step_eq step d hEqD x y).1 hD
  · intro hInf
    exact (F.actionFuture_iff_all_bounded step x y).1 hInf k

/--
Moore Stabilization Theorem: on any finite state space of cardinality `|S|`,
complete action-future indistinguishability coincides identically with bounded
horizon `|S| - 1`.
-/
theorem finite_actionFuture_stabilizes {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier) (x y : S.Carrier) :
    (F.boundedActionFutureFamily step (Fintype.card S.Carrier - 1)).indistinguishable x y ↔
      (F.actionFutureFamily step).indistinguishable x y := by
  have : Nonempty S.Carrier := ⟨x⟩
  have hPos : 1 ≤ F.horizonClassCount step 0 :=
    F.horizonClassCount_pos_of_nonempty step 0
  have hLe : Fintype.card S.Carrier - F.horizonClassCount step 0 ≤ Fintype.card S.Carrier - 1 :=
    Nat.sub_le_sub_left hPos (Fintype.card S.Carrier)
  constructor
  · intro hN1
    exact (F.finite_actionFuture_stabilizes_sharp step x y).1
      (F.boundedActionFuture_monotone step hLe hN1)
  · intro hInf
    exact (F.actionFuture_iff_all_bounded step x y).1 hInf (Fintype.card S.Carrier - 1)

/--
Bounded Shortest-Witness Theorem: if two states in a finite system of size `|S|`
are not future-equivalent, there exists a finite distinguishing action word of
length at most `|S| - 1`.
-/
theorem exists_short_distinguishing_witness_finite {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier) (x y : S.Carrier)
    (h : ¬ (F.actionFutureFamily step).indistinguishable x y) :
    ∃ word index,
      word.length ≤ Fintype.card S.Carrier - 1 ∧
      (F.component index).encode (actionWordIterate step word x) ≠
        (F.component index).encode (actionWordIterate step word y) := by
  have hNotB :
      ¬ (F.boundedActionFutureFamily step (Fintype.card S.Carrier - 1)).indistinguishable x y := by
    intro hB
    exact h ((F.finite_actionFuture_stabilizes step x y).1 hB)
  exact F.exists_bounded_distinguishing_witness step (Fintype.card S.Carrier - 1) x y hNotB

end FiniteCarrier

end RepresentationFamily

end VLMath
