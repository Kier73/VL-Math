import Mathlib.Tactic
import VLMath.Core.FiniteHorizonObserver

/-!
# Profinite Towers of Finite-Horizon Observer Quotients

Each finite experimental horizon defines a quotient of source states by
indistinguishability at that horizon. Increasing the horizon refines the
quotient, so there are canonical truncation maps from deeper quotients to
shallower ones.

The coherent inverse-limit object records one quotient class at every depth,
with all truncations agreeing. Every source state determines such a coherent
code. Two source states have the same code exactly when no finite action
experiment separates them.

This file constructs the tower and its canonical map. It does not yet prove
compactness or that every coherent code is realizable by a source state.
Those are separate inverse-limit and density/realization questions.
-/

universe u v wIndex wAction

namespace VLMath

namespace RepresentationFamily

variable {S : Structure.{u}} {Index : Type wIndex}
variable (F : RepresentationFamily.{u, v, wIndex} S Index)

/-- The quotient of source states by agreement through a fixed experiment depth. -/
abbrev HorizonQuotient {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier) (depth : Nat) :=
  Quotient (F.boundedActionFutureFamily step depth).setoid

/--
Truncation forgets the newest layer of experiments: a class at depth n+1
determines a unique class at depth n.
-/
def truncateHorizon {Label : Type wAction} (step : Label → S.Carrier → S.Carrier)
    (depth : Nat) :
    F.HorizonQuotient step (depth + 1) → F.HorizonQuotient step depth :=
  Quotient.lift
    (fun source : S.Carrier =>
      (Quotient.mk _ source : F.HorizonQuotient step depth))
    (by
      intro x y h
      exact Quotient.sound
        (F.boundedActionFuture_monotone step (Nat.le_succ depth) h))

/-- Truncation of a represented source state is its shallower class. -/
@[simp] theorem truncateHorizon_mk {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier) (depth : Nat) (x : S.Carrier) :
    F.truncateHorizon step depth (Quotient.mk _ x) = Quotient.mk _ x := by
  rfl

/-- Every finite-horizon class has a representative one level deeper. -/
theorem truncateHorizon_surjective {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier) (depth : Nat) :
    Function.Surjective (F.truncateHorizon step depth) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro x
  exact ⟨Quotient.mk _ x, F.truncateHorizon_mk step depth x⟩

/--
The observer tower is the inverse limit of the finite-horizon quotients:
one class at each depth, with every adjacent truncation agreeing.
-/
@[ext] structure ObserverTower {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier) where
  level : (depth : Nat) → F.HorizonQuotient step depth
  coherent : ∀ depth,
    F.truncateHorizon step depth (level (depth + 1)) = level depth

/-- Every source state has a coherent code in the observer tower. -/
def canonicalTowerCode {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier) (x : S.Carrier) :
    F.ObserverTower step where
  level := fun depth => Quotient.mk _ x
  coherent := by
    intro depth
    exact F.truncateHorizon_mk step depth x

/--
Every finite-horizon quotient class occurs as the corresponding coordinate
of a canonical source-state tower code. This is finite-coordinate
surjectivity, not surjectivity onto the entire inverse limit.
-/
theorem canonicalTowerCode_level_surjective {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier) (depth : Nat) :
    Function.Surjective
      (fun x : S.Carrier => (F.canonicalTowerCode step x).level depth) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro x
  exact ⟨x, rfl⟩

/--
Every finite prefix of a coherent observer tower is represented by one
source state: choose a representative at the deepest requested horizon and
truncate it through the coherence equations. This is the algebraic
cylinder-density statement; it does not imply realization of the entire
infinite tower by one source state.
-/
theorem canonicalTowerCode_matches_finite_prefix {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier)
    (tower : F.ObserverTower step) (depth : Nat) :
    ∃ x : S.Carrier, ∀ level, level ≤ depth →
      (F.canonicalTowerCode step x).level level = tower.level level := by
  obtain ⟨x, hDepth⟩ :=
    F.canonicalTowerCode_level_surjective step depth (tower.level depth)
  refine ⟨x, ?_⟩
  have hdown : ∀ distance, distance ≤ depth →
      (F.canonicalTowerCode step x).level (depth - distance) =
        tower.level (depth - distance) := by
    intro distance
    induction distance with
    | zero =>
        intro _
        simpa using hDepth
    | succ distance ih =>
        intro hBound
        have hPreviousBound : distance ≤ depth :=
          Nat.le_of_succ_le hBound
        have hPrevious := ih hPreviousBound
        let nextLevel := depth - (distance + 1)
        have hIndex : depth - distance = nextLevel + 1 := by
          dsimp [nextLevel]
          omega
        have hAtNext :
            (F.canonicalTowerCode step x).level (nextLevel + 1) =
              tower.level (nextLevel + 1) := by
          rw [hIndex] at hPrevious
          exact hPrevious
        have hTruncated := congrArg (F.truncateHorizon step nextLevel) hAtNext
        rw [(F.canonicalTowerCode step x).coherent nextLevel,
          tower.coherent nextLevel] at hTruncated
        exact hTruncated
  intro level hLevel
  have h := hdown (depth - level) (Nat.sub_le _ _)
  have hIndex : depth - (depth - level) = level := by omega
  rw [hIndex] at h
  exact h

/--
Two source states have the same inverse-limit code exactly when every finite
action experiment gives the same observer outputs.
-/
theorem canonicalTowerCode_eq_iff_actionFutureEquivalent {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier) (x y : S.Carrier) :
    F.canonicalTowerCode step x = F.canonicalTowerCode step y ↔
      (F.actionFutureFamily step).indistinguishable x y := by
  constructor
  · intro hCode
    have hLevel : ∀ depth,
        (Quotient.mk
          (F.boundedActionFutureFamily step depth).setoid x :
            F.HorizonQuotient step depth) =
          Quotient.mk (F.boundedActionFutureFamily step depth).setoid y := by
      intro depth
      exact congrArg (fun code => code.level depth) hCode
    apply (F.actionFuture_iff_all_bounded step x y).2
    intro depth
    exact Quotient.exact (hLevel depth)
  · intro hEquivalent
    ext depth
    exact Quotient.sound
      ((F.actionFuture_iff_all_bounded step x y).1 hEquivalent depth)

end RepresentationFamily
end VLMath
