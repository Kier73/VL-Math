import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import VLMath.Core.RepresentationFamily

universe u v wIndex

/-!
# Layered translation with an explicit exchange ledger

This module isolates one deliberately modest algebraic fact: when two
translations use a common energy ledger and their interface coordinates
agree, their exchange terms compose additively.

No positivity, finite upper bound, compactness, or fixed magnitude is assumed
for the exchange function. This is an accounting identity under the declared
common-ledger hypothesis, not a claim that every physical translation obeys
that hypothesis.
-/

namespace VLMath

/--
A translation between two state spaces, together with energy coordinates
expressed in one common real-valued ledger and an explicit signed exchange
term. The exchange term is unrestricted: it may be positive, negative, or
vary without a declared global bound.
-/
structure LayerEnergyTranslation (Source Target : Type*) where
  translate : Source → Target
  energyBefore : Source → ℝ
  energyAfter : Target → ℝ
  exchange : Source → ℝ
  balance : ∀ source,
    energyAfter (translate source) =
      energyBefore source + exchange source

/--
Two adjacent translations compose when the energy coordinate measured at
the first translation's output agrees with the coordinate used at the
second translation's input.
-/
theorem LayerEnergyTranslation.compose_balance
    {A B C : Type*}
    (first : LayerEnergyTranslation A B)
    (second : LayerEnergyTranslation B C)
    (interface_agrees :
      ∀ middle, first.energyAfter middle = second.energyBefore middle)
    (source : A) :
    second.energyAfter (second.translate (first.translate source)) =
      first.energyBefore source + first.exchange source +
        second.exchange (first.translate source) := by
  calc
    second.energyAfter (second.translate (first.translate source)) =
        second.energyBefore (first.translate source) +
          second.exchange (first.translate source) :=
      second.balance (first.translate source)
    _ = first.energyAfter (first.translate source) +
          second.exchange (first.translate source) := by
      rw [interface_agrees]
    _ = first.energyBefore source + first.exchange source +
          second.exchange (first.translate source) := by
      rw [first.balance source]

/--
A chain of two translations has no additional unexplained term beyond the
sum of its declared interface exchanges. This theorem makes no bound on
either exchange term and does not assume that either term is nonnegative.
-/
theorem LayerEnergyTranslation.compose_exchange
    {A B C : Type*}
    (first : LayerEnergyTranslation A B)
    (second : LayerEnergyTranslation B C)
    (interface_agrees :
      ∀ middle, first.energyAfter middle = second.energyBefore middle)
    (source : A) :
    second.energyAfter (second.translate (first.translate source)) -
        first.energyBefore source =
      first.exchange source + second.exchange (first.translate source) := by
  rw [LayerEnergyTranslation.compose_balance
    first second interface_agrees source]
  ring

end VLMath

namespace VLMath

/--
A fixed energy-budget predicate can be evaluated on an observer quotient
exactly when the observer never merges states on opposite sides of that
budget. This is an application of the general predicate-factorization
criterion for representation families.
-/
theorem energy_budget_factors_iff_observer_invariant
    {S : Structure.{u}} {Index : Type wIndex}
    (F : RepresentationFamily.{u, v, wIndex} S Index)
    (energy : S.Carrier → ℝ) (budget : ℝ) :
    (∃ quotientPredicate : F.sourceQuotient → Prop,
      ∀ source,
        (quotientPredicate (Quotient.mk F.setoid source) ↔
          energy source ≤ budget)) ↔
      ∀ x y, F.indistinguishable x y →
        (energy x ≤ budget ↔ energy y ≤ budget) := by
  classical
  constructor
  · rintro ⟨quotientPredicate, hFactors⟩ x y hxy
    have hQuotient :
        Quotient.mk F.setoid x = Quotient.mk F.setoid y :=
      Quotient.sound hxy
    have hPredicate :
        quotientPredicate (Quotient.mk F.setoid x) ↔
          quotientPredicate (Quotient.mk F.setoid y) := by
      rw [hQuotient]
    exact (hFactors x).symm.trans (hPredicate.trans (hFactors y))
  · intro hInvariant
    let quotientPredicate : F.sourceQuotient → Prop :=
      Quotient.lift (fun source => energy source ≤ budget) (by
        intro x y hxy
        exact propext (hInvariant x y hxy))
    refine ⟨quotientPredicate, ?_⟩
    intro source
    rfl

end VLMath

/-!
## Typed energy ledgers across material layers

The common-real-ledger structure above is useful when a calibrated scalar
coordinate is justified. This second structure does not require that choice.
Each layer may use its own additive energy-coordinate type, and a translation
carries an explicit additive map into the target layer's coordinate system.
The map is not assumed to be an isometry, order-preserving, bounded, or
surjective. Those properties must be established for a particular physical
model rather than imposed universally.
-/

/--
A translation between layers with potentially different additive energy
coordinate spaces. The target-layer balance is expressed after applying the
declared conversion map to the source coordinate and adding the signed
interface exchange. The coordinate spaces may be chosen to include explicit
reservoir or auxiliary-state coordinates.
-/
structure TypedLayerEnergyTranslation
    (Source Target SourceEnergy TargetEnergy : Type*)
    [AddCommGroup SourceEnergy] [AddCommGroup TargetEnergy] where
  translate : Source → Target
  energyBefore : Source → SourceEnergy
  energyAfter : Target → TargetEnergy
  coordinateMap : SourceEnergy →+ TargetEnergy
  exchange : Source → TargetEnergy
  balance : ∀ source,
    energyAfter (translate source) =
      coordinateMap (energyBefore source) + exchange source

namespace TypedLayerEnergyTranslation

variable {A B C EA EB EC : Type*}
variable [AddCommGroup EA] [AddCommGroup EB] [AddCommGroup EC]

/--
Two typed translations compose across a calibrated intermediate coordinate.
The first exchange is transported through the second layer's coordinate map;
the second exchange is then added in the final layer's coordinates.
No universal magnitude bound or positivity condition is assumed.
-/
theorem compose_balance
    (first : TypedLayerEnergyTranslation A B EA EB)
    (second : TypedLayerEnergyTranslation B C EB EC)
    (interface_agrees :
      ∀ middle, first.energyAfter middle = second.energyBefore middle)
    (source : A) :
    second.energyAfter (second.translate (first.translate source)) =
      (second.coordinateMap.comp first.coordinateMap)
          (first.energyBefore source) +
        second.coordinateMap (first.exchange source) +
        second.exchange (first.translate source) := by
  calc
    second.energyAfter (second.translate (first.translate source)) =
        second.coordinateMap (second.energyBefore (first.translate source)) +
          second.exchange (first.translate source) :=
      second.balance (first.translate source)
    _ = second.coordinateMap (first.energyAfter (first.translate source)) +
          second.exchange (first.translate source) := by
      rw [interface_agrees]
    _ = second.coordinateMap
          (first.coordinateMap (first.energyBefore source) +
            first.exchange source) +
          second.exchange (first.translate source) := by
      rw [first.balance source]
    _ = (second.coordinateMap.comp first.coordinateMap)
          (first.energyBefore source) +
          second.coordinateMap (first.exchange source) +
          second.exchange (first.translate source) := by
      simp only [map_add, AddMonoidHom.comp_apply]

/--
The net final-coordinate exchange of a two-layer path is the transported
first exchange plus the second exchange. This identity is useful when
comparing alternative paths through different material layers.
-/
theorem compose_net_exchange
    (first : TypedLayerEnergyTranslation A B EA EB)
    (second : TypedLayerEnergyTranslation B C EB EC)
    (interface_agrees :
      ∀ middle, first.energyAfter middle = second.energyBefore middle)
    (source : A) :
    second.energyAfter (second.translate (first.translate source)) -
        (second.coordinateMap.comp first.coordinateMap)
          (first.energyBefore source) =
      second.coordinateMap (first.exchange source) +
        second.exchange (first.translate source) := by
  rw [compose_balance first second interface_agrees source]
  abel


/--
Compose two compatible typed translations into a single typed translation.
This packages the two-edge balance theorem as a reusable arrow, so longer
paths can be built by repeated composition. The interface agreement is an
explicit argument rather than an implicit identification of coordinates.
-/
def compose
    (first : TypedLayerEnergyTranslation A B EA EB)
    (second : TypedLayerEnergyTranslation B C EB EC)
    (interface_agrees :
      ∀ middle, first.energyAfter middle = second.energyBefore middle) :
    TypedLayerEnergyTranslation A C EA EC where
  translate := fun source => second.translate (first.translate source)
  energyBefore := first.energyBefore
  energyAfter := second.energyAfter
  coordinateMap := second.coordinateMap.comp first.coordinateMap
  exchange := fun source =>
    second.coordinateMap (first.exchange source) +
      second.exchange (first.translate source)
  balance := by
    intro source
    calc
      second.energyAfter (second.translate (first.translate source)) =
          (second.coordinateMap.comp first.coordinateMap)
              (first.energyBefore source) +
            second.coordinateMap (first.exchange source) +
            second.exchange (first.translate source) :=
        compose_balance first second interface_agrees source
      _ = (second.coordinateMap.comp first.coordinateMap)
              (first.energyBefore source) +
            (second.coordinateMap (first.exchange source) +
              second.exchange (first.translate source)) := by
        rw [add_assoc]

/-- The packaged composite retains the expected translated exchange. -/
theorem compose_exchange
    (first : TypedLayerEnergyTranslation A B EA EB)
    (second : TypedLayerEnergyTranslation B C EB EC)
    (interface_agrees :
      ∀ middle, first.energyAfter middle = second.energyBefore middle)
    (source : A) :
    (compose first second interface_agrees).exchange source =
      second.coordinateMap (first.exchange source) +
        second.exchange (first.translate source) := by
  rfl

end TypedLayerEnergyTranslation
