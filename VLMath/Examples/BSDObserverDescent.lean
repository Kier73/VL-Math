import VLMath.Examples.RepresentationFamily

/-!
# BSD-inspired finite observer and arithmetic-ledger experiment

This file is a finite exact model, not a theorem about elliptic curves or BSD.
It isolates one structural issue in a BSD-style product of arithmetic factors:
a partial observer may retain each visible factor while erasing information
needed by another factor. The full joint representation restores the
distinction and permits the composite ledger to descend to its quotient.
-/

namespace VLMath.Examples.BSDObserverDescent

open VLMath

/-- A two-coordinate finite source, used as a toy arithmetic state space. -/
abbrev Source := Bool × Bool

/-- Retain only the first coordinate. -/
def firstOnly : RepresentationFamily boolPairStructure Unit where
  component := fun _ => boolPairFirstRepresentation

/-- Retain only the second coordinate. -/
def secondOnly : RepresentationFamily boolPairStructure Unit where
  component := fun _ => boolPairSecondRepresentation

/-- A local arithmetic factor visible to the first observer. -/
def firstLocalFactor (x : Source) : Nat :=
  if x.1 then 2 else 1

/-- A second local factor, invisible to the first observer. -/
def secondLocalFactor (x : Source) : Nat :=
  if x.2 then 3 else 1

/-- The composite toy leading coefficient: a product of local factors. -/
def toyLeadingCoefficient (x : Source) : Nat :=
  firstLocalFactor x * secondLocalFactor x

/-- The first local factor is constant on every first-observer fiber. -/
theorem firstFactor_descends :
    ∀ x y, firstOnly.indistinguishable x y →
      firstLocalFactor x = firstLocalFactor y := by
  intro x y h
  have hFirst := h ()
  change x.1 = y.1 at hFirst
  simp [firstLocalFactor, hFirst]

/-- The second local factor does not descend through the first observer. -/
theorem secondFactor_does_not_descend :
    ¬ (∀ x y, firstOnly.indistinguishable x y →
      secondLocalFactor x = secondLocalFactor y) := by
  intro h
  have hSame := h (false, false) (false, true) (by
    intro index
    cases index
    rfl)
  norm_num [secondLocalFactor] at hSame

/--
Even the composite product fails to descend through the first observer:
the first coordinate is fixed while the hidden second coordinate changes.
-/
theorem compositeLedger_does_not_descend :
    ¬ (∀ x y, firstOnly.indistinguishable x y →
      toyLeadingCoefficient x = toyLeadingCoefficient y) := by
  intro h
  have hSame := h (false, false) (false, true) (by
    intro index
    cases index
    rfl)
  norm_num [toyLeadingCoefficient, firstLocalFactor,
    secondLocalFactor] at hSame

/-- The joint two-coordinate family distinguishes every source state. -/
theorem joint_family_kernel_is_equality (x y : Source) :
    boolPairRepresentationFamily.indistinguishable x y ↔ x = y := by
  exact boolPair_family_kernel_iff_source_equality x y

/--
Once both coordinates are observed, the complete product ledger is constant
on every joint fiber and therefore factors through the canonical quotient.
-/
def quotientLedger :
    boolPairRepresentationFamily.sourceQuotient → Nat :=
  boolPairRepresentationFamily.factorThrough
    toyLeadingCoefficient
    (by
      intro x y h
      have hxy : x = y :=
        (joint_family_kernel_is_equality x y).1 h
      cases hxy
      rfl)

/-- The quotient ledger reproduces the exact source ledger on every state. -/
theorem quotientLedger_correct (x : Source) :
    quotientLedger (Quotient.mk boolPairRepresentationFamily.setoid x) =
      toyLeadingCoefficient x :=
  boolPairRepresentationFamily.factorThrough_mk
    toyLeadingCoefficient
    (by
      intro left right h
      have hxy : left = right :=
        (joint_family_kernel_is_equality left right).1 h
      cases hxy
      rfl)
    x

/--
The descended ledger is unique: no alternative quotient implementation can
disagree on a represented source state.
-/
theorem quotientLedger_unique
    (candidate : boolPairRepresentationFamily.sourceQuotient → Nat)
    (hCandidate : ∀ x,
      candidate (Quotient.mk boolPairRepresentationFamily.setoid x) =
        toyLeadingCoefficient x) :
    candidate = quotientLedger := by
  exact boolPairRepresentationFamily.factorThrough_unique
    toyLeadingCoefficient
    (by
      intro left right h
      have hxy : left = right :=
        (joint_family_kernel_is_equality left right).1 h
      cases hxy
      rfl)
    candidate hCandidate

end VLMath.Examples.BSDObserverDescent
