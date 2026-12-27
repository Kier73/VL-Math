import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import VLMath.Core.RepresentationFamily

open scoped BigOperators

universe u v wIndex wTarget wFactor

namespace VLMath

namespace RepresentationFamily

variable {S : Structure.{u}} {Index : Type wIndex}
variable (F : RepresentationFamily.{u, v, wIndex} S Index)

/--
A finite product of factors, each constant on the family kernel, is itself
constant on that kernel. This is the multiplicative closure law for
observer-compatible arithmetic ledgers.
-/
theorem finiteProduct_preserves_indistinguishable
    {ι : Type wFactor} [Fintype ι]
    {M : Type wTarget} [CommMonoid M]
    (factor : ι → S.Carrier → M)
    (factor_preserves :
      ∀ i x y, F.indistinguishable x y → factor i x = factor i y)
    (x y : S.Carrier)
    (same_observation : F.indistinguishable x y) :
    (∏ i, factor i x) = ∏ i, factor i y := by
  apply Finset.prod_congr rfl
  intro i hi
  exact factor_preserves i x y same_observation

/--
The finite product ledger induced on the canonical information quotient.
Its definition uses the universal quotient factorization already established
for arbitrary observer-compatible maps.
-/
def quotientFiniteProduct
    {ι : Type wFactor} [Fintype ι]
    {M : Type wTarget} [CommMonoid M]
    (factor : ι → S.Carrier → M)
    (factor_preserves :
      ∀ i x y, F.indistinguishable x y → factor i x = factor i y) :
    F.sourceQuotient → M :=
  F.factorThrough
    (fun source => ∏ i, factor i source)
    (by
      intro x y h
      exact F.finiteProduct_preserves_indistinguishable
        factor factor_preserves x y h)

/--
The quotient of a finite product agrees with the product of the individually
descended factors. This is the factorwise assembly law for a finite ledger.
-/
theorem quotientFiniteProduct_eq_product
    {ι : Type wFactor} [Fintype ι]
    {M : Type wTarget} [CommMonoid M]
    (factor : ι → S.Carrier → M)
    (factor_preserves :
      ∀ i x y, F.indistinguishable x y → factor i x = factor i y)
    (quotientState : F.sourceQuotient) :
    F.quotientFiniteProduct factor factor_preserves quotientState =
      ∏ i, F.factorThrough (factor i)
        (fun x y h => factor_preserves i x y h) quotientState := by
  induction quotientState using Quotient.inductionOn with
  | _ source => rfl

end RepresentationFamily
end VLMath
