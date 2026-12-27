import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

universe u v w

namespace VLMath

/--
A finite multiplicative ledger transforms by the product of its factorwise
transport weights.

The source and target may be different presentations of the same object,
connected by an equivalence. Each factor is allowed to change, provided its
change is recorded by an explicit multiplicative weight.
-/
theorem finiteProduct_transport_law
    {ι : Type w} [Fintype ι]
    {A : Type u} {B : Type v}
    {M : Type*} [CommMonoid M]
    (presentation : A ≃ B)
    (sourceFactor : ι → A → M)
    (targetFactor : ι → B → M)
    (weight : ι → M)
    (transport :
      ∀ i x, targetFactor i (presentation x) =
        weight i * sourceFactor i x)
    (x : A) :
    (∏ i, targetFactor i (presentation x)) =
      (∏ i, weight i) * (∏ i, sourceFactor i x) := by
  calc
    (∏ i, targetFactor i (presentation x)) =
        ∏ i, (weight i * sourceFactor i x) := by
          apply Finset.prod_congr rfl
          intro i hi
          exact transport i x
    _ = (∏ i, weight i) * (∏ i, sourceFactor i x) := by
          rw [Finset.prod_mul_distrib]

/--
If the product of all factorwise transport weights is the identity, the
composite multiplicative ledger is invariant under the presentation change.
This is the compensation principle: individual factors may move while their
normalized aggregate remains fixed.
-/
theorem finiteProduct_transport_invariant
    {ι : Type w} [Fintype ι]
    {A : Type u} {B : Type v}
    {M : Type*} [CommMonoid M]
    (presentation : A ≃ B)
    (sourceFactor : ι → A → M)
    (targetFactor : ι → B → M)
    (weight : ι → M)
    (transport :
      ∀ i x, targetFactor i (presentation x) =
        weight i * sourceFactor i x)
    (weight_product : (∏ i, weight i) = 1)
    (x : A) :
    (∏ i, targetFactor i (presentation x)) =
      ∏ i, sourceFactor i x := by
  rw [finiteProduct_transport_law presentation sourceFactor targetFactor
    weight transport x, weight_product, one_mul]

end VLMath
