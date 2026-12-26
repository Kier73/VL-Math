import VLMath.Core.FiniteHorizonObserver

/-!
# Minimality of the future-observer state

A deterministic state abstraction is predictive only if equality in its
abstract state is preserved by every action and implies equality of present
observations. Under those assumptions, its kernel is contained in the
all-future observer kernel.

Thus the future-observer quotient is the coarsest transition-congruent
refinement of the present observer kernel. Any other such abstraction may
retain more distinctions, but cannot safely merge a pair that the future
observer separates.
-/

namespace VLMath

namespace RepresentationFamily

universe u v wIndex wAction wAbstract

variable {S : Structure.{u}} {Index : Type wIndex}
variable (F : RepresentationFamily.{u, v, wIndex} S Index)

/--
Any deterministic abstract state map that preserves present observations
and is a congruence for every action must preserve all future observations.

Equivalently, equality under the abstract state map implies
action-future indistinguishability. This is the factor-level minimality
property of the future-observer quotient.
-/
theorem predictive_abstraction_refines_future
    {Label : Type wAction} {AbstractState : Type wAbstract}
    (step : Label → S.Carrier → S.Carrier)
    (abstractState : S.Carrier → AbstractState)
    (present :
      ∀ x y, abstractState x = abstractState y →
        F.indistinguishable x y)
    (transition_congruent :
      ∀ label x y, abstractState x = abstractState y →
        abstractState (step label x) = abstractState (step label y))
    {x y : S.Carrier}
    (sameAbstractState : abstractState x = abstractState y) :
    (F.actionFutureFamily step).indistinguishable x y :=
  F.action_stable_relation_subrelation_future step
    (fun left right => abstractState left = abstractState right)
    present transition_congruent sameAbstractState

end RepresentationFamily
end VLMath
