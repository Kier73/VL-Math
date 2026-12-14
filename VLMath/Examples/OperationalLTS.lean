import VLMath.Core.OperationalLTS

namespace VLMath.Examples

open VLMath

/--
Classical resource allocator packaged as a `ClassicalLTS`:
- state: `ResourceState` (`used`, `capacity`)
- invariant: `s.used ≤ s.capacity`
- action: allocation request `amount : Nat`
- observer: current `used` count
-/
def classicalAllocatorLTS : ClassicalLTS ResourceState Nat Nat where
  invariant := ResourceState.invariant
  guard := fun amount s => decide (s.used + amount ≤ s.capacity)
  transition := fun amount s => ⟨s.used + amount, s.capacity⟩
  observe := fun s => s.used

/-- Embedded evidence-carrying allocator LTS on the Boolean fragment. -/
def evidenceAllocatorLTS : OperationalLTS ResourceState Nat Nat :=
  OperationalLTS.embed classicalAllocatorLTS

/-- The embedded allocator agrees identically with `ResourceState.allocate`. -/
theorem evidenceAllocator_step_eq_allocate (amount : Nat) (s : ResourceState) :
    (evidenceAllocatorLTS.step amount s).toOption = ResourceState.allocate s amount := by
  unfold evidenceAllocatorLTS
  rw [OperationalLTS.embed_step_toOption]
  unfold ClassicalLTS.step classicalAllocatorLTS ResourceState.allocate
  by_cases h : s.used + amount ≤ s.capacity <;> simp [h]

/-- Every admissible allocation preserves the capacity invariant. -/
theorem evidenceAllocator_preserves_invariant_step :
    ∀ amount s,
      evidenceAllocatorLTS.invariant s →
      Evidence.legacyProjection (evidenceAllocatorLTS.guard amount s) = true →
      evidenceAllocatorLTS.invariant (evidenceAllocatorLTS.transition amount s) := by
  intro amount s _ hAdm
  unfold evidenceAllocatorLTS OperationalLTS.embed classicalAllocatorLTS at hAdm ⊢
  dsimp only at hAdm ⊢
  rw [Evidence.legacyProjection_ofBool] at hAdm
  unfold ResourceState.invariant
  exact of_decide_eq_true hAdm

/-- Any finite trace of allocation requests preserves `used ≤ capacity`. -/
theorem evidenceAllocator_runWord_preserves_invariant
    (w : List Nat) (s : ResourceState) (hInv : ResourceState.invariant s) :
    ResourceState.invariant (evidenceAllocatorLTS.runWord w s) :=
  evidenceAllocatorLTS.runWord_preserves_invariant
    evidenceAllocator_preserves_invariant_step w hInv

/--
Observational equivalence: over every finite allocation trace, the embedded
evidence-carrying allocator produces the exact same observed `used` count as
the classical allocator.
-/
theorem evidenceAllocator_observes_same_as_classical
    (w : List Nat) (s : ResourceState) :
    evidenceAllocatorLTS.observe (evidenceAllocatorLTS.runWord w s) =
      classicalAllocatorLTS.observe (classicalAllocatorLTS.runWord w s) :=
  OperationalLTS.embed_observe_runWord classicalAllocatorLTS w s

/--
External sensor/policy evidence channel that refutes allocations exceeding a
soft safety threshold of 4 units while remaining silent (`noEvidence`) otherwise.
-/
def softLimitSensor : Nat → ResourceState → Evidence :=
  fun amount _ =>
    if amount > 4 then Evidence.ofBool false else Evidence.noEvidence

/-- Multi-source allocator joining capacity guard with the external sensor. -/
def sensorGuardedAllocatorLTS : OperationalLTS ResourceState Nat Nat :=
  evidenceAllocatorLTS.joinGuards softLimitSensor

/--
When an allocation fits within capacity (`used + 5 ≤ 10`) yet the external
sensor refutes it (`5 > 4`), the joined LTS fails closed with `.conflict`
instead of accepting or silently collapsing into classical `false`.
-/
theorem sensorConflict_refuses_allocation :
    sensorGuardedAllocatorLTS.step 5 ⟨0, 10⟩ = .refused .conflict := by
  apply OperationalLTS.joinGuards_conflict_veto
  · decide
  · decide

/-- Because refusal is fail-closed, the conflicting request leaves state unchanged. -/
theorem sensorConflict_preserves_state :
    sensorGuardedAllocatorLTS.runStep 5 ⟨0, 10⟩ = ⟨0, 10⟩ := by
  simp [OperationalLTS.runStep, sensorConflict_refuses_allocation]

end VLMath.Examples
