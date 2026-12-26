import VLMath.Core.FiniteHorizonObserver

/-!
# A minimal hidden-reservoir counterexample

Two states can have identical present observations while differing in a
latent coordinate that a future action exposes. This finite model is not a
physical energy model; it is a counterexample to the inference that present
observational equivalence alone guarantees predictive equivalence.
-/

namespace VLMath.Examples

/-- The visible coordinate and a currently hidden reservoir bit. -/
structure ReservoirState where
  visible : Bool
  reservoir : Bool
  deriving DecidableEq, Repr

/-- A probe that copies the hidden reservoir into the visible coordinate. -/
inductive ReservoirProbe where
  | reveal
  deriving DecidableEq, Repr

/-- The probe transition; the reservoir itself is retained. -/
def reservoirStep : ReservoirProbe → ReservoirState → ReservoirState
  | .reveal, state =>
      { visible := state.reservoir, reservoir := state.reservoir }

/-- The source carrier for the toy system. -/
def reservoirStructure : Structure.{0} where
  Carrier := ReservoirState

/-- The only present observer reads the visible bit and ignores the reservoir. -/
def reservoirObservers :
    RepresentationFamily.{0, 0, 0} reservoirStructure PUnit where
  component := fun _ =>
    { Code := Bool
      encode := fun state => state.visible }

/-- Both states look identical before the revealing action. -/
def reservoirLow : ReservoirState := ⟨false, false⟩
def reservoirHigh : ReservoirState := ⟨false, true⟩

theorem reservoir_states_presently_indistinguishable :
    reservoirObservers.indistinguishable reservoirLow reservoirHigh := by
  intro index
  rfl

/--
The future-observer family separates the two states: the one-step reveal
probe exposes their different reservoir bits.
-/
theorem future_observer_separates_reservoir_states :
    ¬ (reservoirObservers.actionFutureFamily reservoirStep).indistinguishable
        reservoirLow reservoirHigh := by
  intro hFuture
  have hTrace :=
    (reservoirObservers.actionFutureIndistinguishable_iff
      reservoirStep reservoirLow reservoirHigh).mp hFuture
  have hReveal := hTrace [ReservoirProbe.reveal] PUnit.unit
  simp [reservoirObservers, reservoirStep, reservoirLow, reservoirHigh,
    RepresentationFamily.actionWordIterate] at hReveal

/--
This pair is a concrete witness that the present observer kernel is strictly
coarser than the future-observer kernel.
-/
theorem future_kernel_strictly_refines_present :
    reservoirObservers.indistinguishable reservoirLow reservoirHigh ∧
      ¬ (reservoirObservers.actionFutureFamily reservoirStep).indistinguishable
        reservoirLow reservoirHigh :=
  ⟨reservoir_states_presently_indistinguishable,
    future_observer_separates_reservoir_states⟩

end VLMath.Examples
