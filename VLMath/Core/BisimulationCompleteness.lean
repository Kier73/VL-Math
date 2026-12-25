import VLMath.Core.OperationalBisimulation
import VLMath.Core.FutureRefinementOperator

universe u v w

/-!
# Outcome-Sensitive Operational Bisimulation: Greatest Fixed Point, Counterexample & Completeness

Resolves Follow-on Questions 1 & 5 of `docs/FRONTIER_MATH_SYNTHESIS.md`:
1. Defines the monotone one-step outcome-sensitive bisimulation operator `bisimOperator`
   and proves that greatest outcome-sensitive bisimilarity `bisimilar` is its exact
   greatest fixed point.
2. Constructs an explicit 2-state `OperationalLTS` counterexample (`refusalCounterexampleLTS`)
   proving `futureEquiv` does NOT imply `bisimilar`: hiding distinct refusal reasons
   (`.refuted` vs `.conflict`) under fail-closed `runStep` is provably unsound.
3. Defines the outcome-lifted observer family `outcomeLiftedFamily` exposing both `M.observe`
   and per-action outcome tags (`none` = accepted, `some r` = refused with reason `r`),
   and proves the exact bidirectional completeness bridge:
     `M.bisimilar x y ↔ (M.outcomeLiftedFamily.actionFutureFamily M.runStep).indistinguishable x y`.
-/

namespace VLMath

namespace OperationalLTS

variable {State : Type u} {Action : Type v} {Obs : Type w}

/-- One-step monotone refinement operator for outcome-sensitive bisimulation. -/
def bisimOperator (M : OperationalLTS State Action Obs)
    (R : State → State → Prop) : State → State → Prop :=
  fun x y =>
    M.observe x = M.observe y ∧
    ∀ a, match M.step a x, M.step a y with
      | .accepted x', .accepted y' => R x' y'
      | .refused r, .refused r' => r = r'
      | _, _ => False

/-- `IsBisimulation R` is identically post-fixed-point inclusion `R ⊆ bisimOperator M R`. -/
theorem isBisimulation_iff_sub_bisimOperator
    (M : OperationalLTS State Action Obs) (R : State → State → Prop) :
    M.IsBisimulation R ↔ ∀ x y, R x y → M.bisimOperator R x y := by
  constructor
  · intro h x y hxy
    exact h hxy
  · intro h x y hxy
    exact h x y hxy

/-- Monotonicity of the outcome-sensitive bisimulation operator. -/
theorem bisimOperator_monotone (M : OperationalLTS State Action Obs)
    {R Q : State → State → Prop} (hRQ : ∀ x y, R x y → Q x y) :
    ∀ x y, M.bisimOperator R x y → M.bisimOperator Q x y := by
  intro x y ⟨hObs, hStep⟩
  refine ⟨hObs, fun a => ?_⟩
  have ha := hStep a
  cases hx : M.step a x with
  | accepted x' =>
      cases hy : M.step a y with
      | accepted y' =>
          rw [hx, hy] at ha
          exact hRQ x' y' ha
      | refused r' =>
          rw [hx, hy] at ha
          exact ha
  | refused r =>
      cases hy : M.step a y with
      | accepted y' =>
          rw [hx, hy] at ha
          exact ha
      | refused r' =>
          rw [hx, hy] at ha
          exact ha

/-- Greatest outcome-sensitive operational bisimilarity: union of all bisimulations. -/
def bisimilar (M : OperationalLTS State Action Obs) (x y : State) : Prop :=
  ∃ R : State → State → Prop, M.IsBisimulation R ∧ R x y

/-- `bisimilar` is itself an outcome-sensitive operational bisimulation. -/
theorem bisimilar_isBisimulation (M : OperationalLTS State Action Obs) :
    M.IsBisimulation M.bisimilar := by
  intro x y ⟨R, hR, hxy⟩
  refine ⟨(hR hxy).1, fun a => ?_⟩
  have ha := (hR hxy).2 a
  cases hx : M.step a x with
  | accepted x' =>
      cases hy : M.step a y with
      | accepted y' =>
          rw [hx, hy] at ha
          exact ⟨R, hR, ha⟩
      | refused r' =>
          rw [hx, hy] at ha
          exact ha
  | refused r =>
      cases hy : M.step a y with
      | accepted y' =>
          rw [hx, hy] at ha
          exact ha
      | refused r' =>
          rw [hx, hy] at ha
          exact ha

/-- Fixed-point equation: `bisimilar` is a fixed point of `bisimOperator`. -/
theorem bisimilar_fixedPoint_iff (M : OperationalLTS State Action Obs) (x y : State) :
    M.bisimilar x y ↔ M.bisimOperator M.bisimilar x y := by
  constructor
  · intro h
    exact M.bisimilar_isBisimulation h
  · intro hStep
    -- `R' := bisimilar ∨ {(x,y)}` (or simply `bisimOperator bisimilar`) is a bisimulation!
    refine ⟨M.bisimOperator M.bisimilar, ?_, hStep⟩
    intro a b hab
    exact M.bisimOperator_monotone (fun u v huv => M.bisimilar_isBisimulation huv) a b hab

/--
Greatest-fixed-point theorem: every fixed point (in fact every post-fixed point)
of `bisimOperator` is contained in `bisimilar`.
-/
theorem bisimilar_greatestFixedPoint (M : OperationalLTS State Action Obs)
    (R : State → State → Prop)
    (hPost : ∀ x y, R x y → M.bisimOperator R x y)
    {x y : State} (hxy : R x y) :
    M.bisimilar x y :=
  ⟨R, (M.isBisimulation_iff_sub_bisimOperator R).2 hPost, hxy⟩

/-! ## Explicit Counterexample: `futureEquiv` Does NOT Imply `bisimilar` -/

/--
Two-state evidence-carrying LTS where `false` fails closed with `.refuted` and
`true` fails closed with `.conflict`, while both have identical observations and
identical fail-closed self-loops under `runStep`.
-/
def refusalCounterexampleLTS : OperationalLTS Bool PUnit PUnit where
  invariant := fun _ => True
  guard := fun _ s => if s then Evidence.conflict else Evidence.ofBool false
  transition := fun _ s => s
  observe := fun _ => PUnit.unit

theorem refusalCounterexample_futureEquiv :
    refusalCounterexampleLTS.futureEquiv false true := by
  intro w
  rfl

theorem refusalCounterexample_not_bisimilar :
    ¬ refusalCounterexampleLTS.bisimilar false true := by
  rintro ⟨R, hR, hft⟩
  have hStep := (hR hft).2 PUnit.unit
  have hf : refusalCounterexampleLTS.step PUnit.unit false = .refused .refuted := by
    simp [refusalCounterexampleLTS, step, Evidence.ofBool, Evidence.status]
  have ht : refusalCounterexampleLTS.step PUnit.unit true = .refused .conflict := by
    simp [refusalCounterexampleLTS, step, Evidence.conflict, Evidence.status]
  rw [hf, ht] at hStep
  cases hStep

/-! ## Exact Completeness Bridge via Outcome-Lifted Observer Family -/

/-- Tagged outcome of a guarded step: `none` for accepted, `some r` for refused with reason `r`. -/
def stepOutcomeTag (M : OperationalLTS State Action Obs) (a : Action) (s : State) :
    Option RefusalReason :=
  match M.step a s with
  | .accepted _ => none
  | .refused r => some r

/--
The outcome-lifted observer family exposes BOTH the state observation (`Sum.inl ()`)
and the exact per-action outcome tag (`Sum.inr a : Option RefusalReason`).
-/
def outcomeLiftedFamily (M : OperationalLTS State Action Obs) :
    RepresentationFamily.{u, max w 0, max 0 v} M.toStructure (PUnit ⊕ Action) where
  component := fun idx =>
    match idx with
    | .inl _ =>
        { Code := ULift.{0, w} Obs
          encode := fun s => ULift.up (M.observe s) }
    | .inr a =>
        { Code := ULift.{w, 0} (Option RefusalReason)
          encode := fun s => ULift.up (M.stepOutcomeTag a s) }

/--
Exact Outcome-Lifted Completeness Theorem:
Two states are outcome-sensitively bisimilar if and only if they are indistinguishable
under the complete action-future closure of `outcomeLiftedFamily` under fail-closed `runStep`.
-/
theorem bisimilar_iff_outcomeLifted_actionFuture
    (M : OperationalLTS State Action Obs) (x y : State) :
    M.bisimilar x y ↔
      (M.outcomeLiftedFamily.actionFutureFamily M.runStep).indistinguishable x y := by
  constructor
  · rintro ⟨R, hR, hxy⟩
    apply (M.outcomeLiftedFamily.actionFutureIndistinguishable_iff M.runStep x y).2
    intro word idx
    have hWord : R (M.runWord word x) (M.runWord word y) :=
      M.runWord_preserves_bisimulation (R := R) hR word hxy
    rw [← M.runWord_eq_actionWordIterate word x, ← M.runWord_eq_actionWordIterate word y]
    cases idx with
    | inl u =>
        have hObs := (hR hWord).1
        simp [outcomeLiftedFamily, hObs]
    | inr a =>
        have hStep := (hR hWord).2 a
        simp only [outcomeLiftedFamily, stepOutcomeTag]
        cases hx : M.step a (M.runWord word x) with
        | accepted x' =>
            cases hy : M.step a (M.runWord word y) with
            | accepted y' => rfl
            | refused r' =>
                rw [hx, hy] at hStep
                exact False.elim hStep
        | refused r =>
            cases hy : M.step a (M.runWord word y) with
            | accepted y' =>
                rw [hx, hy] at hStep
                exact False.elim hStep
            | refused r' =>
                rw [hx, hy] at hStep
                subst hStep
                rfl
  · intro hFut
    let R : State → State → Prop :=
      fun a b => (M.outcomeLiftedFamily.actionFutureFamily M.runStep).indistinguishable a b
    refine ⟨R, ?_, hFut⟩
    intro a b hab
    have hAll := (M.outcomeLiftedFamily.actionFutureIndistinguishable_iff M.runStep a b).1 hab
    constructor
    · have hObs := hAll [] (.inl PUnit.unit)
      simpa [outcomeLiftedFamily, RepresentationFamily.actionWordIterate] using hObs
    · intro act
      have hTag := hAll [] (.inr act)
      have hTagEq : M.stepOutcomeTag act a = M.stepOutcomeTag act b := by
        simpa [outcomeLiftedFamily, RepresentationFamily.actionWordIterate] using hTag
      cases ha : M.step act a with
      | accepted a' =>
          cases hb : M.step act b with
          | accepted b' =>
              have hNext : R (M.runStep act a) (M.runStep act b) :=
                M.outcomeLiftedFamily.actionFuture_transitionCompatible M.runStep act a b hab
              simpa [R, runStep, ha, hb] using hNext
          | refused r' =>
              simp [stepOutcomeTag, ha, hb] at hTagEq
      | refused r =>
          cases hb : M.step act b with
          | accepted b' =>
              simp [stepOutcomeTag, ha, hb] at hTagEq
          | refused r' =>
              simpa [stepOutcomeTag, ha, hb] using hTagEq

end OperationalLTS

end VLMath
