import VLMath.Core.OperationalLogic
import VLMath.Core.FutureObserver

universe u v w

namespace VLMath

/--
Three-valued Kleene truth values (`K3`), matching the wire-level triad used by
`The Virtual Layer` (`vl.triad.K3`) and `SAVCE`.
-/
inductive Kleene3 where
  | kFalse
  | kUnknown
  | kTrue
  deriving DecidableEq, Repr

namespace Evidence

/-- Lossy projection from four-valued `Evidence` to three-valued `Kleene3`. -/
def toKleene3 (e : Evidence) : Kleene3 :=
  match status e with
  | .supportOnly => .kTrue
  | .refutationOnly => .kFalse
  | .neither => .kUnknown
  | .conflict => .kUnknown

/-- Explicit Boolean conflict/obstruction indicator (e.g. sheaf `H¹ ≠ 0` witness). -/
def isConflict (e : Evidence) : Bool :=
  e.supports && e.refutes

/-- Lossless pairing of `Kleene3` with an explicit conflict/obstruction bit. -/
def toKleene3WithConflict (e : Evidence) : Kleene3 × Bool :=
  (toKleene3 e, isConflict e)

/-- `toKleene3` collapses `noEvidence` and `conflict` to `kUnknown`. -/
theorem toKleene3_collapses_nonclassical :
    toKleene3 noEvidence = .kUnknown ∧ toKleene3 conflict = .kUnknown := by
  decide

/--
Pairing `Kleene3` with the explicit conflict bit is injective: a three-valued
runtime (`K3`) plus an explicit conflict/obstruction witness (`H¹`) recovers
the full four-valued `Evidence` algebra without information loss.
-/
theorem toKleene3WithConflict_injective :
    Function.Injective toKleene3WithConflict := by
  intro a b h
  cases a with
  | mk as ar =>
    cases b with
    | mk bs br =>
      cases as <;> cases ar <;> cases bs <;> cases br <;>
        simp [toKleene3WithConflict, toKleene3, isConflict, status] at h ⊢

end Evidence

/--
Explicit refusal reasons for an evidence-guarded transition.
Each non-classical or negative evidence state is preserved distinctly rather
than collapsed into a single Boolean `false`.
-/
inductive RefusalReason where
  | refuted
  | neither
  | conflict
  deriving DecidableEq, Repr

/--
The result of attempting one guarded transition in an evidence-carrying
labelled transition system.
-/
inductive StepOutcome (State : Type u) where
  | accepted (next : State)
  | refused (reason : RefusalReason)
  deriving DecidableEq, Repr

namespace StepOutcome

/-- Lossy projection from a typed step outcome to `Option State`. -/
def toOption {State : Type u} : StepOutcome State → Option State
  | .accepted s => some s
  | .refused _ => none

@[simp]
theorem toOption_accepted {State : Type u} (s : State) :
    toOption (.accepted s) = some s := rfl

@[simp]
theorem toOption_refused {State : Type u} (r : RefusalReason) :
    toOption (.refused r : StepOutcome State) = none := rfl

end StepOutcome

/--
A classical labelled transition system with a state invariant, a Boolean guard,
a deterministic transition kernel, and a state observer.
-/
structure ClassicalLTS (State : Type u) (Action : Type v) (Obs : Type w) where
  invariant : State → Prop
  guard : Action → State → Bool
  transition : Action → State → State
  observe : State → Obs

namespace ClassicalLTS

variable {State : Type u} {Action : Type v} {Obs : Type w}

/-- Single classical guarded step: returns `none` when the Boolean guard is false. -/
def step (M : ClassicalLTS State Action Obs) (a : Action) (s : State) : Option State :=
  if M.guard a s then some (M.transition a s) else none

/-- Fail-closed totalized step: rejected actions leave the state unchanged. -/
def runStep (M : ClassicalLTS State Action Obs) (a : Action) (s : State) : State :=
  match M.step a s with
  | some s' => s'
  | none => s

/-- Fail-closed execution along a finite action word. -/
def runWord (M : ClassicalLTS State Action Obs) : List Action → State → State
  | [], s => s
  | a :: w, s => M.runWord w (M.runStep a s)

/-- Strict execution along a finite action word, halting on the first rejected action. -/
def execWord (M : ClassicalLTS State Action Obs) : List Action → State → Option State
  | [], s => some s
  | a :: w, s =>
    match M.step a s with
    | some s' => M.execWord w s'
    | none => none

/-- Two states are future-observationally equivalent under a classical LTS. -/
def futureEquiv (M : ClassicalLTS State Action Obs) (x y : State) : Prop :=
  ∀ w : List Action, M.observe (M.runWord w x) = M.observe (M.runWord w y)

end ClassicalLTS

/--
An evidence-carrying labelled transition system. Guards return four-valued
`Evidence` rather than classical Booleans, separating positive support,
refutation, absence of evidence, and conflict.
-/
structure OperationalLTS (State : Type u) (Action : Type v) (Obs : Type w) where
  invariant : State → Prop
  guard : Action → State → Evidence
  transition : Action → State → State
  observe : State → Obs

namespace OperationalLTS

variable {State : Type u} {Action : Type v} {Obs : Type w}

/--
Execute one evidence-guarded transition. Only `supportOnly` admits the
transition; every other evidence state fails closed with its distinct reason.
-/
def step (M : OperationalLTS State Action Obs) (a : Action) (s : State) :
    StepOutcome State :=
  match Evidence.status (M.guard a s) with
  | .supportOnly => .accepted (M.transition a s)
  | .refutationOnly => .refused .refuted
  | .neither => .refused .neither
  | .conflict => .refused .conflict

/-- Fail-closed totalized step: any refused transition leaves the state unchanged. -/
def runStep (M : OperationalLTS State Action Obs) (a : Action) (s : State) : State :=
  match M.step a s with
  | .accepted s' => s'
  | .refused _ => s

/-- Fail-closed execution along a finite action word. -/
def runWord (M : OperationalLTS State Action Obs) : List Action → State → State
  | [], s => s
  | a :: w, s => M.runWord w (M.runStep a s)

/-- Strict execution along a finite action word, halting at the first refusal. -/
def execWord (M : OperationalLTS State Action Obs) :
    List Action → State → StepOutcome State
  | [], s => .accepted s
  | a :: w, s =>
    match M.step a s with
    | .accepted s' => M.execWord w s'
    | .refused r => .refused r

/-- Two states are future-observationally equivalent under an evidence-carrying LTS. -/
def futureEquiv (M : OperationalLTS State Action Obs) (x y : State) : Prop :=
  ∀ w : List Action, M.observe (M.runWord w x) = M.observe (M.runWord w y)

/-- A step is accepted iff the evidence guard has `legacyProjection = true` and yields `transition`. -/
theorem step_eq_accepted_iff
    (M : OperationalLTS State Action Obs) (a : Action) (s s' : State) :
    M.step a s = .accepted s' ↔
      Evidence.legacyProjection (M.guard a s) = true ∧ s' = M.transition a s := by
  unfold step Evidence.status Evidence.legacyProjection
  cases h : M.guard a s with
  | mk sup ref =>
    cases sup <;> cases ref <;> simp [eq_comm]

/-- Absence of evidence fails closed with `.neither`. -/
theorem step_of_noEvidence
    (M : OperationalLTS State Action Obs) (a : Action) (s : State)
    (h : M.guard a s = Evidence.noEvidence) :
    M.step a s = .refused .neither := by
  simp [step, h, Evidence.noEvidence, Evidence.status]

/-- Contradictory evidence fails closed with `.conflict`. -/
theorem step_of_conflict
    (M : OperationalLTS State Action Obs) (a : Action) (s : State)
    (h : M.guard a s = Evidence.conflict) :
    M.step a s = .refused .conflict := by
  simp [step, h, Evidence.conflict, Evidence.status]

/-- Classical refutation fails closed with `.refuted`. -/
theorem step_of_refutation
    (M : OperationalLTS State Action Obs) (a : Action) (s : State)
    (h : M.guard a s = Evidence.ofBool false) :
    M.step a s = .refused .refuted := by
  simp [step, h, Evidence.ofBool, Evidence.status]

/--
Every accepted transition preserves the state invariant whenever the transition
kernel preserves the invariant under admissible (`legacyProjection = true`) guards.
-/
theorem step_preserves_invariant
    (M : OperationalLTS State Action Obs)
    (hPres : ∀ a s, M.invariant s →
      Evidence.legacyProjection (M.guard a s) = true →
      M.invariant (M.transition a s))
    {a : Action} {s s' : State}
    (hInv : M.invariant s)
    (hStep : M.step a s = .accepted s') :
    M.invariant s' := by
  rcases (M.step_eq_accepted_iff a s s').1 hStep with ⟨hAdm, rfl⟩
  exact hPres a s hInv hAdm

/-- Fail-closed totalized steps always preserve the invariant (refusals are no-ops). -/
theorem runStep_preserves_invariant
    (M : OperationalLTS State Action Obs)
    (hPres : ∀ a s, M.invariant s →
      Evidence.legacyProjection (M.guard a s) = true →
      M.invariant (M.transition a s))
    (a : Action) {s : State} (hInv : M.invariant s) :
    M.invariant (M.runStep a s) := by
  unfold runStep
  cases hStep : M.step a s with
  | accepted s' => exact M.step_preserves_invariant hPres hInv hStep
  | refused _ => exact hInv

/-- Fail-closed execution over any finite action word preserves the invariant. -/
theorem runWord_preserves_invariant
    (M : OperationalLTS State Action Obs)
    (hPres : ∀ a s, M.invariant s →
      Evidence.legacyProjection (M.guard a s) = true →
      M.invariant (M.transition a s))
    (w : List Action) :
    ∀ {s : State}, M.invariant s → M.invariant (M.runWord w s) := by
  induction w with
  | nil =>
    intro s hInv
    exact hInv
  | cons a rest ih =>
    intro s hInv
    exact ih (M.runStep_preserves_invariant hPres a hInv)

/-- Strict execution over any finite action word preserves the invariant on acceptance. -/
theorem execWord_preserves_invariant
    (M : OperationalLTS State Action Obs)
    (hPres : ∀ a s, M.invariant s →
      Evidence.legacyProjection (M.guard a s) = true →
      M.invariant (M.transition a s))
    (w : List Action) :
    ∀ {s s' : State}, M.invariant s →
      M.execWord w s = .accepted s' → M.invariant s' := by
  induction w with
  | nil =>
    intro s s' hInv hExec
    cases hExec
    exact hInv
  | cons a rest ih =>
    intro s s' hInv hExec
    unfold execWord at hExec
    cases hStep : M.step a s with
    | accepted s1 =>
      rw [hStep] at hExec
      exact ih (M.step_preserves_invariant hPres hInv hStep) hExec
    | refused r =>
      rw [hStep] at hExec
      cases hExec

/-- Embed a classical LTS into an evidence-carrying LTS via `Evidence.ofBool`. -/
def embed (M : ClassicalLTS State Action Obs) : OperationalLTS State Action Obs where
  invariant := M.invariant
  guard := fun a s => Evidence.ofBool (M.guard a s)
  transition := M.transition
  observe := M.observe

/--
Conservative extension at the single-step level: projecting the embedded
evidence step agrees identically with the classical step.
-/
theorem embed_step_toOption
    (M : ClassicalLTS State Action Obs) (a : Action) (s : State) :
    ((embed M).step a s).toOption = M.step a s := by
  cases h : M.guard a s <;>
    simp [embed, step, ClassicalLTS.step, Evidence.ofBool, Evidence.status, h]

/-- The embedded classical LTS never produces `.neither` or `.conflict` refusals. -/
theorem embed_step_no_nonclassical_refusal
    (M : ClassicalLTS State Action Obs) (a : Action) (s : State) :
    (embed M).step a s ≠ .refused .neither ∧
      (embed M).step a s ≠ .refused .conflict := by
  cases h : M.guard a s <;>
    simp [embed, step, Evidence.ofBool, Evidence.status, h]

/-- Fail-closed single-step state evolution coincides on the embedded Boolean fragment. -/
theorem embed_runStep
    (M : ClassicalLTS State Action Obs) (a : Action) (s : State) :
    (embed M).runStep a s = M.runStep a s := by
  unfold runStep ClassicalLTS.runStep
  have h := embed_step_toOption M a s
  cases hStep : (embed M).step a s with
  | accepted s' =>
    rw [hStep] at h
    simp [StepOutcome.toOption] at h
    rw [← h]
  | refused r =>
    rw [hStep] at h
    simp [StepOutcome.toOption] at h
    rw [← h]

/-- Multi-step fail-closed word execution coincides on the embedded Boolean fragment. -/
theorem embed_runWord
    (M : ClassicalLTS State Action Obs) (w : List Action) :
    ∀ s : State, (embed M).runWord w s = M.runWord w s := by
  induction w with
  | nil =>
    intro s
    rfl
  | cons a rest ih =>
    intro s
    simp [runWord, ClassicalLTS.runWord, embed_runStep, ih]

/-- Multi-step strict word execution coincides on the embedded Boolean fragment. -/
theorem embed_execWord_toOption
    (M : ClassicalLTS State Action Obs) (w : List Action) :
    ∀ s : State, ((embed M).execWord w s).toOption = M.execWord w s := by
  induction w with
  | nil =>
    intro s
    rfl
  | cons a rest ih =>
    intro s
    unfold execWord ClassicalLTS.execWord
    have h := embed_step_toOption M a s
    cases hStep : (embed M).step a s with
    | accepted s' =>
      rw [hStep] at h
      simp [StepOutcome.toOption] at h
      rw [← h]
      exact ih s'
    | refused r =>
      rw [hStep] at h
      simp [StepOutcome.toOption] at h
      rw [← h]
      rfl

/--
Observational equivalence theorem: for every finite action word, the embedded
evidence LTS produces the exact same observation as the classical LTS.
-/
theorem embed_observe_runWord
    (M : ClassicalLTS State Action Obs) (w : List Action) (s : State) :
    (embed M).observe ((embed M).runWord w s) = M.observe (M.runWord w s) := by
  rw [embed_runWord]
  rfl

/--
Future-observer equivalence coincides identically between a classical LTS and
its evidence-carrying embedding.
-/
theorem embed_futureEquiv_iff
    (M : ClassicalLTS State Action Obs) (x y : State) :
    (embed M).futureEquiv x y ↔ M.futureEquiv x y := by
  constructor
  · intro h w
    simpa [embed_observe_runWord] using h w
  · intro h w
    simpa [embed_observe_runWord] using h w

/--
Combine two independent evidence guards on the same transition kernel via
`Evidence.knowledgeJoin`.
-/
def joinGuards
    (M : OperationalLTS State Action Obs)
    (extraGuard : Action → State → Evidence) :
    OperationalLTS State Action Obs where
  invariant := M.invariant
  guard := fun a s => Evidence.knowledgeJoin (M.guard a s) (extraGuard a s)
  transition := M.transition
  observe := M.observe

/--
Conflict veto theorem: if the base guard supports an action and an independent
evidence source refutes it, the joined LTS refuses with `.conflict` rather than
accepting or silently falling back.
-/
theorem joinGuards_conflict_veto
    (M : OperationalLTS State Action Obs)
    (extraGuard : Action → State → Evidence)
    (a : Action) (s : State)
    (hSup : (M.guard a s).supports = true)
    (hRef : (extraGuard a s).refutes = true) :
    (M.joinGuards extraGuard).step a s = .refused .conflict := by
  unfold joinGuards step Evidence.knowledgeJoin Evidence.status
  simp [hSup, hRef]

/--
Any refutation from either source prevents acceptance in the joined LTS.
-/
theorem joinGuards_refutation_blocks_acceptance
    (M : OperationalLTS State Action Obs)
    (extraGuard : Action → State → Evidence)
    (a : Action) (s : State)
    (hRef : (M.guard a s).refutes = true ∨ (extraGuard a s).refutes = true) :
    ∀ s', (M.joinGuards extraGuard).step a s ≠ .accepted s' := by
  intro s' hAcc
  rcases ((M.joinGuards extraGuard).step_eq_accepted_iff a s s').1 hAcc with ⟨hAdm, _⟩
  unfold joinGuards Evidence.knowledgeJoin Evidence.legacyProjection at hAdm
  rcases hRef with h1 | h2
  · simp [h1] at hAdm
  · simp [h2] at hAdm

/--
Package an `OperationalLTS` as a VL-Math `Structure` and single-observer
`RepresentationFamily` so its fail-closed evolution connects directly to
`VLMath.Core.FutureObserver`.
-/
abbrev toStructure (_M : OperationalLTS State Action Obs) : Structure.{u} where
  Carrier := State

def toRepresentationFamily (M : OperationalLTS State Action Obs) :
    RepresentationFamily.{u, w, 0} M.toStructure PUnit where
  component := fun _ =>
    { Code := Obs
      encode := M.observe }

/--
The fail-closed `runWord` matches `RepresentationFamily.actionWordIterate`
applied to `M.runStep`, identifying `M.futureEquiv` with the canonical
all-future kernel of `VLMath.Core.FutureObserver`.
-/
theorem runWord_eq_actionWordIterate
    (M : OperationalLTS State Action Obs) (w : List Action) :
    ∀ s : State,
      M.runWord w s =
        RepresentationFamily.actionWordIterate (S := M.toStructure) M.runStep w s := by
  induction w with
  | nil =>
    intro s
    rfl
  | cons a rest ih =>
    intro s
    simpa [runWord, RepresentationFamily.actionWordIterate] using ih (M.runStep a s)

theorem futureEquiv_iff_actionFutureFamily
    (M : OperationalLTS State Action Obs) (x y : State) :
    M.futureEquiv x y ↔
      (M.toRepresentationFamily.actionFutureFamily M.runStep).indistinguishable x y := by
  rw [RepresentationFamily.actionFutureIndistinguishable_iff]
  constructor
  · intro h w _
    simpa [toRepresentationFamily, runWord_eq_actionWordIterate] using h w
  · intro h w
    simpa [toRepresentationFamily, runWord_eq_actionWordIterate] using h w PUnit.unit

end OperationalLTS

end VLMath
