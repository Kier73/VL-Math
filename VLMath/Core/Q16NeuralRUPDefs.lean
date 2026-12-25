import VLMath.Core.Stage30ComputationSoundness

/-!
# Phase 0 / Phase 1 Shared Definitions: Zero-Float Q16.16 Neural RUP Verifier & Universal Binary Attention

Shared pure definitions (zero `sorry`, zero Mathlib, zero custom axioms) imported by both:
- `specs/FrozenTargetSpecs.lean` (immutable TCB challenge specs for `lake comparator`)
- `VLMath/Core/Q16NeuralRUPSoundness.lean` (verified proof module)
-/

namespace VLMath

namespace Q16NeuralRUP

open Stage30ComputationSoundness

/-- Exact Q16.16 fixed-point unit scale `2^16 = 65536`. -/
def q16One : Int := 65536

/-- Exact integer ReLU activation matching `tempsynth.q16.q16_activate "relu"`. -/
def q16ReLU (z : Int) : Int := max 0 z

/-- Exact binary-indicator predicate on `{0, q16One}`. -/
def IsQ16Bool (v : Int) : Prop := v = 0 ∨ v = q16One

/-- Exact bipolar predicate on `{-q16One, +q16One}` for fixed-weight binary attention keys/queries. -/
def IsQ16Bipolar (v : Int) : Prop := v = -q16One ∨ v = q16One

/-- Exact Q16.16 clause unit-implication ReLU neuron:
    `h_{C,u}(x) = ReLU(∑_{l ∈ others} x(¬l) - (k - 2) * q16One)`. -/
def q16ClauseNeuron (k : Nat) (otherFalsified : List Int) : Int :=
  q16ReLU (otherFalsified.sum - ((k : Int) - 2) * q16One)

/-- Layer-2 complement clamp `r_l = ReLU(q16One - (x_l + delta))`, followed by `x'_l = q16One - r_l`. -/
def q16ClampReLU (x delta : Int) : Int :=
  q16One - q16ReLU (q16One - (x + delta))

/-- Layer-3 conflict detector directly from Layer-2 complements `rPos, rNeg`:
    `ReLU(q16One - rPos - rNeg) = q16One ↔ (rPos = 0 ∧ rNeg = 0)`. -/
def q16ConflictFromComplement (rPos rNeg : Int) : Int :=
  q16ReLU (q16One - rPos - rNeg)

/-- Direct conflict detector on literal state values `xPos, xNeg ∈ {0, q16One}`. -/
def q16ConflictDirect (xPos xNeg : Int) : Int :=
  q16ReLU (xPos + xNeg - q16One)

/-- Q16 literal indicator under active literal list `A`: `q16One` iff `l ∈ A`, else `0`. -/
def q16StateOfList (A : List Lit) (l : Lit) : Int :=
  if l ∈ A then q16One else 0

/--
Exact Q16 neural unit-propagation conflict derivation:
Every unit firing is certified by `q16ClauseNeuron C.length (...) = q16One` and every conflict
is certified either by direct falsification (`q16ClauseNeuron (C.length + 1) ... = q16One`)
or by complementary literal collision `q16ConflictDirect (x l) (x l.neg) = q16One`.
-/
inductive Q16NeuralUPConflict (F : CNF) : List Lit → Prop where
  | directConflict (A : List Lit) (C : Clause)
      (hC : C ∈ F)
      (hAll : q16ClauseNeuron (C.length + 1) (C.map (fun l => q16StateOfList A l.neg)) = q16One) :
      Q16NeuralUPConflict F A
  | literalCollision (A : List Lit) (l : Lit)
      (hConf : q16ConflictDirect (q16StateOfList A l) (q16StateOfList A l.neg) = q16One) :
      Q16NeuralUPConflict F A
  | unitImply (A : List Lit) (C : Clause) (u : Lit)
      (hC : C ∈ F) (hu : u ∈ C)
      (hNoDup : C.Nodup)
      (hFire : q16ClauseNeuron C.length
        ((C.filter (fun l => l != u)).map (fun l => q16StateOfList A l.neg)) = q16One)
      (hNext : Q16NeuralUPConflict F (u :: A)) :
      Q16NeuralUPConflict F A

/-- A single RUP step accepted by the Q16 ReLU neural verifier. -/
def Q16NeuralIsRUP (F : CNF) (C : Clause) : Prop :=
  Q16NeuralUPConflict F (C.map Lit.neg)

/-- Complete RUP refutation accepted by iterated Q16 ReLU neural passes with orthogonal row appends. -/
inductive ValidQ16NeuralRUPProof : CNF → List Clause → Prop where
  | nil (F : CNF) : ValidQ16NeuralRUPProof F []
  | cons (F : CNF) (C : Clause) (rest : List Clause)
      (hStep : Q16NeuralIsRUP F C)
      (hRest : ValidQ16NeuralRUPProof (C :: F) rest) :
      ValidQ16NeuralRUPProof F (C :: rest)

/-- Exact scaled dot product for Q16 bipolar vectors `q, k ∈ {-q16One, +q16One}^d`. -/
def q16BipolarDot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => (a * b) / q16One + q16BipolarDot as bs

/-- Fixed-weight Universal Binary-Attention Kronecker gate:
    `ReLU(dot_Q16(q, k) - (d - 1) * q16One)`. -/
def q16BinaryAttnGate (d : Nat) (q k : List Int) : Int :=
  q16ReLU (q16BipolarDot q k - ((d : Int) - 1) * q16One)

/-- Block-diagonal direct-sum orthogonal graft of a base semantic layer and an algorithmic Q16 layer. -/
def directSumGraftEval {SIn AIn SOut AOut : Type}
    (baseSem : SIn → SOut) (algQ16 : AIn → AOut) (x : SIn × AIn) : SOut × AOut :=
  (baseSem x.1, algQ16 x.2)

end Q16NeuralRUP

end VLMath
