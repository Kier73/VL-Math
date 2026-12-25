/-!
# Shared Definitions for Universal Fixed-Weight Ternary Q16.16 Binary-Attention Transformer Verifier

Pure core Lean 4.36.0 (zero Mathlib, zero `sorry`, zero custom axioms).
Imported by both:
- `specs/FrozenUniversalQ16Specs.lean` (immutable TCB challenge spec for `lake comparator`)
- `VLMath/Core/UniversalQ16TransformerSoundness.lean` (verified universal soundness proof)

Matches `HardenedUniversalQ16Transformer` (internal anti-spoof `k_j = C.length * q16One`,
strictly ternary weights in `{-65536, 0, +65536}`, zero floats, zero Big-M).
-/

namespace VLMath

namespace UniversalQ16

def q16One : Int := 65536
def q16ReLU (z : Int) : Int := max 0 z
def q16Heaviside (z : Int) : Int := q16ReLU (z + q16One) - q16ReLU z
def q16ClampUnit (z : Int) : Int := q16ReLU z - q16ReLU (z - q16One)
def q16MaskedDelta (uSat aNeg : Int) : Int := q16ReLU (uSat - aNeg)
def q16StateUpdate (a delta : Int) : Int := q16One - q16ReLU (q16One - (a + delta))

/-- Literal encoding: `2 * v = (+v)`, `2 * v + 1 = (-v)`. -/
def negLit (l : Nat) : Nat := if l % 2 = 0 then l + 1 else l - 1

def evalLit (σ : Nat → Bool) (l : Nat) : Bool :=
  if l % 2 = 0 then σ (l / 2) else !(σ (l / 2))

def satClause (σ : Nat → Bool) (C : List Nat) : Prop :=
  ∃ l ∈ C, evalLit σ l = true

def satCNF (σ : Nat → Bool) (F : List (List Nat)) : Prop :=
  ∀ C ∈ F, satClause σ C

def IsBoolQ16 (a : Nat → Int) : Prop :=
  ∀ l, a l = 0 ∨ a l = q16One

def AgreesWith (σ : Nat → Bool) (a : Nat → Int) : Prop :=
  ∀ l, a l = q16One → evalLit σ l = true

def falsifiedSum (a : Nat → Int) (C : List Nat) : Int :=
  (C.map (fun l => a (negLit l))).sum

def falsifiedCount (a : Nat → Int) (C : List Nat) : Nat :=
  (C.filter (fun l => decide (a (negLit l) = q16One))).length

/-- Head A (unit or conflict): `H(f_j(a) - (k_j - 1) * S)` with internal `k_j = C.length`. -/
def headA_attn (a : Nat → Int) (C : List Nat) : Int :=
  q16Heaviside (falsifiedSum a C - ((C.length : Int) - 1) * q16One)

/-- Head B (direct falsified clause, incl. empty clause `k_j = 0`): `H(f_j(a) - k_j * S)`. -/
def headB_attn (a : Nat → Int) (C : List Nat) : Int :=
  q16Heaviside (falsifiedSum a C - (C.length : Int) * q16One)

def uAcc (a : Nat → Int) (F : List (List Nat)) (l : Nat) : Int :=
  (F.map (fun C => if l ∈ C then headA_attn a C else 0)).sum

def forwardA (a : Nat → Int) (F : List (List Nat)) (l : Nat) : Int :=
  q16StateUpdate (a l) (q16MaskedDelta (q16ClampUnit (uAcc a F l)) (a (negLit l)))

def directConflict (a : Nat → Int) (F : List (List Nat)) : Int :=
  (F.map (fun C => headB_attn a C)).sum

def varConflict (a : Nat → Int) (N : Nat) : Int :=
  ((List.range N).map (fun v => q16ReLU (a (2 * v) + a (2 * v + 1) - q16One))).sum

def forwardConf (a : Nat → Int) (conf : Int) (F : List (List Nat)) (N : Nat) : Int :=
  q16ClampUnit (conf + directConflict a F + varConflict (forwardA a F) N)

/-- Full Transformer recurrent state `(a, conf)` after `t` forward blocks. -/
def transformerIter (F : List (List Nat)) (N : Nat) :
    Nat → (Nat → Int) × Int → (Nat → Int) × Int
  | 0, st => st
  | t + 1, (a, conf) =>
      transformerIter F N t (forwardA a F, forwardConf a conf F N)

/-- Initial query state token falsifying every literal of candidate clause `C_new`. -/
def initStateForCandidate (cand : List Nat) (l : Nat) : Int :=
  if negLit l ∈ cand then q16One else 0

/-- A candidate clause `cand` is RUP-accepted in `t` recurrent blocks by the Universal Q16 Transformer. -/
def transformerAcceptsRUP (F : List (List Nat)) (N t : Nat) (cand : List Nat) : Prop :=
  (transformerIter F N t (initStateForCandidate cand, 0)).2 = q16One

/-- Complete multi-step RUP/DRUP proof verified by the Universal Q16 Transformer. -/
inductive ValidUniversalQ16Proof (N : Nat) : List (List Nat) → List (List Nat) → Prop where
  | nil (F : List (List Nat)) : ValidUniversalQ16Proof N F []
  | cons (F : List (List Nat)) (C : List Nat) (rest : List (List Nat)) (t : Nat)
      (hNodupC : C.Nodup)
      (hStep : transformerAcceptsRUP F N t C)
      (hRest : ValidUniversalQ16Proof N (C :: F) rest) :
      ValidUniversalQ16Proof N F (C :: rest)

end UniversalQ16

end VLMath
