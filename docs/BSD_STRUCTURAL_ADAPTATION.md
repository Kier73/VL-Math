# BSD structural absorption and Virtual Layer adaptation

**Status:** active research programme; first structural pass, 2026-12-27.  
**Source revision:** OpenAI Math commit `0364b3e06d1c3b91010358658966a9ae79491f15` (December 25 manuscripts and Lean formalizations).  
**Local source mirror:** [Kier73/math](https://github.com/Kier73/math), verified identical to that revision at inspection.  
**Primary target:** [Kier73/VL-Math](https://github.com/Kier73/VL-Math).

## 1. Purpose and epistemic boundary

Absorb the new BSD work as a source of mathematical constructions, proof architecture, and test cases for the Virtual Layer programme. Do not treat translation, analogy, or successful computation as a proof of a new arithmetic theorem.

Maintain four separate layers:

1. **Source mathematics:** the statements and arguments in the attributed manuscripts.
2. **Source formalization:** the exact Lean definitions, theorem statements, imports, axioms, and checked proof terms in the source repository.
3. **VL structural model:** independently defined objects that express selected relationships using VL-Math's structures, representations, observers, transformations, quotients, and invariants.
4. **New results:** conjectures, counterexamples, experiments, and theorems established in VL-Math. A source theorem does not automatically transfer to this layer.

The source repository itself describes its manuscripts as research outputs at differing stages of verification. Its Lean scope document is the guide to formal coverage; comparator challenge files are specifications and may intentionally contain `sorry`. In particular, do not infer proof failure from a challenge placeholder, and do not infer proof completion from a paper or a comparator statement alone.

## 2. Source release and verified scope

The December 25 release adds a coordinated family of manuscripts:

- *The strong Birch and Swinnerton-Dyer conjecture for elliptic curves over Q*.
- *The Birch and Swinnerton-Dyer conjecture for abelian varieties over number fields*.
- Synthetic arithmetic cohomology I–IV: construction and Riemann–Roch; comparison to Galois cohomology; periods, heights and regulators; and L-functions of abelian varieties.
- *Artin twists and the equivariant Birch and Swinnerton-Dyer conjecture*.
- Related Artin holomorphy and positive interpolation work.

The source scope note is [lean/docs/387.md](https://github.com/Kier73/math/blob/main/lean/docs/387.md). It states that Lean proves, among other results, the strong BSD formula for elliptic curves over Q using a global minimal Weierstrass equation, and the formal-conjectures formulation with finite generation as a hypothesis. It also describes broader abelian-variety and number-field results, Artin-twisted rank statements, and related results. Each statement must retain its exact scope: for example, the cited Artin-twist comparator result gives the order of vanishing, not the twisted leading coefficient; the Kato comparison identifying certain zeta classes with Kato's original classes is outside Lean.

A useful implementation entry point is:
[MinimalEquation.lean](https://github.com/Kier73/math/blob/main/lean/OAI/NumberTheory/EllipticCurve/BSD/MinimalEquation.lean).

Its assembly proof exposes a particularly useful dependency spine:

- finite generation of rational points;
- finiteness of torsion and locally trivial Tate–Shafarevich classes;
- existence of the Néron–Tate pairing and Mordell–Weil lattice basis;
- existence of a globally minimal equation and Tamagawa data;
- construction and uniqueness of the analytic continuation used near the central point;
- analytic rank equality;
- transport of arithmetic quantities across a change of Weierstrass equation;
- determinant/regulator identification and the final leading-coefficient identity.

The proof imports substantial supporting developments. Its visible assembly lemmas include `intrinsic_value`, `minimal_value`, and `entire_eq`. The key design feature is not simply a long chain of lemmas: distinct arithmetic invariants are constructed in their natural settings and then compared or transported into one final identity.

## 3. The BSD identity as a structural object

At a schematic level, the leading coefficient is expressed by a product/quotient of arithmetic quantities:

\[
\frac{L^{(r)}(1)}{r!}
\;=\;
\frac{\Omega\,R\,|\Sha|\,\prod_p c_p}{|E(\mathbb Q)_{\mathrm{tors}}|^2}.
\]

Here the exact definitions, normalizations, field, curve, and hypotheses are those of the source theorem. This display is a map of the architecture, not a substitute for its formal statement.

The identity suggests several structural questions for VL-Math:

- Can a theorem be represented as compatibility among independently constructed measurements?
- Which changes of representation preserve the final quantity, and which require a compensating transformation law?
- Can the product be treated as a compositional ledger whose factors have distinct provenance and interfaces?
- What is lost when an observer sees only some factors?
- Which local obstructions remain invisible to a selected global summary?

The equation is multiplicative. Applying logarithms where all factors are positive converts the product into an additive decomposition. This may be useful for compositional accounting, but the logarithmic form must not erase integrality, torsion, zero/nonzero, or positivity information.

## 4. Direct connections to existing VL-Math foundations

### 4.1 Representation faithfulness and coordinate invariance

Relevant foundations:

- `VLMath/Core/Representation.lean`
- `VLMath/Core/RepresentationTransformation.lean`
- `VLMath/Core/AffineCoordinateTransport.lean`

The source proof transports the arithmetic formula across choices of minimal Weierstrass equation and lattice basis. This is a concrete test case for distinguishing:

- the underlying elliptic curve;
- a chosen equation or coordinate presentation;
- the arithmetic objects derived from that presentation;
- the maps that compare two presentations;
- quantities invariant under the comparison.

Research task: define a typed family of admissible presentations and explicit transport maps. Prove invariance only for quantities for which the source supplies a transformation law. In particular, do not assume the period, regulator matrix, or individual factors are unchanged separately; the meaningful claim may be invariance of a combined expression.

Candidate result (conjectural until formalized): a *BSD presentation object* can package a curve, a chosen admissible model, a lattice basis, and its measured arithmetic data, while a presentation morphism carries certified comparison maps. The normalized leading-coefficient expression should be invariant under such morphisms when all source hypotheses and compatibility equations hold.

### 4.2 Observer quotients and partial arithmetic information

Relevant foundations:

- `VLMath/Core/RepresentationFamily.lean`
- `VLMath/Core/ObserverQuotient.lean`
- `VLMath/Core/RepresentationFamilyDynamics.lean`
- `VLMath/Core/RepresentationObserverBridge.lean`

The December 25 manuscript's rank-two example uses twists of ranks zero and one. A quotient of L-functions cancels central zeros, and exact samples at higher integers are used to recover a central leading coefficient ratio. The central quantity is also evaluated through arithmetic volumes.

This is a rich observer problem: different observers have access to different slices of analytic and arithmetic data. A source theorem determines when those slices suffice to reconstruct a target quantity.

Research task: model an information interface with (a) a target invariant, (b) a family of observations, (c) an equivalence relation induced by indistinguishable source states, and (d) a factorization theorem stating when the target descends to the observer quotient. This uses existing VL-Math machinery rather than claiming that numerical samples alone establish an unrestricted arithmetic result.

Candidate experiment: finite exact rational-function models in which zeros cancel under a declared quotient. Determine the minimal sample/observation family that identifies a target coefficient within a specified finite model class. Then characterize precisely why the result does not automatically extend to arbitrary L-functions.

### 4.3 Local-to-global obstruction and gluing

Relevant source structure: locally trivial Galois cocycles and Tate–Shafarevich classes.

Relevant VL foundations to inspect: observer families, quotient descent, operational evidence, and the wider ecosystem's sheaf/cohomology work.

The Tate–Shafarevich group is not merely another scalar factor: it records a global obstruction despite local solubility. This suggests a direct conceptual bridge to compatibility and gluing:

- local observations or local solutions are available at each place;
- compatibility data determine whether they arise from a global object;
- failure to glue is an obstruction class;
- finiteness/cardinality of the obstruction enters the global formula.

Research task: build a small abstract local-to-global model in VL-Math first. Define a cover/indexed family, local sections, compatibility on overlaps, a global-section predicate, and an obstruction object. Prove only the categorical/algebraic statements justified by the definitions. Do not identify this toy obstruction with Tate–Shafarevich without a genuine mathematical equivalence proof.

### 4.4 Arithmetic volumes and energy/measure ledgers

Relevant foundation: `VLMath/Core/LayerEnergyTranslation.lean`, alongside representation-family and invariant machinery.

The arithmetic-volume viewpoint may offer a useful bridge between global arithmetic data and compositional measurements. The first question is not whether arithmetic volume is physical energy; it is whether its transformation and composition laws can be represented as a typed ledger.

Research task: distinguish (i) a measure/volume, (ii) a determinant or regulator, (iii) a normalization factor, and (iv) a comparison map. Model each with its own type and units/normalization metadata. Derive a composite invariant only after proving interface compatibility. This is a structural analogy and formal modelling programme, not a physical interpretation.

### 4.5 Twists as controlled transformations

The rank-cancellation example and the Artin-twist family suggest treating twists as actions on a family of objects rather than isolated modifications.

Research task: represent a group action on a family of arithmetic/analytic objects, record the induced transformation on observations and invariants, and investigate when aggregate or equivariant information is recoverable from the orbit/family. Begin with finite groups and exact algebraic examples before considering the arithmetic source.

## 5. First executable research programme

Proceed in small independently checkable stages.

### Stage A — Source map

1. Read the full December 25 BSD manuscript and its companion synthetic arithmetic cohomology papers.
2. Trace every major term in the leading-coefficient formula to its definition and construction.
3. Build a dependency graph from the Lean assembly theorem into its supporting modules.
4. Record theorem names, imports, hypotheses, normalizations, and exact source revision.
5. Separate theorem implementation from comparator challenge statement and record any axioms or non-Lean comparison steps.

Deliverable: a source-to-concept matrix and a proof dependency graph.

### Stage B — VL structural correspondence

For each source concept, specify:

- source mathematical object;
- VL-Math carrier/type;
- representation(s);
- observer(s);
- transformation(s);
- candidate invariant;
- assumptions needed for descent or invariance;
- what the model does not yet express.

Do not force a one-to-one correspondence when the source concept is richer than current VL primitives.

### Stage C — Small formal prototypes

Prioritize three finite/algebraic prototypes:

1. **Presentation invariance:** two coordinate presentations connected by an explicit equivalence; prove invariance of a deliberately chosen transported expression.
2. **Observer sufficiency:** a finite exact model with a target predicate/quantity and a quotient induced by partial observations; prove the target factors through the quotient iff it is constant on fibres.
3. **Twist cancellation:** a finite group action on exact functions or formal power series; prove a central-order cancellation statement under explicit order hypotheses.

These are structural prototypes, not BSD proofs.

### Stage D — Local-global model

Build a finite cover with local data and compatibility constraints. Compute examples where local data exist but no global gluing exists. Preserve the obstruction as an explicit witness. Only after this is stable should the model be generalized toward cohomological language.

### Stage E — Source theorem formalization audit

Use the source's formalization catalogue, scope note, and exact Lean imports to audit which claims are kernel-checked and which require external comparison or additional hypotheses. Do not copy large source modules wholesale into VL-Math. Reuse Mathlib abstractions where appropriate and independently formalize only the structural results needed for the research programme.

## 6. Candidate conjectures and falsification obligations

These are research prompts, not established claims.

**C1 — Presentation-invariant composite.** For admissible presentations related by certified transport, a normalized BSD expression is invariant even when its individual factors transform nontrivially.

Falsification obligation: find an admissible transformation under which the proposed transport equations do not preserve the composite, or show a missing normalization factor.

**C2 — Observer sufficiency criterion.** A target arithmetic quantity can be reconstructed from a chosen observation family exactly when it is constant on the family-induced equivalence classes.

This is an instance of the general quotient-factorization pattern already formalized in VL-Math. The novel work is identifying meaningful arithmetic observation families and proving the required invariance hypotheses.

Falsification obligation: exhibit two source objects indistinguishable to the chosen observer but with different target values.

**C3 — Twist-family reconstruction.** Under explicit analytic hypotheses, a finite family of twisted observations may determine an untwisted target invariant through a linear or representation-theoretic reconstruction.

Falsification obligation: construct a family with identical declared observations but different target invariants, or identify a rank/character condition missing from the reconstruction theorem.

**C4 — Local obstruction as missing global information.** The failure of local data to glue can be represented as a nontrivial obstruction object, and the obstruction is precisely the information absent from the naive product of local observations.

Falsification obligation: test whether the proposed obstruction is complete, invariant under cover refinement, and stable under equivalence of local data.

## 7. Research hygiene and acceptance criteria

- Attribute every imported source claim and pin the source commit.
- Keep manuscript scope, formal statement, and proof status distinct.
- No `sorry`, `admit`, or new axiom in an accepted theorem.
- Pin Lean/Mathlib versions and run the repository's full Lean CI for every formal change.
- Keep finite experiments exact where possible; label floating-point evidence as numerical.
- Save counterexamples and failed conjectures.
- Do not claim a novel BSD result, a proof of BSD beyond source scope, or a physical interpretation of arithmetic volume from these structural models.
- Promote a result only after independent review of definitions, assumptions, and proof dependencies.

## 8. Primary source links

- [OpenAI Math December 25 release commit](https://github.com/openai/math/commit/0364b3e06d1c3b91010358658966a9ae79491f15)
- [Strong BSD manuscript and build materials](https://github.com/Kier73/math/tree/main/preprints/The-strong-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-25-2026)
- [Lean scope and formalization note, family 387](https://github.com/Kier73/math/blob/main/lean/docs/387.md)
- [Strong BSD Lean assembly](https://github.com/Kier73/math/blob/main/lean/OAI/NumberTheory/EllipticCurve/BSD/MinimalEquation.lean)
- [VL-Math frontier synthesis programme](FRONTIER_MATH_SYNTHESIS.md)
- [VL-Math representation foundations](REPRESENTATION_FAMILIES.md)
- [VL-Math representation-family quotient dynamics](REPRESENTATION_FAMILY_DYNAMICS.md)
