# External mathematical and software-evidence intake

This directory is the first provenance-preserving intake boundary for the external resources connected to In-Formation-Space.

It is deliberately a ledger, not a trusted theorem corpus. Every record pins a repository commit and source paths, states what the source claims, and preserves limitations that affect whether the material can be used for research, formalization, learning, or verification.

## Evidence classes

| Source | Intake role | What it contributes |
|---|---|---|
| `Kier73/math` (upstream `openai/math`) | Manuscript discovery and candidate results | 764 manuscripts across 382 families; family 102 is an initial complexity/approximation-hardness candidate |
| `Kier73/formal-math` (upstream `anthropics/formal-math`) | Formalized result candidates | VP versus VNP and a detailed word-RAM formalization of 3SUM/APSP results |
| `Kier73/formal-papers` (upstream `google-deepmind/formal-papers`) | Shared Lean library | PaperLib definitions and theorem dependencies; megatheorem axioms require explicit tracking |
| `Kier73/rea` (upstream `morluto/rea`) | Software-analysis capability | Potential source-bound observations for Structural Vision and Intelligent Emulation |
| VL-MATH mainline | Native formal anchor | Finite-prefix representability for coherent observer towers |

## Initial research selection

### 1. OpenAI math family 102

The catalogue describes the Unique Games Theorem and companion approximation-hardness results for Max-Cut, Vertex Cover, Min-UnCut, and directed feedback vertex set. The formalization catalogue points to the paper and the comparator challenge; the family-specific documentation records the intended scope.

This is a candidate for complexity research, not a resolution of P versus NP. The comparator configuration currently records `enable_nanoda: false`; that distinction must remain visible.

### 2. Anthropic formal-math: VP versus VNP

The `vp-vnp` project states superpolynomial arithmetic-circuit lower bounds and the resulting separation VP ⊊ VNP. Its README explicitly says the result does not settle P versus NP and that no human mathematician has checked the paper or proof. Its comparator configuration enables nanoda and permits only `propext`, `Quot.sound`, and `Classical.choice`.

This is a high-value candidate for independent reproduction and statement review, not an already accepted VL-MATH result.

### 3. Anthropic formal-math: 3SUM and APSP

The `3sum-apsp` project formalizes five headline claims about a specific word-RAM model. Its README carefully distinguishes those claims from broader real-input and conditional running-time claims that are not proved for any machine in the formalization. Both declared comparator configurations enable nanoda.

This project is an excellent test case for preserving machine models, input conventions, quantifiers, exponents, and exclusions during mathematical translation.

## Reproduction workflow

`.github/workflows/external-formalization-audit.yml` reads the pinned fork commit directly from `manifest.json`, checks out the exact `Kier73/formal-math` revision, and runs each project's pinned Lean build. It also runs the source Palomar Comparator/nanoda acceptance script for every declared configuration; the VP-VNP job additionally captures `PrintAxioms.lean`. The workflow runs when this intake changes, on mainline updates, and by manual dispatch. It provides an independent CI execution path even if Actions are unavailable on the external fork itself.

The workflow's tool pins are explicit: elan v4.2.3, the source repository's Comparator, nanoda and landrun commits, plus the toolchain-matched lean4export release resolved by the source script. Logs are retained as workflow artifacts.

## Intake rules

1. A manuscript, formal statement, proof module, source CI result, independently checked proof, and VL-MATH accepted result are different states.
2. Never infer a theorem from a README summary alone.
3. Pin the exact source commit, paper version, project path, Lean toolchain, Mathlib revision and dependency manifest.
4. Record the exact comparator configuration and transitive axiom set. A permitted-axiom list is not itself an observed axiom report.
5. A challenge module containing `sorry` is a trusted statement input for a comparator workflow, not the proof module.
6. A green build establishes the formal proof relative to its definitions and axioms; it does not by itself establish faithful translation from the informal paper.
7. PaperLib megatheorems are private axioms until discharged. Track their transitive use.
8. Keep REA outputs in a separate evidence class. The repository-exchange observer does not execute REA.
9. Do not copy manuscript PDFs or external source code into VL-MATH merely to make a local corpus. Use pinned references, permitted metadata and reviewed derivations.
10. Any learned derivative must preserve the record ID, source commit, license scope, evidence status and evaluation split.

## Immediate validation sequence

- Reproduce `vp-vnp` under Lean 4.33.1 and capture `PrintAxioms.lean` plus the nanoda comparator result.
- Reproduce `3sum-apsp` under Lean 4.33.1, run both comparator configurations, and preserve the word-RAM scope boundary.
- Rebuild the OpenAI math Unique Games formalization with its exact dependency pins, then review its informal/formal statement correspondence and its non-nanoda comparator setting.
- Only after these steps, derive a VL-MATH representation or observer formulation and prove equivalence to the selected source statement.
- Keep REA on its separate host-side evidence path.

## Files

- `manifest.json`: current pinned intake records.
- `schema.json`: machine-readable manifest contract.

The manifest is intentionally conservative: entries describe source evidence and open obligations; none is promoted to an established VL-MATH theorem by inclusion here.
