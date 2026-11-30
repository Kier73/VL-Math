# Contributing to VL-Math

VL-Math welcomes ambitious questions and demands precise claims. A contribution may be exploratory, conjectural, computational, or formally verified; its status must be labeled accurately.

## Before adding a result

1. State the mathematical question and the intended interpretation.
2. Define the objects and assumptions explicitly.
3. Check whether Mathlib already provides relevant definitions or theorems.
4. Include examples and counterexamples that test the boundaries of the statement.
5. Keep exploratory code separate from proof-critical definitions.

## Lean requirements

- Use the toolchain pinned in `lean-toolchain`.
- Keep dependencies reproducible through `lake-manifest.json`.
- Run `lake build` before submitting.
- Do not merge claimed-complete results containing `sorry`, `admit`, or equivalent unfinished proof placeholders.
- State assumptions explicitly and inspect important axiom dependencies.
- Avoid `unsafe` in proof-critical paths.
- Prefer small modules, descriptive theorem names, and proofs that can be independently inspected.

## Documentation requirements

Every substantial definition or theorem should have a Lean docstring and an explanation in the relevant documentation. Record its motivation, assumptions, proof idea, examples, counterexamples, dependencies, limitations, and open questions.

## Contribution status

Use these labels in notes and pull requests:

- **Question**
- **Conjecture**
- **Experimental evidence**
- **Formalized definition**
- **Verified result**
- **Established result**

A green CI build checks the submitted formal development. It does not, on its own, certify that the theorem expresses the intended mathematics. Mathematical review remains necessary.
