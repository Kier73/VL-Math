# VL-Math theorem knowledge dataset

The canonical dataset is a **statement-only** corpus. Each JSONL record stores a Lean proposition, its mathematical domain, source provenance, Lean compatibility target, and independent knowledge/verification statuses. No proof terms, tactic scripts, or proof bodies belong in this directory.

## Current seed

- `statements/seed-core-v0.jsonl`: small curated bootstrap covering propositional logic, Boolean/De Morgan laws, arithmetic, order, induction-adjacent identities, and real-number basics.
- Seed statements are not yet certified merely because they are familiar mathematics. The validation pipeline must parse and elaborate each statement against the pinned Lean 4.36.0 / Mathlib 4.36.0 environment before its status advances from `statement_pending`.

## Record fields

- `id`: stable namespaced identifier.
- `domain`, `level`: curriculum metadata.
- `lean_version`, `imports`, `statement`: exact formal target.
- `source`: origin and immutable upstream reference/commit when harvested.
- `knowledge_status`: established, classical, conjecture, conditional, disputed, or unknown.
- `verification_status`: statement_pending, parsed, elaborated, proof_verified, or rejected.

Future schema versions should add source license, source theorem name, source commit, source file, source hash, namespace, required assumptions, duplicate/variant links, benchmark split, and model contamination metadata.

## Harvesting plan

1. Extract declaration names and types from pinned Mathlib and relevant Lean repositories using Lean's environment / LeanDojo tracing, not regular-expression scraping alone.
2. Import MiniF2F, LeanDojo, FIMO and other compatible statement datasets with their original licenses and provenance.
3. Import theorems from `Kier73/math`, `Kier73/formal-math`, and `Kier73/formal-papers` only after separating source manuscript claims, formal challenge statements, solution declarations, and comparator-verified results.
4. Translate the VL-Math core library into normalized statement records while preserving a link to its original Lean declaration.
5. Generate VL combinations as explicitly labeled conjectures or derived targets; never relabel them as established facts.

## Split policy

Keep four partitions separate: (1) established knowledge for representation/pretraining, (2) theorem-proving training tasks with proof/tactic data stored outside this statement-only corpus, (3) frontier/open targets, and (4) contamination-resistant evaluation. Deduplicate by elaborated expression and alpha-equivalence, not string similarity alone. Hold out premise families and source revisions, not merely random rows.

## Scale

The target is a large continuously refreshed corpus, not a fixed hand-written list. Harvesting Mathlib and LeanDojo-class sources should provide the first major scale increase; the frontier repositories and VL-generated statements add breadth and novel composition. Dataset size must always be reported alongside unique elaborated statements, provenance coverage, licensing coverage, and validation status.
