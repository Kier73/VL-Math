# VL-Math theorem-proving RSI programme

**Status:** architecture specification and bootstrap seed committed; no model training or autonomous proof loop is claimed to have run yet.

## Objective

Build an iterative theorem-proving research system whose mathematical knowledge is grounded in a provenance-preserving statement corpus and whose proof claims are accepted only after independent Lean kernel checking. The loop should increase mathematical capability without allowing generated conjectures, unverified manuscripts, model confidence, or self-generated data to masquerade as established knowledge.

## System layers

1. **Knowledge substrate** — statement-only JSONL records in `datasets/statements/`; source, revision, licensing, hypotheses, status, and elaborated-expression identity are mandatory for harvested records.
2. **Proof/training substrate** — separate store for theorem states, premise candidates, tactic trajectories, complete proof attempts, kernel outcomes, and resource usage. This store is deliberately not the canonical statement corpus.
3. **Retrieval and representation** — theorem embeddings, premise graph, dependency graph, semantic clusters, and exact Lean declaration lookup. Embeddings are navigation aids, never evidence of truth.
4. **Lean interaction environment** — one isolated Lean worker per attempt, pinned Lean/Mathlib toolchain, bounded CPU/memory/time, deterministic request and response envelopes, and reproducible source snapshots.
5. **Search policy** — model proposes tactics; best-first/beam search, premise retrieval, deterministic automation, and tactic portfolios explore alternatives. Every state transition is obtained from Lean, not predicted by the model.
6. **Certificate boundary** — successful proof term is recompiled by the pinned Lean kernel in a clean process. Record theorem statement hash, proof hash, toolchain, imports, axioms, environment hash, and logs.
7. **RSI controller** — schedules curriculum, training, evaluations, simplification challenges, and dataset refresh. It may propose changes to definitions and tactics, but promotion requires tests and independent verification.
8. **Cross-repository communication** — exchange versioned capability envelopes and append-only receipts through GitHub Actions and existing VL adapters. Repositories communicate artifacts and results, not unchecked natural-language assertions.

## Iteration protocol

For each immutable iteration ID:

1. Snapshot the statement corpus, proof corpus, model checkpoint, retriever index, tactic policy, Lean toolchain, and all source revisions.
2. Pretrain or fine-tune only on licensed and provenance-tracked material. Preserve a contamination-resistant test set.
3. Train tactic selection / proof search with verifiable environment rewards. A reward is earned only when Lean reports a closed goal and a clean independent kernel check succeeds. Penalize timeouts, invalid tactics, resource abuse, and unsound data promotion.
4. Select an **open** target by status, not by model assertion. The target's formal statement and hypotheses must be frozen before search.
5. Search for a proof using retrieved premises and bounded tactic search. A theorem already in Mathlib is not an open problem; classify it as a rediscovery/reconstruction task.
6. For simplification tasks, compare proof terms under the same proposition and environment. Measure term size, elaboration time, kernel-check time, dependency count, and proof robustness. A shorter source string is not automatically a smaller or better proof.
7. Verify each candidate in a fresh process. Audit `#print axioms`, prohibited placeholders, unsafe escape hatches, and external oracles according to the project's proof policy.
8. Add successful theorem results to the verified theorem index. Add genuinely new definitions/conjectures to a separate frontier partition with their derivation and counterexample search history. Never add generated proofs to the statement-only corpus.
9. Evaluate on frozen unseen theorem families and novel-premise splits. Track solved rate, pass@k, proof length, premise novelty, generalization, checker time, and failure classes.
10. Publish a signed/content-addressed iteration receipt and only then advance the model or corpus snapshot.

## Milestones

### M0 — grounded statement bootstrap

- Establish the schema, provenance policy, statement-only seed, and status vocabulary.
- Typecheck every seed statement in the pinned environment.
- Preserve source/knowledge/verification status independently.

### M1 — bulk theorem harvesting

- Trace pinned Mathlib using LeanDojo or native Lean environment export.
- Import MiniF2F and compatible public corpora with licenses.
- Audit the OpenAI, Anthropic, and DeepMind formal repositories; ingest exact statements and comparator status.
- Export all existing VL-Math declarations as a separate VL partition.
- Deduplicate by elaborated expression while retaining all source aliases.

### M2 — proof environment baseline

- Implement Lean worker API with proof-state observation, tactic submission, timeout and clean recheck.
- Establish baseline deterministic automation and retrieval-only performance before training.
- Build a curriculum from Boolean identities through algebra, induction, structures, analysis and frontier targets.

### M3 — model and tactic learning

- Evaluate the existing Agent-Improv / embedding-Gemma / GTN pathways as compact representation and retrieval components. Verify the actual checkpoint, tokenizer, embedding dimensions, license, and runnable inference path before integration.
- Compare small-model local inference, hosted inference, and adapter-based fine-tuning. Do not assume a 5 MB embedding artifact is a generative prover.
- Use SFT from licensed tactic traces where available, then GRPO or another verifiable RL method against the live Lean environment.
- Train retrieval and tactic policies as separable components so a model can improve premise selection without changing the trusted checker.

### M4 — recursive theorem discovery

Run three distinct task streams:
- **Rediscovery:** prove known closed theorems from statements alone, measuring independent proof reconstruction.
- **Compression:** generate alternative proofs of the same proposition and compare normalized proof-term and checking costs.
- **Frontier:** select genuinely open, precisely formalized statements and search for proofs or counterexamples. Preserve failed attempts and do not call an unproved target a result.

The user's proposed first-induction milestone should be logged explicitly: first successful proof whose essential reasoning uses induction, with theorem ID, proof hash, model/checkpoint, tactic trajectory, and independent checker receipt. Track simpler milestones first: propositional identities, arithmetic normalization, recursive definitions, and induction.

### M5 — adaptive expansion

- Propose new definitions and theorem combinations from the VL representation graph.
- Run bounded finite-model checks, counterexample search, and typechecking before proof search.
- Promote only verified proofs; keep conjectures and experimental evidence in separate partitions.
- Trigger retraining only when new data passes provenance, deduplication, licensing, and evaluation gates.

## Checker scaling

Lean kernel checking remains the trust anchor. Do not replace it with a faster unchecked verifier because it becomes a bottleneck. Instead:
- cache elaborated declarations and dependency artifacts by exact environment hash;
- parallelize independent proof attempts and shard theorem batches;
- compile once, reuse immutable dependency snapshots, and separate search cost from kernel-check cost;
- use proof-producing SAT/SMT/decision procedures whose certificates are checked by Lean;
- use compact proof certificates (LRAT/ER/other formally connected formats) where the target logic permits;
- benchmark kernel time and artifact size before considering any alternate checker, and require a proved soundness bridge before trusting one.

## Machine code and binary artifacts

Keep binaries out of the theorem-statement JSONL. Store model weights, tokenizers, executable Lean workers, compiled artifacts, and generated certificates in a separate content-addressed artifact registry. Every artifact needs SHA-256, source revision, build recipe, license, toolchain/ABI, architecture, and reproducibility metadata. Binary artifacts are executable inputs and must be sandboxed; they are not mathematical evidence.

## First implementation priority

The highest-leverage first build is a reproducible corpus harvester plus Lean statement validator, followed by a Lean interaction worker. This turns the existing VL-Math compiler, Mathlib dependency, formal-math repositories, Agent-Improv adaptation infrastructure, and cross-repository CI into a measurable theorem-learning pipeline rather than starting with expensive model training.
