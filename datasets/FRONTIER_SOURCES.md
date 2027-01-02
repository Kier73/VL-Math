# Frontier statement source index

This index records high-value external statement surfaces for ingestion. It intentionally stores source pointers and declaration identities rather than copying unreviewed theorem claims into the trusted core corpus.

## Anthropic formal-math: zeta23

- Repository: https://github.com/anthropics/formal-math
- Local mirror: https://github.com/Kier73/formal-math
- Project: `zeta23/`
- Trusted statement surface: `zeta23/Challenge.lean`
- Matching proof development: `zeta23/Solution.lean` and `zeta23/Zeta23/`
- Toolchain: Lean `v4.33.0-rc2`, Mathlib commit `51e6992efd06126df61a496bebf8f49482a4e129`
- License: Apache-2.0
- Statement count: 17 headline statements, plus a separate six-statement `XiPrime` topic.
- Source status: repository README describes the headline development as sorry-free and with only the three standard Lean axioms; the Challenge file intentionally uses `sorry` as the trusted statement-only comparator surface. The two files have different roles and must not be confused.

The 17 headline declarations are:

- `two_thirds_on_critical_line`
- `two_thirds_on_critical_line_cumulative`
- `two_thirds_simple_on_critical_line`
- `two_thirds_simple_on_critical_line_cumulative`
- `five_sixths_distinct`
- `five_sixths_distinct_cumulative`
- `montgomery_taylor_on_critical_line`
- `montgomery_taylor_simple_on_critical_line_mult`
- `montgomery_taylor_simple_on_critical_line_mult_cumulative`
- `montgomery_taylor_distinct_mult`
- `montgomery_taylor_distinct_mult_cumulative`
- `dirichlet_two_thirds_on_critical_line`
- `dirichlet_two_thirds_simple_on_critical_line`
- `dirichlet_five_sixths_distinct`
- `dirichlet_montgomery_taylor_on_critical_line`
- `dirichlet_montgomery_taylor_simple_on_critical_line_mult`
- `dirichlet_montgomery_taylor_distinct_mult`

This is a substantial theorem about proportions of nontrivial zeta zeros and primitive Dirichlet L-function zeros. It is **not** the Riemann Hypothesis. The corpus must preserve that distinction and the exact epsilon-form statements, counting functions, multiplicity conventions, and hypotheses from the source.

## Other formal-math projects

The local fork's README identifies additional projects suitable for staged ingestion:

- `3sum-apsp/`: fine-grained word-RAM complexity statements.
- `eth/`: deterministic counting algorithm and ETH consequence.
- `vp-vnp/`: algebraic circuit lower bounds and VP/VNP separation.
- `lattices/`: lattice algorithms and lattice-based cryptography.
- `isp-hilbert-spaces/`: invariant-subspace result for a bounded operator on separable complex Hilbert space.

Each project must be imported using its own pinned toolchain and exact challenge/solution/comparator arrangement. Do not assume it builds under VL-Math's Lean 4.36.0 environment.

## Other frontier reservoirs

- OpenAI mathematical collection: `Kier73/math` — 821 manuscripts across 386 families at the currently inspected repository head; only the formalized subset and exact statement surfaces should enter the verified formalization index. Manuscript-level claims remain source claims until formally checked.
- Google DeepMind formal papers: `Kier73/formal-papers` — inspect upstream updates separately from the local mirror and pin each imported revision.
- VL-Math: `VLMath/Core/` — export all existing declarations and their dependency closure into the VL statement partition.
