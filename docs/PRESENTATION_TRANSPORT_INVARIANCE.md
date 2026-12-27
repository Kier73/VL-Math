# Presentation transport invariance

**Status:** formal prototype; awaiting Lean CI.  
**Research context:** BSD structural adaptation, especially transport between admissible coordinate presentations.

## Result

`VLMath.Core.PresentationTransport` formalizes a general multiplicative transport law.

Let a finite family of measurements be indexed by `ι`. For a source presentation `A`, a target presentation `B`, and an equivalence `e : A ≃ B`, suppose each target factor is related to its source factor by a weight:

\[
g_i(e(x)) = w_i f_i(x).
\]

Then the composite ledger obeys

\[
\prod_i g_i(e(x))
=
\left(\prod_i w_i\right)
\left(\prod_i f_i(x)\right).
\]

Consequently, if the product of the weights is one, the composite is invariant:

\[
\prod_i w_i = 1
\quad\Longrightarrow\quad
\prod_i g_i(e(x)) = \prod_i f_i(x).
\]

The Lean theorems are `finiteProduct_transport_law` and `finiteProduct_transport_invariant`.

## Why the two-level statement matters

The stronger transport law records the residual scale factor instead of hiding it. This means a failed invariance test is informative: the aggregate changes by exactly the product of the declared weights. The invariant corollary is only available after proving that this compensation product is the identity.

This is a generic theorem over a commutative monoid. It does not assume that factors are positive, real-valued, arithmetic, or BSD quantities. Those structures must be supplied by a future application.

## BSD-facing interpretation

The BSD source proof transports arithmetic data across choices of Weierstrass equation and lattice basis. Individual terms may require nontrivial comparison laws; the normalized composite is the natural invariance target.

This prototype supplies the algebraic skeleton for such a proof:

1. identify the admissible presentation equivalence;
2. define each source and target factor in its correct type;
3. prove the factorwise transport equation and its normalization;
4. multiply the transport weights;
5. derive aggregate invariance only when their product is one.

No BSD factor has yet been instantiated here. In particular, this file is not a new BSD theorem and does not establish the source theorem's arithmetic transport lemmas.

## Next formal experiments

- Instantiate the theorem for a finite exact model with at least two nontrivially changing factors and compensating weights.
- Add inverse transport and composition laws, so presentation changes form a groupoid-like system and ledger transport is functorial.
- Compare the generic algebraic law with the exact transport lemmas in the pinned OpenAI Math BSD implementation.
- Investigate which factors are naturally units, which live in a group with zero, and where positivity or normalization hypotheses are genuinely required.

## Acceptance boundary

The prototype is accepted only as a generic multiplicative theorem after Lean CI passes. Any arithmetic instantiation needs its own hypotheses and proofs. Analogy with BSD is motivation, not evidence of an arithmetic application.
