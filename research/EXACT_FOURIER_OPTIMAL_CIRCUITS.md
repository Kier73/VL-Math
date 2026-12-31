# Exact Fourier circuits at the optimal linear-circuit scale

**Research record:** 2026-12-31  
**Status:** external theorem and Lean-verified DFT program identified; applicability mapped; no local implementation or VL-Math formalization claimed.

## Result

The exact-DFT result on [Big O Speedrun](https://bigospeedrun.com/exact-dft) reports a uniform algorithm with arithmetic work

\[
O(N\sqrt{\log N})
\]

for every positive transform length. The board reports Josh Alman's result as Lean verified on 2026-12-30. Its stated linear-circuit lower bound is \(\Omega(N\sqrt{\log N})\), so this is the matching scale in the board's model.

The companion paper is Josh Alman, [*Optimal-Size Linear Circuits for the Walsh-Hadamard Transform and all Finite Abelian Fourier Transforms*](https://hexagonmath.org/2612.12732v1), Hexagon 2612.12732v1 (2026-12-31). Its main theorem states that every finite abelian group of order \(N\) has a binary linear circuit over \(\mathbb C\) of size \(O(N\sqrt{\log N})\), with a constant independent of the group. The Walsh-Hadamard transform (WHT) is the core construction; the general finite-abelian result, including the DFT for every length, is reduced to WHT calls.

For the WHT itself, the paper states that the circuit can use rational coefficients. This is a significant bridge to exact algebraic and modular experiments, but it does **not** by itself establish that the circuit can be reduced modulo every prime: the denominators of every coefficient must first be checked against the target characteristic.

## Construction ideas worth preserving

The improvement is not a faster radix schedule for the ordinary butterfly network. The paper changes the shape of the circuit.

1. **Batch several transforms.** It first computes many copies in a common basis. Each output may contain controlled contributions from earlier inputs, producing a block-triangular computation whose diagonal blocks are the desired transforms.
2. **Exploit a shared basis.** Computations are arranged so that changes of basis and smaller transforms can be shared rather than paid independently for every copy.
3. **Use Hamming-weight intervals.** The WHT is related to subset-sum operators on the Boolean cube. Partitioning weights into intervals makes most contributions local; a carefully chosen number of copies controls the cost of crossing interval cuts.
4. **Apply sparse operators efficiently.** The construction reduces intermediate operations to sparse matrix applications and smaller WHTs.
5. **Remove cross-input dependencies.** The triangular batch is converted back to independent single-input transforms without losing the asymptotic bound.
6. **Reduce arbitrary finite abelian groups.** Cyclic-factor reductions, together with Good, Bluestein, and Cooley–Tukey ideas, reduce the general Fourier transform to a bounded collection of WHT calls and linear gates.

The proof overview is especially important: a naive recurrence for reducing WHT dimension can accumulate a \(2^{O(\log^* N)}\) loss. The paper's batching and dependency-removal argument is what avoids that loss and reaches the exact square-root logarithmic exponent.

## Model boundaries

Keep these distinctions explicit in every translation:

- **Linear-circuit size** counts binary gates that form arbitrary linear combinations of two available values. It is not a statement about bit operations, finite-precision floating point, cache behavior, or wall-clock performance.
- **Big O Speedrun's exact RAM statement** is stronger in a different direction: it charges circuit construction, scalar preparation, indexing, memory operations, and root selection, under its stated exact-arithmetic model. The model supplies one root of unity at unit cost, while requiring its order and the other constants to be derived within the bound.
- **The root-of-unity convention and transform normalization** must be recorded. Forward/inverse signs and scale factors must not be silently mixed.
- **Rational WHT coefficients do not automatically define coefficients in \(\mathbb F_p\).** A rational coefficient \(a/b\) can be mapped to \(\mathbb F_p\) only when \(b\not\equiv0\pmod p\). A complete modular port must establish denominator admissibility for the full generated circuit, not just for its final matrix.
- **Sparse representations remain sparse.** A theorem for a full linear transform does not justify materializing a dense transform when the task already has a sparse direct construction.

## VL-Math programme

This result is a useful case study for the repository's central distinction between structure, representation, transformation, invariants, and inference.

### Formalization targets

1. State the WHT matrix over a field and its character identity on \((\mathbb Z/2\mathbb Z)^k\).
2. Define a binary linear circuit and its size independently of any implementation.
3. Formalize the exactness condition: the circuit's output matrix equals the WHT matrix.
4. Separate a family of circuits from a uniform algorithm that constructs a circuit for every input length.
5. Formalize the finite-abelian reduction and account for the costs of its WHT calls and auxiliary gates.
6. Keep the asymptotic upper bound separate from the lower bound and from the exact-RAM accounting.
7. Audit imported axioms and dependencies; do not treat a passing build as validation of a mismatched statement.

### Experiments before porting

- Reproduce small WHT matrices exactly and compare candidate circuit outputs entry-by-entry.
- Record circuit gate count, coefficient bit lengths, denominator factorization, construction cost, and memory use separately.
- Check the full circuit on basis vectors; add random exact vectors only as supplementary differential tests.
- For each target prime, prove all denominators are invertible before reducing coefficients modulo that prime.
- Compare the exact algorithm against the ordinary butterfly on realistic sizes. The asymptotic theorem has unspecified constants and is not a claim of practical speedup at small sizes.
- For arbitrary DFT lengths, separately account for root-of-unity acquisition, order finding, scalar derivation, and exact coefficient representation.

## Repository application map

- **VL-Math:** mathematical definitions, theorem statements, proof dependencies, and a model-aware complexity ledger.
- **In-Formation-Space:** candidate WHT call sites and exact finite-field compatibility experiments; see its SPN-011 research record.
- **Virtual-Layer-Dynamics:** possible structural linear-operator backend only where a full transform is actually required and its representation is preserved.
- **Intelligent-Emulation:** a future transform capability with an explicit contract, independent oracle, cost model, and receipts—not an unconditional replacement for all Fourier-like operations.

## Provenance and references

- [Big O Speedrun exact DFT board](https://bigospeedrun.com/exact-dft) — result, lower-bound statement, and Lean-verification status.
- [Alman, *Optimal-Size Linear Circuits for the Walsh-Hadamard Transform and all Finite Abelian Fourier Transforms*](https://hexagonmath.org/2612.12732v1) — construction and proof overview.
- [OpenAI, *The logarithmic exponent of finite Fourier transforms*](https://github.com/openai/math/blob/main/preprints/The%20logarithmic%20exponent%20of%20finite%20Fourier%20transforms-November-24-2026/paper.pdf) — lower-bound context.
- [Lean submission used by the board](https://github.com/bigospeedrun/verifier/blob/76cb19c486ebc5dcc5cb2686f52b2cd33b1ff16d/submissions/dft/jalman-sharp/Submission.lean) — exact DFT theorem wrapper and imports.

This record is an applicability and formalization plan. It does not claim that the external circuit has been ported, independently rebuilt, or benchmarked in VL-Math.


## Formalization progress (2026-12-31)

The following reusable mathematical components are now implemented in Lean and merged:

- `VLMath.Core.TriangularBatch`: block-lower-triangular batches with a shared diagonal target; composition preserves the triangular form and composes the diagonal targets.
- `VLMath.Core.TriangularBatchOffDiagonal` and `TriangularBatchNilpotence`: the off-diagonal error is strictly lower triangular, and a finite copy-rank argument proves the explicit bound \(E^{|C|}=0\).
- `VLMath.ExactFourier.OrientedDigit`: an exact three-state/two-coordinate factorization, its unit diagonal and one-way orientation properties, and tensor closure.
- The tensor construction multiplies relative intermediate dimensions. The seed ratio is \(2/3\); tensoring two copies gives \(4/9\). The full recursive existence bound remains a follow-on formalization target.

The oriented factorization and triangular-batch results formalize distinct mechanisms. The first reduces an intermediate representation; the second preserves independent diagonal computations while allowing lower-triangular dependencies. They should not be collapsed into one generic optimization claim.

The exact prime-length cyclotomic DFT oracle is implemented in In-Formation-Space TCN-015. The actual \(O(N\sqrt{\log N})\) construction has not yet been ported into either circuit representation. The next step is to reconstruct its uniform WHT circuit builder and verify its exact matrix against the cyclotomic oracle (for DFT) or rational circuit oracle (for WHT).
