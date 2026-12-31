# Triangular-batch computation as a reusable algebraic construction

**Research note:** 2026-12-31  
**Status:** theorem-backed abstraction and formalization programme; no claim that the construction applies to arbitrary operators.

## Source construction

Josh Alman's *Optimal-Size Linear Circuits for the Walsh-Hadamard Transform and all Finite Abelian Fourier Transforms* (Hexagon 2612.12732v1) proves an \(O(N\sqrt{\log N})\) rational-coefficient linear-circuit bound for the WHT, then reduces every finite abelian Fourier transform to WHT calls. The proof's central intermediate object is not an ordinary circuit for one input, but a **triangular computation on a batch**.

For a matrix \(B\), a triangular batch has a copy-index basis in which its action is block lower triangular and each diagonal block is the desired \(B\). The basis change is used to prove the identity; the construction does not need to execute that basis change. Composing triangular computations preserves the diagonal action. If their lengths are \(H_1,\ldots,H_s\), a compatible combined ordering has length at most \(1+\sum_i(H_i-1)\).

This is a precise form of shared computation with controlled one-way dependency: earlier copies may influence later copies, but never the reverse. The diagonal blocks remain exact.

## Error correction by nilpotence

The proof also uses a reusable correction pattern. Let \(T\) be a desired operator and \(\widetilde T\) an approximation on a triangular batch. If

- \(\Delta=T-\widetilde T\) is strictly block triangular, hence nilpotent;
- \(T\) and \(\widetilde T\) commute;

then

\[
e^T=e^{\widetilde T}e^\Delta,
\qquad
e^\Delta=\sum_{j=0}^{H-1}\frac{\Delta^j}{j!}
\]

for batch length \(H\). The correction is finite and exact. It is not a generic approximation theorem: commutation, strict triangularity, and coefficient-domain validity are essential hypotheses.

## The WHT-specific ingredients

The full proof additionally relies on:

1. The subset-sum factorization \(H_n=Z\operatorname{diag}((-2)^{|S|})Z^{\mathsf T}\), where \(Z[S,T]=[T\subseteq S]\).
2. Splitting subset sums into Hamming-weight intervals over several shifted copies.
3. Turning grouped rises into commuting involutions, then applying short products of those involutions.
4. Reducing intermediate operations to sparse matrix applications on encoded controls.
5. Continuing partial subset sums past interval boundaries with projections diagonal in the subset-sum basis.
6. Converting a triangular batch into one exact input by a restricted three-pass product identity and nilpotent error correction.
7. Extending the WHT result to arbitrary finite abelian groups using cyclic reductions, Good, Bluestein, and Cooley–Tukey constructions.

The details matter. The square-root logarithmic bound is not obtained by simply applying a smaller FFT recursively; the proof explicitly avoids a \(2^{O(\log^* N)}\) loss.

## VL-Math formalization sequence

Formalize the theorem in layers so that the proof does not become one opaque imported result.

### Layer A — exact linear circuits

- A gate reads two earlier wires and forms \(au+bv\).
- A circuit has a finite topological order and an explicit output map.
- Define circuit size as the number of binary gates, keeping scalar output conventions explicit.
- Define exactness by equality of the induced matrix over \(\mathbb Q\).
- Distinguish circuit existence from a uniform algorithm that constructs a circuit.

### Layer B — triangular batches

- Define a finite family of copies and block decomposition.
- Define block-lower-triangular maps with diagonal blocks equal to \(B\).
- Prove composition and the combined-length bound.
- Prove that the diagonal computation is independent of off-diagonal error blocks.
- Make the copy-basis witness explicit in the statement; do not charge a basis change as executed work if it is only a proof witness.

### Layer C — nilpotent correction

- Define strict block triangularity and prove \(\Delta^H=0\).
- Define the finite exponential polynomial over a characteristic-zero field.
- Prove the commuting factorization.
- Track factorial denominators. A rational identity over \(\mathbb Q\) cannot automatically be reduced to \(\mathbb F_p\) if any denominator is divisible by \(p\).

### Layer D — WHT construction

- Define the Boolean-cube character matrix and prove the subset-sum factorization.
- Formalize Hamming-weight interval partitions and shifted copies.
- Formalize commuting rises, involutions, sparse matrix bounds and the three-pass identity.
- Establish the asymptotic recurrence and close the record-maximum argument without hiding constants or uniformity assumptions.

### Layer E — finite abelian reduction and RAM accounting

- State the cyclic-factor reductions separately from the WHT theorem.
- Account for all WHT call sizes and auxiliary gates.
- Keep the paper's nonuniform linear-circuit theorem distinct from the Big O Speedrun uniform exact-RAM theorem, whose cost model also charges circuit construction, scalar preparation, indexing, and memory operations.

## Transfer to Virtual Layer research

The abstract triangular-batch pattern is a candidate for reusable structure when an operator admits exact linear composition and the off-diagonal dependency can be proven nilpotent. Potential applications include repeated linear operators, structured observer-coordinate changes, and compiled state-transition operators.

Do not generalize it to arbitrary nonlinear programs by analogy alone. A transfer requires an explicit algebraic carrier, exact operator semantics, a compatible basis witness, a nilpotent error ideal, and a cost-preserving implementation. If any of those are missing, the idea remains a research hypothesis.

## Evidence ledger

- The external theorem is established in the cited preprint; the board reports a Lean-verified uniform exact DFT program.
- This note records a decomposition and formalization plan, not an independent proof.
- The repository's separate exact-circuit evaluator is a verification substrate and butterfly baseline; it does not implement the optimal circuit.
- Every future port must record gate count, coefficient growth, denominator admissibility, construction cost, execution cost, and independent matrix equality.

## References

- [Alman, *Optimal-Size Linear Circuits for the Walsh-Hadamard Transform and all Finite Abelian Fourier Transforms*](https://hexagonmath.org/2612.12732v1), especially Sections 2–7 and Appendices A–G.
- [Big O Speedrun exact DFT](https://bigospeedrun.com/exact-dft).
- [OpenAI math repository](https://github.com/openai/math), finite Fourier-transform lower-bound work.
