# Technical notes on the preprint

These notes make the proof interfaces and scope easier to inspect. They supplement the manuscript; they are not an independent peer review or a formal verification certificate.

## External dependencies

- [Akian et al., The operator approach to entropy games (2019), arXiv v1](https://arxiv.org/abs/1904.05151v1): positional determinacy (Theorem 10), the free-initial-state interpretation (Proposition 11), and background on integer-matrix eigenvalue separation. The revised manuscript proves its own explicit bound.
- [Fearnley, How OpenAI solved the L-infinity-norm contraction problem in polynomial time, arXiv v1](https://arxiv.org/abs/2612.02217v1): Theorem 4.1 and the finite-precision oracle reduction in Section 4.
- Standard nonnegative matrix spectral-radius bounds, strongly connected components, integer polynomial arithmetic and exact real-root isolation.

## Finite-precision interface

Write L for the binary input length, n for the number of Despot states, W for the maximum row sum, and delta for the dyadic discount gap in Section 4 of the manuscript.

The normalized map is g(z) = G_delta(B z)/B on the unit cube. In the notation of Fearnley's Section 4, its contraction factor is 1-delta and its target residual is epsilon = delta^2/(2B). A dyadic grid width 2^(-k) at most delta*epsilon/16 therefore needs only O(log(1/delta) + log B) bits. Both quantities are polynomially bounded in L by the choice of discount in the manuscript.

At these grid points, the rational inputs to log-sum-exp have polynomial bit length even when their magnitudes are exponentially large. Subtract the largest exponent before evaluating. The remaining exponential arguments are nonpositive and can be truncated below a threshold chosen from the requested absolute error and the binary bound on W. The stabilized sum is between 1 and W, so the logarithm is well-conditioned for absolute approximation. Rational rescaling and the finite min/max operations preserve polynomial-bit-time evaluability; the requested output precision can be achieved by increasing intermediate precision by polynomially many bits.

Fearnley's finite-grid reduction needs only such rational evaluations. Equivalently, on the bounded input and precision lengths needed by that reduction, a polynomial-time evaluator can be compiled uniformly into a polynomial-size Boolean circuit. No exact representation of transcendental real numbers or exact comparison of exponential expressions is required.

## Why reducible games are covered

The spectral comparison is statewise rather than a global Perron-root estimate. For the upper bound, the reachable set in the original matrix is closed under outgoing edges. For the lower bound, delete edges that decrease the coordinate by more than h, then use the principal submatrix on the set reachable via retained edges. This submatrix need not be irreducible or closed in the original matrix; the lost row mass is bounded and spectral radius is monotone under nonnegative matrix inclusion.

The positive payoff from each state is an eigenvalue of a reachable integer submatrix (equivalently of the full strategy matrix, by the SCC decomposition). Its dimension is at most n, its entries are bounded by W, and the payoff lies in [1,W]. The revised manuscript proves a gap of (2W)^(-2n^2) for distinct eigenvalues using the discriminant of a monic square-free integer polynomial. Dividing by W gives a uniform logarithmic gap across states and policy pairs.

For the extracted policies, the upper and lower residual inequalities apply to every positional opponent. Once twice the spectral error is smaller than the logarithmic gap, the ordering of the two payoffs is exact. Positional determinacy in each one-player restriction extends these saddle inequalities to history-dependent opponents.

## Scope of verification

The review branch contains an initial Lean development, not yet validated, and no executable implementation of the contraction solver. A useful first formalization target is the manuscript's spectral comparison lemma, followed by the separation-to-saddle argument. A formal proof of the complete polynomial-time theorem would additionally require formalizing the external contraction algorithm (or explicitly stating it as a hypothesis), positional determinacy, exact algebraic computation and bit complexity.

No claim of full machine verification is made.
