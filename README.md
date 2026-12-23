# Growth in Entropy Games: Polynomial Time and Undecidability

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25552349.svg)](https://doi.org/10.5281/zenodo.25552349)

**Jiashuo Li and Haoran Xu**

[Paper (PDF)](paper/entropy-games.pdf) · [LaTeX source](paper/entropy-games.tex) · [SIAM LaTeX macros](https://epubs.siam.org/journal-authors)

We resolve the polynomial-time solvability problem for general entropy games with full observation, still open at ICALP 2022 and MFCS 2023. Under blind observation, strict comparison of the growth rate is undecidable, confirming Asarin et al.'s 2015 conjecture on imperfect information.

## Main results

Let $H_i(k)$ be the value after $k$ rounds from state $i$, and let $r_i$ be its exponential growth rate. In the blind model, the maximizer chooses one action for all branches in each round.

| Paper | Result | Lean theorem |
|---|---|---|
| Theorem 1.1 | Exact growth order $\Theta(k^{d_i}r_i^k)$ and a pair of optimal positional strategies in deterministic polynomial bit time. | [`exact_growth`](Lean/Statements/ExactGrowth.lean#L10) |
| Theorem 1.2 | The blind growth rate is computably approximable; deciding whether $r_i>2$ is $\Sigma^0_1$-complete. | [`strict_rate`](Lean/Statements/StrictRate.lean#L11) |
| Theorem 1.3 | Deciding whether $H_i(k)=O(2^k)$ under blind observation is $\Sigma^0_2$-complete, even when every stream has rate $2$ and every eventually periodic stream has bounded normalized counts. | [`critical_boundedness`](Lean/Statements/CriticalBound.lean#L11) |
| Corollary 6.1 | Uniform boundedness of matrix products is $\Sigma^0_2$-complete even for a pair of matrices with entries either $0$ or $1/2$, such that every nonempty product is power bounded and has spectral radius $1$. | [`matrix_products`](Lean/Statements/MatrixProducts.lean#L9) |

Both blind hardness results hold with two actions and unit weights: every state-action pair has two distinct successors except one with three. The hard instances in Theorem 1.3 have growth order $\Theta(k2^k)$ under full observation.

## Lean formalization

All four results are formalized in Lean 4 using Mathlib. The formalization includes the contraction solver, a finite-alphabet Turing machine with polynomial time and space bounds for full observation, and primitive recursive many-one reductions for the hardness results. Some intermediate results use alternative proofs.

The [main theorem interface](MainResults.lean) exposes the four statements in the `Zenodo` namespace. Use `import MainResults` to access them.

[Mathematical definitions](Lean/EntropyGames/) · [Specifications](Verification/Specifications.lean) · [Axiom audit](CoreAudit.lean)

## Build and verify

Install Git, [Elan](https://github.com/leanprover/elan), and Python 3.10 or later. The project pins Lean and Mathlib to 4.34.1. Run from the repository root:

```sh
python3 Verification/verify.py --fresh --mathlib-cache
```

Use `python` on Windows. The script checks the theorem interfaces, builds the project, audits axiom dependencies, and replays the project modules in the Lean kernel.

## License

The Lean code is licensed under the [Apache License 2.0](LICENSE). The authors retain copyright in the paper.

## Acknowledgment

ChatGPT assisted with the development and checking of the Lean proofs.
