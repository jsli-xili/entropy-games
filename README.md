# Entropy Games in Polynomial Time

> **Review branch — not release-ready.** The authoritative TeX source has been revised; the checked-in PDF remains the previous version pending rebuild and synchronization. The Lean files are initial drafts until the verification workflow succeeds. See the [internal referee report](Verification/referee-report.tex) and [formalization scope](Verification/formalization-scope.tex).

Preprint by **Jiashuo Li** (Zhengzhou University of Light Industry) and **Haoran Xu** (Henan Polytechnic University), 2026. Both authors contributed equally and share first authorship; author order is as listed.

[Paper (PDF)](paper/Entropy-Games-in-Polynomial-Time.pdf) · [LaTeX source](paper/Entropy-Games-in-Polynomial-Time.tex) · [Citation metadata](CITATION.cff) · [Technical notes](docs/technical-notes.md)

Akian, Gaubert, Naepels and Terver ([MFCS 2023, p. 10:4](https://doi.org/10.4230/LIPIcs.MFCS.2023.10)) asked whether general entropy games can be solved in polynomial time. This preprint presents a proof of an affirmative answer.

## Main results

For finite entropy games with binary-encoded positive integer or rational weights on People's edges and no dead ends, the algorithm computes:

- optimal positional strategies for both players, simultaneously at every initial state;
- exact growth-rate values as real algebraic numbers;
- threshold decisions in deterministic polynomial bit time.

No restriction on the number of Despot states, matrix rank or irreducibility is required. The proof establishes a quantitative spectral comparison for discounted residuals and uses one invocation of the maximum-norm contraction approximation algorithm ([Fearnley, Theorem 4.1](https://arxiv.org/abs/2612.02217v1)).

## Proof structure

1. Construct a discounted logarithmic dynamic programming operator that is a maximum-norm contraction.
2. Relate one-sided residual bounds to the spectral radii of reachable strategy submatrices using diagonal similarity and reachability.
3. Choose a polynomial-bit discount and approximation precision using algebraic root separation.
4. Recover exact optimal positional strategies by greedy choices and compute the exact values using characteristic polynomials and real-root isolation.

The contraction solver is an external theoretical dependency, not an implementation included in this repository. The complexity claim is polynomial **bit** time, not strong polynomiality or a practical runtime guarantee.

## Build the manuscript

With a LaTeX distribution providing pdfLaTeX, AMS packages, Latin Modern, geometry and hyperref:

```sh
cd paper
pdflatex -interaction=nonstopmode -halt-on-error Entropy-Games-in-Polynomial-Time.tex
pdflatex -interaction=nonstopmode -halt-on-error Entropy-Games-in-Polynomial-Time.tex
```

The bibliography is included in the source; no separate BibTeX run is required.

## Citation and status

Please cite the preprint using [CITATION.cff](CITATION.cff). See the [releases page](https://github.com/jsli-xili/entropy-games-in-polynomial-time/releases) for any subsequently archived versions.

This is a research preprint, not a peer-reviewed publication. The repository currently contains a mathematical proof and an initial, not-yet-verified Lean development rather than an executable solver or a completed machine-checked formalization. The manuscript discloses assistance from ChatGPT in the acknowledgment.

## Verification (initial development)

```sh
lake update
lake exe cache get
python3 Verification/verify.py
```

The repository follows the MMN layout with a root Lean import, modular sources, a separate axiom audit and pinned toolchain. The verification command checks only the specific theorems listed in CoreAudit.lean. See Verification/formalization-scope.tex for statement correspondence and remaining work. Do not treat successful checks of these sublemmas as verification of the full polynomial-time result.
