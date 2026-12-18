# Entropy Games in Polynomial Time

This repository contains the paper *Entropy Games in Polynomial Time* by **Jiashuo Li** (Zhengzhou University of Light Industry) and **Haoran Xu** (Henan Polytechnic University), and its Lean 4 development.

Both authors contributed equally and share first authorship.

[Paper (PDF)](paper/Entropy-Games-in-Polynomial-Time.pdf) · [LaTeX source](paper/Entropy-Games-in-Polynomial-Time.tex)

Akian, Gaubert, Naepels and Terver ([MFCS 2023, p. 10:4](https://doi.org/10.4230/LIPIcs.MFCS.2023.10)) asked whether general entropy games can be solved in polynomial time. We give an affirmative answer via a statewise spectral comparison and the maximum-norm contraction algorithm ([Fearnley, Theorem 4.1](https://arxiv.org/abs/2612.02217v1)).

## Main results

For finite entropy games with binary-encoded positive rational weights on People's edges and no dead ends, we obtain a deterministic polynomial-bit-time algorithm computing:

- optimal positional strategies for both players, simultaneously at every initial state;
- exact growth-rate values as real algebraic numbers;
- rational threshold decisions.

## Formalization

| Paper | Lean theorem |
| --- | --- |
| Lemma 2 — Statewise spectral comparison | [`spectral_comparison`](EntropyGames/MainTheorems.lean) |
| Theorem 1 — Recovery of optimal positional strategies | [`optimal_positional_from_approx`](EntropyGames/MainTheorems.lean) |

The Lean theorems use the classical matrix radius laws as explicit hypotheses; policy recovery also assumes the uniform eigenvalue separation estimate and an approximate fixed point. See [formalization scope](Verification/formalization-scope.tex).

[Game model](EntropyGames/GameModel.lean) · [Specifications](Verification/Specifications.lean) · [Axiom audit](CoreAudit.lean)

## Build and verify

Install Git, [Elan](https://github.com/leanprover/elan), and Python 3.8 or later.

```sh
lake exe cache get
python3 Verification/verify.py
```

Use `python` on Windows.

## Build the paper

```sh
cd paper
pdflatex -interaction=nonstopmode -halt-on-error Entropy-Games-in-Polynomial-Time.tex
pdflatex -interaction=nonstopmode -halt-on-error Entropy-Games-in-Polynomial-Time.tex
```

## Citation

[CITATION.cff](CITATION.cff)
