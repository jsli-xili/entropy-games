# Entropy Games in Polynomial Time

This repository contains the preprint *Entropy Games in Polynomial Time* by Jiashuo Li (Zhengzhou University of Light Industry).

[Paper (PDF)](paper/Entropy-Games-in-Polynomial-Time.pdf) · [LaTeX source](paper/Entropy-Games-in-Polynomial-Time.tex)

Akian, Gaubert, Naepels and Terver ([MFCS 2023, p. 10:4](https://doi.org/10.4230/LIPIcs.MFCS.2023.10)) asked whether general entropy games can be solved in polynomial time. The paper gives an affirmative answer.

## Main results

For finite entropy games with binary-encoded positive rational weights on People's edges and no dead ends, the algorithm computes:

- optimal positional strategies for both players, simultaneously at every initial state;
- exact growth-rate values as real algebraic numbers;
- threshold decisions in deterministic polynomial bit time.

The proof uses a quantitative spectral comparison for discounted residuals and a single call to the maximum-norm contraction algorithm ([Fearnley, Theorem 4.1](https://arxiv.org/abs/2612.02217v1)). No restriction on the number of Despot states, rank or irreducibility is required.
