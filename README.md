# Generic Complex CP Rank of $4 \times m \times m$ Tensors in Lean 4

## Overview & Original Problem
This repository formalizes the theorem that for all $m \ge 3$, the **generic complex CP rank** of a $4 \times m \times m$ tensor is
$$\operatorname{grank}(4, m, m) = \left\lceil \frac{4m^2}{2m + 2} \right\rceil = 2m - 1$$
(Abo–Ottaviani–Peterson 2009; Friedland 2012, arXiv:0805.3777 eq. (5.7)).

## Formalized Statement
Adapted verbatim from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/da9f6a1dcda4660d6cc8ef39a3e896ea1f84fd6b/FormalConjectures/Arxiv/0805.3777/TensorRank.lean) (commit `da9f6a1dcda4660d6cc8ef39a3e896ea1f84fd6b`), with the namespace canonicalized from `Arxiv.«0805.3777»` to `Arxiv.Arxiv0805_3777` for `leanexport` / Palomar Comparator compatibility:
- `Arxiv.Arxiv0805_3777.isGenericRank_four`
- Shared definition: `Arxiv.Arxiv0805_3777.IsGenericRank`

- **Scope**: Complete proof (**0 `sorry` in `Solution.lean`**; `Challenge.lean` intentionally retains the `sorry` placeholder for comparator statement verification).
- **Conditionality**: Unconditional, using only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Proof Strategy
1. **Lower bound ($\ge 2m - 1$ on a dense open set $U_1$)**: Since $(2m - 2)(3 + (m - 1) + m) = 4m^2 - 4 < 4m^2$, box-degree polynomial non-dominance across normalized affine charts yields a dense open set of tensors with CP rank $> 2m - 2$.
2. **Upper bound ($\le 2m - 1$ on a dense open set $U_2$)**: By the inverse function theorem + Chevalley constructibility + Hilbert's Nullstellensatz, it suffices to exhibit an explicit rank-$(2m - 1)$ base point `fourBase m` whose Terracini Jacobian is surjective:
   - Group 1 ($k \in \{0, \dots, m - 1\}$): $a_k = (1, k, k^2, k^3)$, $b_k = e_k$, $c_k = e_k$.
   - Group 2 ($l \in \{0, \dots, m - 2\}$): $a'_l = (1, m + l, (m + l)^2, (m + l)^3)$, $b'_l = e_l + e_{m - 1}$, $c'_l = e_{l + 1} + e_0$.
   Viewing each slice-4-vector $c(\cdot, i, j)$ as a degree-$\le 3$ polynomial $P_{i, j}(t)$, orthogonality forces all entries to vanish via a 4-step four-root domino argument: corner $(m - 1, 0)$ (roots $\{0, m - 1, m, 2m - 2\}$) $\to$ column $0$ $\to$ row $m - 1$ $\to$ all remaining $(i, j)$.

## Reproduction
- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

```bash
lake build Challenge Solution
```

## Attribution & AI Disclosure
Hong Haomiao (@dumbjack) directed the project, established the research selection criteria and maintains the repository. Gemini Neon generated and refined the Lean formalization. The proof was mechanically checked using Lean 4 and Mathlib. No independent human review of the mathematical proof is claimed.

## License
Apache-2.0 (see `LICENSE`).
