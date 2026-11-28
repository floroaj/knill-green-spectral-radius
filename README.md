# A counterexample to Knill's Question 10.2 (B): the spectral radius of $g = L^{-1}$ need not be simple

Archived release v1.0.0: [DOI 10.5281/zenodo.24627006](https://doi.org/10.5281/zenodo.24627006).

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue)](lean/lean-toolchain)
[![Mathlib v4.36.0](https://img.shields.io/badge/Mathlib-v4.36.0-blue)](lean/lakefile.toml)
[![Axioms](https://img.shields.io/badge/Axioms-Standard%20Only-brightgreen)](lean/CheckAxioms.lean)

This repository answers, in the negative, the spectral-radius reading of **Question 10.2 (B)** of

> Oliver Knill, *Remarks about Connection and Dirac matrices*, [arXiv:2601.18071v2](https://arxiv.org/abs/2601.18071) (v2 of July 29, 2026), Sections 1.4 and 10.2:
> *"It looks as if $g^n = L^{-n}$ is conjugated to a matrix for which all entries are positive. **B) Does $g = L^{-1}$ always have a unique maximal eigenvalue?**"*

Here $L(x,y) = 1$ if $x \cap y \neq \emptyset$ and $0$ otherwise is the connection matrix of a finite abstract simplicial complex, and $g = L^{-1}$ is its Green's function matrix.

It contains the paper (LaTeX and PDF), a Lean 4 + Mathlib formalization of the main counterexample, an exact computer-algebra verifier, a Mathematica snippet in Knill's notation, and a statement file for `google-deepmind/formal-conjectures`.

---

## Results

Theorem numbers refer to [`paper/knill_q10_2b_note.pdf`](paper/knill_q10_2b_note.pdf).

1. **Explicit counterexample $G_{24}$ (Theorem 1.1).**
   Let $\Gamma_{24}$ be the connected graph on 9 vertices and 12 edges formed by three disjoint triangles $\{0,1,2\}$, $\{3,4,5\}$, $\{6,7,8\}$ joined cyclically by the three bridge edges $\{0,4\}$, $\{3,7\}$, $\{6,1\}$. Its Whitney (flag, clique) complex $G_{24}$ has $f$-vector $(9,12,3)$, $N = 24$ simplices, $\chi = 0$.
   - $L_{24}$ and $g_{24} = L_{24}^{-1}$ are symmetric, unimodular ($\det = +1$) and irreducible, and $\operatorname{Tr}(g_{24}) = -6$.
   - Over $\mathbb{Z}[x]$:
     $$\det(x I_{24} - L_{24}) = (x^2 - x - 1)^3\, Q_{\mathrm{triv}}(x)\, Q_{\mathrm{rot}}(x)^2,$$
     with $Q_{\mathrm{triv}}(x) = x^6 - 7x^5 - 5x^4 + 22x^3 + 15x^2 - x - 1$ and $Q_{\mathrm{rot}}(x) = Q_{\mathrm{triv}}(x) + 3x^3(2x+1)$.
   - The spectral radius $\rho(g_{24}) = \mu_* \approx 4.113986669453474 > \frac{41}{10}$ is attained only at the positive eigenvalue $+\mu_*$, with **exact multiplicity 2**. Every other eigenvalue satisfies $|\mu| < \frac{41}{10}$ (numerically $|\mu| \le 4.00808451$).
   - Hence for every $n \ge 1$ and every invertible $P$ (real or complex), $P^{-1} g_{24}^n P$ is neither entrywise positive nor irreducible nonnegative.

2. **Infinite family $G_{8k}$ (Theorem 1.2).**
   Joining $k \ge 3$ disjoint triangles cyclically by $k$ vertex-disjoint bridges gives a connected 2-dimensional Whitney complex $G_{8k}$ with $8k$ simplices ($G_{24} = G_{8\cdot 3}$) and Bloch polynomial $\det(x I_8 - L(\theta)) = (x^2 - x - 1)\bigl(Q_{\mathrm{triv}}(x) + 2(1-\cos\theta)\,x^3(2x+1)\bigr)$. For every **odd** $k \ge 3$, $\rho(g(G_{8k})) > 4$ is a strictly dominant positive eigenvalue of exact multiplicity 2. For every even $k \ge 4$ it is simple.

3. **Dimension one (Theorem 1.3).**
   For every connected 1-dimensional complex with at least one edge, $\rho(g) = \rho(L) > 1$ is simple and attained only at $-\rho(L)$, and $g^{2j}$ is similar to an entrywise positive matrix for all large $j$. So a counterexample needs dimension at least 2.

### Scope and prior work

- **What was known.** The reading "the largest *algebraic* eigenvalue of $g$ is simple" (R1) was refuted on odd cycles by J. J. Gebendorfer (manuscript of August 9, 2026, [formal-conjectures issue #7256](https://github.com/google-deepmind/formal-conjectures/issues/7256), with a Lean certificate for $C_3$ in pull request #7390). That work states explicitly that it does not refute the spectral-radius reading: on the cycle family the spectral-radius eigenvalue is simple.
- **What is new here.** The spectral-radius (Perron–Frobenius) reading R2 and the $g^n$-positivity remark are refuted, by $G_{24}$ and by $G_{8k}$ for odd $k$.
- **What remains open.** Whether $+\rho(g)$ and $-\rho(g)$ can both be eigenvalues of $g$ for a connected complex ("R3-weak"). $G_{24}$ does not decide this: $-\mu_*$ is not an eigenvalue of $g_{24}$.
- **Minimality is computational only.** A floating-point enumeration of all connected complexes of dimension $\ge 2$ with at most 24 simplices (425,252 complexes tested) finds no other complex whose two largest eigenvalue moduli coincide. This is not formalized and no theorem depends on it.

### What is verified in Lean, and what is not

| Statement | Lean 4 (kernel) | Paper proof | Script |
|---|---|---|---|
| $G_{24}$: complex, Whitney property, connectedness, $L g = I$, Green–Star formula, irreducibility | yes | yes | exact |
| $G_{24}$: characteristic polynomial, $\det L = 1$ | yes | yes | exact |
| $G_{24}$: $\rho(g)$ has multiplicity exactly 2, all other $\lvert\mu\rvert < 41/10$ | yes | yes | exact |
| $G_{24}$: no power $g^n$ is similar over $\mathbb{R}$ to an entrywise positive matrix | yes | yes | — |
| Same for complex $P$ and for irreducible nonnegative matrices | no | yes (Perron–Frobenius) | — |
| Theorem 1.2 for general $k$ | no | yes | exact Bloch identity; $k = 3,\dots,7$ numerically |
| Theorem 1.3 | no | yes | seven sample graphs numerically |
| Minimality of $G_{24}$ | no | — | floating-point enumeration |

---

## Repository structure

| Path | Description |
|---|---|
| `paper/knill_q10_2b_note.tex`, `.pdf` | The paper (8 pages). |
| `lean/` | Lean 4.36.0 + Mathlib v4.36.0 project `KnillCounterexample` (no `sorry`, no `native_decide`, standard axioms only). |
| `lean/KnillCounterexample/FormalConjectures.lean` | The three statements of the formal-conjectures draft, proved from the $G_{24}$ theorems. |
| `scripts/verify_knill_solution.py` | Exact SymPy verifier (Sturm root counts) plus 50-digit `mpmath` checks. |
| `scripts/minimality/` | Enumeration scripts and their logs for the minimality remark. |
| `scripts/check_formal_conjectures_parity.sh` | Checks that the draft statements equal the proved statements character by character. |
| `outreach/verify_knill_G24.wl` | Mathematica snippet in Knill's `Generate`/`Whitney`/`Connection` notation. |
| `formal_conjectures_draft/` | Standalone Lean statements in the format used by `google-deepmind/formal-conjectures`. |

---

## Verification

### 1. Lean 4 (kernel-checked)

```bash
cd lean
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

Every line printed by `CheckAxioms.lean` must list only `[propext, Classical.choice, Quot.sound]`. It covers `G24_card`, `G24_isSimplicialComplex`, `G24_isWhitneyComplex`, `graph24_connected`, `L24_mul_g24`, `g24_mul_L24`, `g24_eq_greenStar`, `g24_irreducible`, `charpoly_L24_Z`, `det_L24`, `g24_spectral_radius_mult_two`, `g24_R_eigenvalues₀_top_two`, `herm_dom_mult_ge_two_pow_not_similar_to_positive`, `g24_pow_not_similar_to_positive`, and the five bridge theorems of `FormalConjectures.lean`.

### 2. Exact Python verifier

```bash
python3 -m pip install sympy mpmath
python3 scripts/verify_knill_solution.py
```

### 3. Minimality enumeration (optional, about 30 seconds)

```bash
python3 -m pip install numpy networkx
cd scripts/minimality
python3 check_generator.py     # graph generator against OEIS A054924
python3 search_minN.py 24      # 425,252 complexes, one hit
python3 iso_check.py           # the hit is isomorphic to G_24
```

### 4. Mathematica (Knill's notation)

Paste `outreach/verify_knill_G24.wl` into Mathematica, or run `wolframscript -file outreach/verify_knill_G24.wl`.

### Building the PDF

```bash
cd paper
tectonic knill_q10_2b_note.tex        # or: latexmk -pdf knill_q10_2b_note.tex
```

---

## License

MIT License — see [LICENSE](LICENSE).
