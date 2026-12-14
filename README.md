# Equality intervals for greedy sequences avoiding consecutive sums

[Read the paper](paper/EqualityIntervals.pdf) · [LaTeX source](paper/EqualityIntervals.tex) · [Single-file Lean proof](EqualityIntervals.lean) · [Verification log](lean/verification.txt)

**Research preprint · 14 December 2026 · Lean 4.29.0**

Scan the positive integers in order. Keep a number unless it is the sum of $m$ consecutive numbers already kept. Write $a_n$ for the $n$th retained term and $b_n$ for the sum of $m$ terms starting at $a_n$.

When $m=4$, the first four equalities $b_n=5n$ occur at positions 6 through 9. The next run begins at 90 and lasts 64 positions. The run after that starts at 1,434 and lasts 1,024 positions. Why do the lengths grow by a factor of 16?

## The result

For every integer $m$ at least 3, Theorem 1 proves Hoàng Xuân Thanh's [Conjecture 2.18, page 32](https://doi.org/10.5281/zenodo.25204338), also stated as [Conjecture 4.9 in Part II](https://doi.org/10.5281/zenodo.25130320). Put $T=m(m-1)/2$ and $D=T+m-1$. The maximal intervals $[L_j,R_j]$ of equality $b_n=(m+1)n$ have endpoints

$$
L_0=T, \qquad L_{j+1}=m^2 L_j-T,
$$

$$
R_0=D, \qquad R_{j+1}=m^2 R_j+D.
$$

Every interval has length $m^{2j+1}$. Both endpoints count, and positions start at 1.

Theorem 2 gives the pattern at every integer threshold $1 \le s < T$. Mark the positions where $b_n-(m+1)n < s$ with a one and all other positions with a zero. Pair $j$, starting with $j=0$, consists of $(T-s)m^{2j}$ zeros followed by $sm^{2j+1}$ ones. Lemma 3 on page 2 explains why applying the same comparison twice multiplies both lengths by $m^2$.

Corollary 4 gives the long runs of equality in the upper bound for individual retained terms. For [OEIS A394676](https://oeis.org/A394676), the third such run is 358 through 616, inclusive. Thanh's [version 2 software](https://doi.org/10.5281/zenodo.22674326) already uses the corrected endpoints.

## Check the proof

Use Lean 4.29.0 from the repository root. Only the standard library is required.

```sh
lean -DwarningAsError=true EqualityIntervals.lean
```

For the [modular project](lean/README.md), the following commands build all seven modules, report the axioms used by the main theorems and replay the declarations in Lean's kernel.

```sh
cd lean
sh verify.sh
lake env leanchecker --verbose --fresh Greedy
cd ..
```

The [main statements](lean/Greedy.lean) are in the `Greedy` namespace. Paper position $n$ corresponds to internal Lean index $n-1$.

| Paper | Lean declarations |
| --- | --- |
| Greedy rule | `greedy_exists_unique` |
| Theorem 1 | `thanh_conjecture`, `conjecture_2_18`, `equality_runs`, `thanh_length` |
| Theorem 2 | `sum_bounds`, `all_thresholds`, `offset_step` |
| Lemma 3 | `Laws.threshold`, `Threshold.at_index` |
| Corollary 4 | `term_bound`, `long_runs`, `offset_closed` |
| Four-term example | `a394676_runs`, `corrected_run` |

## Reproduce the numerical checks and the paper

Run the [Python script](checks/verify_intervals.py) with Python 3.9 or later. The first command checks the four-term example. The second reproduces the [full numerical results](checks/numerical-checks.txt) for every $m$ from 3 through 30. The proofs do not depend on these computations.

```sh
python3 checks/verify_intervals.py 4 1000
python3 checks/verify_intervals.py
```

The paper is a standalone pdfLaTeX file with an embedded bibliography.

```sh
cd paper
pdflatex -no-shell-escape -halt-on-error EqualityIntervals.tex
pdflatex -no-shell-escape -halt-on-error EqualityIntervals.tex
```

## Disclosure

A human initiator requested the investigation, independent checks and formal verification. OpenAI Codex (model identified by the initiator as GPT 6.3 Astra) selected the problem, developed the proofs, wrote the programs and Lean files, and drafted this article. This article has not undergone external peer review. No claim of priority is made.
