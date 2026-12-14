# Equality intervals in greedy sum avoidance

This Lean 4.29.0 project proves Hoàng Xuân Thanh's [Conjecture 2.18, page 32](https://doi.org/10.5281/zenodo.25204338), the threshold theorem from the accompanying note, and the long-run formula for [OEIS A394676](https://oeis.org/A394676). The only library import outside this project is `Std`, bundled with Lean.

## Reproduce the check

Use Lean 4.29.0 with Lake. The `lean-toolchain` file pins that version for elan. From this directory, run

```sh
sh verify.sh
```

The script checks the source for common proof bypasses, builds the modules, prints the main theorem types and their transitive axiom dependencies, and runs Lean's kernel replay tool on all seven project modules. The equivalent Lean commands are

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --verbose Greedy
```

For a replay that also includes the imported library in a fresh environment, run

```sh
lake env leanchecker --verbose --fresh Greedy
```

No mathematical data files, Python computations, Mathlib installation, or downloaded proof caches are needed. The separate single-file version can be checked with `lean -DwarningAsError=true EqualityIntervals.lean` under the same Lean version.

## What is being checked

Scan the positive integers and retain each number unless it is a sum of m consecutive earlier retained terms. The internal sequence starts with `a 0 = 1`. Thus mathematical position n has Lean index n − 1. All interval endpoints below use the paper's one-based positions.

The entry point [Greedy.lean](Greedy.lean) contains the main statements. The namespace is `Greedy`.

| Declaration | Meaning |
|---|---|
| `greedy_exists_unique` | Exactly one sequence satisfies the least-allowed-number rule for every m ≥ 3. |
| `thanh_conjecture` | For any such sequence, the ordinary sum of m terms starting at position n equals (m+1)n exactly on the conjectured intervals. |
| `conjecture_2_18` | The same equivalence for the constructed sequence, with just m ≥ 3 and n ≥ 1 as assumptions. |
| `equality_runs`, `thanh_length` | These are all maximal equality runs. Each has length m^(2j+1). |
| `sum_bounds`, `all_thresholds`, `offset_step` | For T = m(m−1)/2, the excess lies between 0 and T−1. At every integer threshold s between 1 and T−1, the j-th pair has (T−s)m^(2j) zeros followed by sm^(2j+1) ones. |
| `term_bound`, `long_runs`, `offset_closed` | The retained terms obey the upper bound. All maximal runs of at least m hits have the stated starts and lengths. |
| `a394676_runs`, `corrected_run` | At m = 4, the maximal runs of at least four hits have lengths 16^j+3. Positions 358 through 616 attain the bound, and both 357 and 617 fail. |

For the equality intervals, [Intervals.lean](Greedy/Intervals.lean) defines the endpoints by the recurrences

    L(0) = T                 R(0) = T + m − 1
    L(j+1) = m² L(j) − T     R(j+1) = m² R(j) + T + m − 1

The `Maximal` predicate checks a positive length, every position in the run, and both neighboring positions when present. Its argument `first` is zero-based, so the corresponding inclusive positions are `first + 1` and `first + len`.

## How the proof fits together

1. [Base](Greedy/Base.lean) defines windows, the greedy rule, and the predicates used by the proofs. An integer is forbidden at index i only when its entire window has been retained by then.
2. [Construction](Greedy/Construction.lean) builds the sequence recursively. It proves that the next candidate need only be tested against the first sum that has not been skipped. It derives all skip-count and spacing properties.
3. [Uniqueness](Greedy/Uniqueness.lean) proves that any two sequences satisfying the rule agree on every prefix.
4. [Threshold](Greedy/Threshold.lean) uses the location of a skip to bound the sum of m skip counts. One comparison determines a full block of m comparisons at the complementary threshold.
5. [Intervals](Greedy/Intervals.lean) applies that comparison twice and proves both directions of each interval formula.
6. [Runs](Greedy/Runs.lean) transfers maximal runs from sums to individual terms.
7. [Greedy](Greedy.lean) combines the intermediate results, deriving every extra hypothesis from the construction or the greedy rule.

The recursive sequence is designed for reasoning. The proof of the corrected example uses the theorem, so it does not need to evaluate hundreds of recursive terms.

## Scope and trust

The axiom report for the main statements uses only Lean's standard `propext`, `Classical.choice`, and `Quot.sound`, with some theorems using a subset. There are no unfinished proofs or project-specific axioms. Kernel replay uses Lean's own checker. Matching the definitions to the source and establishing publication priority are separate human-review questions.
