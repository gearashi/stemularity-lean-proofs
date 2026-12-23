# oeis-a057923

**Problem.** [OEIS A057923](https://oeis.org/A057923)

**In short.** Does the greedy bitwise-or sequence satisfy a(n+2) > a(n) for all n (R. Israel)?

**Answer.** Yes.

**Earlier and related work.** A solution was submitted before at [TheoremDB P12447](https://theoremdb.org/statements/P12447).

## Main theorem

`BitwiseOrGreedy.two_step_growth` in [`BitwiseOrGreedy.lean`](BitwiseOrGreedy.lean)

```lean
theorem two_step_growth {a b : ℕ → ℕ} (h : IsGreedyOr a b) (n : ℕ) : a (n + 2) > a n
```

## Definitions used in the statement

From [`BitwiseOrGreedy.lean`](BitwiseOrGreedy.lean), line 26:

```lean
/-- The definition of the two sequences, word for word: `b n` is the OR of the neighbours
`a (n-1)`, `a n` (for `n ≥ 1`), and for `n ≥ 2` the term `a n` is the least natural number `x`
such that choosing `a n = x` makes `b n = a (n-1) ||| x` larger than `b (n-1)`. -/
structure IsGreedyOr (a b : ℕ → ℕ) : Prop where
  a_zero : a 0 = 0
  a_one : a 1 = 2
  b_eq : ∀ n, 1 ≤ n → b n = a (n - 1) ||| a n
  greedy : ∀ n, 2 ≤ n → IsLeast {x : ℕ | b (n - 1) < a (n - 1) ||| x} (a n)
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build BitwiseOrGreedy
python3 scripts/check.py BitwiseOrGreedy
```
