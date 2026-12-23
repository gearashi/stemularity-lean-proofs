# discrete-markov-degree-12

**Problem.** [P3670](https://theoremdb.org/statements/P3670)

**In short.** Sharp bound for |p′(0)| of a degree-12 polynomial with |p(k/64)| ≤ 1 for all integers |k| ≤ 64

**Answer.** 7735969990516529/702570300807375.

**Earlier and related work.** Answered before at TheoremDB.

## Main theorem

`DiscreteMarkov069.isGreatest_M` in [`DiscreteMarkov069.lean`](DiscreteMarkov069.lean)

```lean
theorem isGreatest_M :
    IsGreatest {y : ℝ | ∃ p : ℝ[X], (p.natDegree ≤ 12 ∧
        ∀ k : ℤ, -64 ≤ k → k ≤ 64 → |p.eval ((k : ℝ) / 64)| ≤ 1) ∧ y = |p.derivative.eval 0|}
      (7735969990516529 / 702570300807375)
```

The statement uses only Mathlib's own definitions.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build DiscreteMarkov069
python3 scripts/check.py DiscreteMarkov069
```
