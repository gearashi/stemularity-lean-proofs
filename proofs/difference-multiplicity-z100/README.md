# difference-multiplicity-z100

**Problem.** [P2624](https://theoremdb.org/statements/P2624)

**In short.** Is there a 14-element set in Z/100Z in which every non-zero difference occurs at most twice?

**Answer.** No; the largest has 13 elements.

**Earlier and related work.** Answered before at TheoremDB.

## Main theorems

`Z100.theoremDB_P2624` in [`Z100/Main.lean`](Z100/Main.lean)

```lean
theorem theoremDB_P2624 :
    ¬ ∃ A : Finset (ZMod 100), A.card = 14 ∧
      ∀ t : ZMod 100, t ≠ 0 → ((A ×ˢ A).filter fun p => p.1 ≠ p.2 ∧ p.1 - p.2 = t).card ≤ 2
```

`Z100.maximum_is_13` in [`Z100/Main.lean`](Z100/Main.lean)

```lean
theorem maximum_is_13 :
    IsGreatest {n : ℕ | ∃ A : Finset (ZMod 100), A.card = n ∧
      ∀ t : ZMod 100, t ≠ 0 → ((A ×ˢ A).filter fun p => p.1 ≠ p.2 ∧ p.1 - p.2 = t).card ≤ 2} 13
```

The statement uses only Mathlib's own definitions.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Z100
python3 scripts/check.py Z100
```
