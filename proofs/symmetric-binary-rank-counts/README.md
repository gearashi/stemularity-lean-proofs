# symmetric-binary-rank-counts

**Problem.** [P2598](https://theoremdb.org/statements/P2598)

**In short.** Are the numbers of symmetric n × n matrices over GF(2) of each rank log-concave for n ≤ 50?

**Answer.** Yes, for every n.

**Earlier and related work.** Answered before at TheoremDB.

## Main theorem

`SymmetricRank.theoremDB_P2598` in [`SymmetricRankLogConcave.lean`](SymmetricRankLogConcave.lean)

```lean
theorem theoremDB_P2598 (n : ℕ) (_ : 1 ≤ n) (_ : n ≤ 50) (r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n - 1) :
    Nat.card {M : Matrix (Fin n) (Fin n) (ZMod 2) // M.IsSymm ∧ M.rank = r - 1}
      * Nat.card {M : Matrix (Fin n) (Fin n) (ZMod 2) // M.IsSymm ∧ M.rank = r + 1}
      < Nat.card {M : Matrix (Fin n) (Fin n) (ZMod 2) // M.IsSymm ∧ M.rank = r} ^ 2
```

The statement uses only Mathlib's own definitions.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build SymmetricRankLogConcave
python3 scripts/check.py SymmetricRankLogConcave
```
