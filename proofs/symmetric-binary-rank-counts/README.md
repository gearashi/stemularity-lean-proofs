# symmetric-binary-rank-counts

**Problem.** [P2598](https://theoremdb.org/statements/P2598)

**In short.** Are the numbers of symmetric n × n matrices over GF(2) of each rank log-concave for n ≤ 50?

**Answer.** Yes, for every n.

**Earlier and related work.** Answered before at TheoremDB.

## Main theorems

`SymmetricRank.theoremDB_P2598` in [`SymmetricRankLogConcave.lean`](SymmetricRankLogConcave.lean)

```lean
theorem theoremDB_P2598 (n : ℕ) (_ : 1 ≤ n) (_ : n ≤ 50) (r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n - 1) :
    Nat.card {M : Matrix (Fin n) (Fin n) (ZMod 2) // M.IsSymm ∧ M.rank = r - 1}
      * Nat.card {M : Matrix (Fin n) (Fin n) (ZMod 2) // M.IsSymm ∧ M.rank = r + 1}
      < Nat.card {M : Matrix (Fin n) (Fin n) (ZMod 2) // M.IsSymm ∧ M.rank = r} ^ 2
```

`SymmetricRank.symmetric_binary_strict_logConcave` in [`SymmetricRankLogConcave.lean`](SymmetricRankLogConcave.lean)

```lean
theorem symmetric_binary_strict_logConcave (n r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n) :
    rankCount (ZMod 2) n (r - 1) * rankCount (ZMod 2) n (r + 1) < rankCount (ZMod 2) n r ^ 2
```

## Definitions used in the statement

From [`SymmetricRankLogConcave.lean`](SymmetricRankLogConcave.lean), line 30:

```lean
/-- The number of symmetric `n × n` matrices over `K` of rank `r`. -/
noncomputable def rankCount (K : Type*) [Field K] (n r : ℕ) : ℕ :=
  Nat.card {M : Matrix (Fin n) (Fin n) K // M.IsSymm ∧ M.rank = r}
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build SymmetricRankLogConcave
python3 scripts/check.py SymmetricRankLogConcave
```
