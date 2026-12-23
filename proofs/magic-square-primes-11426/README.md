# magic-square-primes-11426

**Problem.** [P11344](https://theoremdb.org/statements/P11344)

**In short.** Do the 100 consecutive primes from 797 to 1493 fill a 10 × 10 magic square?

**Answer.** Yes, with sum 11,426.

**Earlier and related work.** B. Yoo, [Zenodo](https://doi.org/10.5281/zenodo.22324922).

## Main theorem

`PrimeMagic11426.exists_magic_square` in [`PrimeMagic11426.lean`](PrimeMagic11426.lean)

```lean
theorem exists_magic_square :
    ∃ M : Matrix (Fin 10) (Fin 10) ℕ, UsesBlock M ∧ IsMagic M 11426
```

## Definitions used in the statement

From [`PrimeMagic11426.lean`](PrimeMagic11426.lean), line 32:

```lean
/-- The array `M` contains each of the primes `p_139, …, p_238` exactly once and nothing else. -/
def UsesBlock (M : Matrix (Fin 10) (Fin 10) ℕ) : Prop :=
  Set.BijOn (fun c : Fin 10 × Fin 10 => M c.1 c.2) Set.univ (p '' Set.Icc 139 238)
```

From [`PrimeMagic11426.lean`](PrimeMagic11426.lean), line 25:

```lean
/-- All rows, all columns and both main diagonals of the 10 × 10 array `M` have sum `S`. -/
structure IsMagic (M : Matrix (Fin 10) (Fin 10) ℕ) (S : ℕ) : Prop where
  row : ∀ i, ∑ j, M i j = S
  col : ∀ j, ∑ i, M i j = S
  diag : ∑ i, M i i = S
  antidiag : ∑ i, M i (Fin.rev i) = S
```

From [`PrimeMagic11426.lean`](PrimeMagic11426.lean), line 22:

```lean
/-- The `k`-th prime, counted from `p 1 = 2`. -/
noncomputable def p (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build PrimeMagic11426
python3 scripts/check.py PrimeMagic11426
```
