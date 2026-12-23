# toeplitz-determinant-20

**Problem.** [P2440](https://theoremdb.org/statements/P2440)

**In short.** Largest |det| of a zero-diagonal symmetric 0-1 Toeplitz matrix of order 20

**Answer.** 23,003,136, reached once.

**Earlier and related work.** Answered before at TheoremDB.

## Main theorems

`Toeplitz20.max_abs_det` in [`Toeplitz20/Main.lean`](Toeplitz20/Main.lean)

```lean
theorem max_abs_det : IsGreatest ((fun T => |T.det|) '' Family ℤ) 23003136
```

`Toeplitz20.unique_maximizer` in [`Toeplitz20/Main.lean`](Toeplitz20/Main.lean)

```lean
theorem unique_maximizer : ∃! T : Matrix (Fin 20) (Fin 20) ℤ, T ∈ Family ℤ ∧ |T.det| = 23003136
```

## Definitions used in the statement

From [`Toeplitz20/Main.lean`](Toeplitz20/Main.lean), line 32:

```lean
/-- The `20 × 20` symmetric Toeplitz matrices with zero diagonal and all entries in `{0, 1}`. -/
def Family (R : Type*) [CommRing R] : Set (Matrix (Fin 20) (Fin 20) R) :=
  {T | T.IsSymm ∧ IsToeplitz T ∧ (∀ i, T i i = 0) ∧ ∀ i j, T i j = 0 ∨ T i j = 1}
```

From [`Toeplitz20/Defs.lean`](Toeplitz20/Defs.lean), line 33:

```lean
/-- Elements of an exterior algebra: `z` is zero, `l p n` is the scalar `p - n`,
`b x y` is `x + e ∧ y` for the first generator `e`. -/
inductive T where
  | z : T
  | l (p n : Nat) : T
  | b (x y : T) : T
```

From [`Toeplitz20/Main.lean`](Toeplitz20/Main.lean), line 28:

```lean
/-- `T` is a Toeplitz matrix: the entry depends only on the difference of the indices. -/
def IsToeplitz {R : Type*} {n : ℕ} (T : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j k l : Fin n, (i : ℤ) - (j : ℤ) = (k : ℤ) - (l : ℤ) → T i j = T k l
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Toeplitz20
python3 scripts/check.py Toeplitz20
```
