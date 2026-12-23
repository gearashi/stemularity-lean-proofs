# affine-orbit-z4-5

**Problem.** [P3606](https://theoremdb.org/statements/P3606)

**In short.** Longest orbit of 0 under a unitriangular affine map on (Z/4Z)⁵

**Answer.** 16.

**Earlier and related work.** Answered before at TheoremDB.

## Main theorem

`P3606.p3606` in [`P3606.lean`](P3606.lean)

```lean
theorem p3606 :
    IsGreatest {n : ℕ | ∃ (A : Matrix (Fin 5) (Fin 5) (ZMod 4)) (b : V),
      IsUpperUnitriangular A ∧ (orbitZero (affineMap A b)).ncard = n} 16
```

## Definitions used in the statement

From [`P3606.lean`](P3606.lean), line 26:

```lean
/-- The space `(ℤ/4ℤ)^5`. -/
abbrev V := Fin 5 → ZMod 4
```

From [`P3606.lean`](P3606.lean), line 29:

```lean
/-- Upper triangular with every diagonal entry equal to `1`. -/
def IsUpperUnitriangular (A : Matrix (Fin 5) (Fin 5) (ZMod 4)) : Prop :=
  (∀ i j, j < i → A i j = 0) ∧ ∀ i, A i i = 1
```

From [`P3606.lean`](P3606.lean), line 37:

```lean
/-- The orbit of `0`: all points `f^n(0)`, `n ≥ 0`. -/
def orbitZero (f : V → V) : Set V := {x | ∃ n : ℕ, f^[n] 0 = x}
```

From [`P3606.lean`](P3606.lean), line 33:

```lean
/-- The affine map `x ↦ A x + b`. -/
def affineMap (A : Matrix (Fin 5) (Fin 5) (ZMod 4)) (b : V) : V → V :=
  fun x => A *ᵥ x + b
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build P3606
python3 scripts/check.py P3606
```
