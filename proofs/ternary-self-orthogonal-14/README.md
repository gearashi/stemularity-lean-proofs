# ternary-self-orthogonal-14

**Problem.** [P3584](https://theoremdb.org/statements/P3584)

**In short.** Largest dimension of a ternary self-orthogonal code of length 14 and distance ≥ 9

**Answer.** 3.

**Earlier and related work.** Answered before at TheoremDB.

## Main theorem

`Ternary14.isGreatest_dimension` in [`Ternary14.lean`](Ternary14.lean)

```lean
theorem isGreatest_dimension :
    IsGreatest {k : ℕ | ∃ C : Submodule (ZMod 3) (Fin 14 → ZMod 3),
      finrank (ZMod 3) C = k ∧ SelfOrthogonal C ∧ MinDistGE C 9} 3
```

## Definitions used in the statement

From [`Ternary14.lean`](Ternary14.lean), line 51:

```lean
/-- A code is self-orthogonal when it is contained in its orthogonal complement. -/
def SelfOrthogonal {n : ℕ} (C : Code n) : Prop := C ≤ dual C
```

From [`Ternary14.lean`](Ternary14.lean), line 54:

```lean
/-- Any two different codewords differ in at least `d` coordinates. -/
def MinDistGE {n : ℕ} (C : Code n) (d : ℕ) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y
```

From [`Ternary14.lean`](Ternary14.lean), line 37:

```lean
/-- A ternary linear code of length `n`: a subspace of `F_3^n`. -/
abbrev Code (n : ℕ) := Submodule (ZMod 3) (Fin n → ZMod 3)
```

From [`Ternary14.lean`](Ternary14.lean), line 40:

```lean
/-- The orthogonal complement of a code for the standard dot product. -/
def dual {n : ℕ} (C : Code n) : Code n where
  carrier := {y | ∀ x ∈ C, x ⬝ᵥ y = 0}
  zero_mem' := by intro x _; simp
  add_mem' := by
    intro a b ha hb x hx
    rw [dotProduct_add, ha x hx, hb x hx, add_zero]
  smul_mem' := by
    intro c a ha x hx
    rw [dotProduct_smul, ha x hx, smul_zero]
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Ternary14
python3 scripts/check.py Ternary14
```
