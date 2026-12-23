# zero-sum-free-sphere-f7

**Problem.** [P2628](https://theoremdb.org/statements/P2628)

**In short.** Largest zero-sum-free subset of the unit sphere over F₇

**Answer.** 13 points.

**Earlier and related work.** Answered before at TheoremDB.

## Main theorem

`Sphere7.max_zeroSumFree_sphere` in [`Sphere7/Main.lean`](Sphere7/Main.lean)

```lean
theorem max_zeroSumFree_sphere :
    IsGreatest {n | ∃ A ⊆ Sphere, ZeroSumFree A ∧ A.card = n} 13
```

## Definitions used in the statement

From [`Sphere7/Basic.lean`](Sphere7/Basic.lean), line 10:

```lean
/-- The unit sphere `x² + y² + z² = 1` in `F_7³`. -/
def Sphere : Finset (Fin 3 → ZMod 7) :=
  Finset.univ.filter fun v => v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1
```

From [`Sphere7/Basic.lean`](Sphere7/Basic.lean), line 14:

```lean
/-- No nonempty subset of `A` has vector sum zero. -/
def ZeroSumFree (A : Finset (Fin 3 → ZMod 7)) : Prop :=
  ∀ B ⊆ A, B.Nonempty → ∑ v ∈ B, v ≠ 0
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Sphere7
python3 scripts/check.py Sphere7
```
