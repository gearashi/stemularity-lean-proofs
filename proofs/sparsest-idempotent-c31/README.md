# sparsest-idempotent-c31

**Problem.** [P3620](https://theoremdb.org/statements/P3620)

**In short.** Least support of a primitive idempotent of F₂[C₃₁ × C₃₁]

**Answer.** 496.

**Earlier and related work.** Answered before at TheoremDB.

## Main theorem

`SparsestIdempotent.minimum_support` in [`SparsestIdempotent.lean`](SparsestIdempotent.lean)

```lean
theorem minimum_support :
    IsLeast {n : ℕ | ∃ e : MonoidAlgebra (ZMod 2)
        (Multiplicative (ZMod 31) × Multiplicative (ZMod 31)),
      IsPrimitiveIdempotent e ∧ e.coeff.support.card = n} 496
```

## Definitions used in the statement

From [`SparsestIdempotent.lean`](SparsestIdempotent.lean), line 23:

```lean
/-- A primitive idempotent: a nonzero idempotent that is not the sum of two nonzero
orthogonal idempotents. -/
structure IsPrimitiveIdempotent {R : Type*} [Ring R] (e : R) : Prop where
  ne_zero : e ≠ 0
  idem : IsIdempotentElem e
  indecomposable : ∀ f g : R, IsIdempotentElem f → IsIdempotentElem g →
    f * g = 0 → g * f = 0 → e = f + g → f = 0 ∨ g = 0
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build SparsestIdempotent
python3 scripts/check.py SparsestIdempotent
```
