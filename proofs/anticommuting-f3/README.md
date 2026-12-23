# anticommuting-f3

**Problem.** [P3590](https://theoremdb.org/statements/P3590)

**In short.** Most pairwise anticommuting invertible symmetric 4 × 4 matrices over F₃

**Answer.** 3.

**Earlier and related work.** Answered before at TheoremDB.

## Main theorem

`AnticommutingF3.theoremdb_P3590` in [`AnticommutingF3.lean`](AnticommutingF3.lean)

```lean
theorem theoremdb_P3590 :
    IsGreatest {n : ℕ | ∃ F : Finset (Matrix (Fin 4) (Fin 4) (ZMod 3)), F.card = n ∧
      (∀ A ∈ F, Aᵀ = A ∧ IsUnit A) ∧ ∀ A ∈ F, ∀ B ∈ F, A ≠ B → A * B = -(B * A)} 3
```

The statement uses only Mathlib's own definitions.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build AnticommutingF3
python3 scripts/check.py AnticommutingF3
```
