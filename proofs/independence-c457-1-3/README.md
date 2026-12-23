# independence-c457-1-3

**Problem.** [P4510](https://theoremdb.org/statements/P4510)

**In short.** Independence number of C(457; 1, 3)

**Answer.** 227.

**Earlier and related work.** Also covered by A. Laouar, I. Bouchemakh and É. Sopena, [arXiv:2102.04094](https://arxiv.org/abs/2102.04094).

## Main theorem

`Circulant457.indepNum_C457` in [`Circulant457.lean`](Circulant457.lean)

```lean
theorem indepNum_C457 : (C13 457).indepNum = 227
```

## Definitions used in the statement

From [`Circulant457.lean`](Circulant457.lean), line 20:

```lean
/-- The graph on `ℤ/nℤ` in which two distinct vertices are adjacent exactly when their difference
is congruent to `±1` or `±3`. -/
def C13 (n : ℕ) : SimpleGraph (ZMod n) where
  Adj u v := u ≠ v ∧ (u - v = 1 ∨ u - v = -1 ∨ u - v = 3 ∨ u - v = -3)
  symm := ⟨by
    rintro u v ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rw [← neg_sub u v]
    rcases h with h | h | h | h <;> simp [h]⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Circulant457
python3 scripts/check.py Circulant457
```
