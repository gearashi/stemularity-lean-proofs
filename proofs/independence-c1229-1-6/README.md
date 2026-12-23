# independence-c1229-1-6

**Problem.** [P5068](https://theoremdb.org/statements/P5068)

**In short.** Independence number of the circulant graph C(1229; 1, 6)

**Answer.** 526.

**Earlier and related work.** Also covered by A. Laouar, I. Bouchemakh and É. Sopena, [arXiv:2102.04094](https://arxiv.org/abs/2102.04094).

## Main theorem

`Circulant1229.indepNum_eq` in [`Circulant1229.lean`](Circulant1229.lean)

```lean
theorem indepNum_eq : (G 1229).indepNum = 526
```

## Definitions used in the statement

From [`Circulant1229.lean`](Circulant1229.lean), line 21:

```lean
/-- The graph of the question: vertices `ZMod n`, and `x`, `y` adjacent exactly when they are
distinct and their difference is `±1` or `±6`. For `n = 1229` the word "distinct" is automatic,
see `adj_iff`. -/
def G (n : ℕ) : SimpleGraph (ZMod n) where
  Adj x y := x ≠ y ∧ (x - y = 1 ∨ x - y = -1 ∨ x - y = 6 ∨ x - y = -6)
  symm := ⟨by
    rintro x y ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    have e : y - x = -(x - y) := by ring
    rw [e]
    rcases h with h | h | h | h <;> simp [h]⟩
  loopless := ⟨fun x h => h.1 rfl⟩
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Circulant1229
python3 scripts/check.py Circulant1229
```
