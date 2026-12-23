# independence-c1217-1-4

**Problem.** [P5064](https://theoremdb.org/statements/P5064)

**In short.** Independence number of C(1217; 1, 4)

**Answer.** 486.

**Earlier and related work.** Also covered by A. Laouar, I. Bouchemakh and É. Sopena, [arXiv:2102.04094](https://arxiv.org/abs/2102.04094).

## Main theorem

`Circulant1217.indepNum_eq` in [`Circulant1217.lean`](Circulant1217.lean)

```lean
theorem indepNum_eq : (G 1217).indepNum = 486
```

## Definitions used in the statement

From [`Circulant1217.lean`](Circulant1217.lean), line 27:

```lean
/-- Vertices of `ℤ/nℤ`, adjacent when they are distinct and differ by `±1` or `±4`. -/
def G (n : ℕ) : SimpleGraph (ZMod n) where
  Adj x y := x ≠ y ∧ (x - y = 1 ∨ x - y = -1 ∨ x - y = 4 ∨ x - y = -4)
  symm := ⟨by
    rintro x y ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    have e : y - x = -(x - y) := by ring
    rcases h with h | h | h | h <;> simp [e, h]⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Circulant1217
python3 scripts/check.py Circulant1217
```
