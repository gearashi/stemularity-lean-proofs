# no-adjacent-consecutive

**Problem.** [P2536](https://theoremdb.org/statements/P2536)

**In short.** Does the chance that a random permutation has no neighbouring consecutive values grow with n?

**Answer.** Yes, for every n ≥ 4.

**Earlier and related work.** Answered before at TheoremDB.

## Main theorem

`NoAdjacentConsecutive.theoremDB_P2536` in [`NoAdjacentConsecutive.lean`](NoAdjacentConsecutive.lean)

```lean
theorem theoremDB_P2536 : ∀ n : ℕ, 4 ≤ n → p n < p (n + 1)
```

## Definitions used in the statement

From [`NoAdjacentConsecutive.lean`](NoAdjacentConsecutive.lean), line 680:

```lean
/-- The probability that a uniformly random permutation of `{1, ..., n}` is admissible. -/
noncomputable def p (n : ℕ) : ℝ :=
  (MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Perm (Finset.Icc 1 n)))
    {π | Admissible π}).toReal
```

From [`NoAdjacentConsecutive.lean`](NoAdjacentConsecutive.lean), line 671:

```lean
/-- `|π (i+1) - π i| ≠ 1` for all neighbouring positions `i`, `i + 1` of a permutation `π`
of `{1, ..., n}`. -/
def Admissible {n : ℕ} (π : Perm (Finset.Icc 1 n)) : Prop :=
  ∀ (i : ℕ) (h1 : 1 ≤ i) (h2 : i + 1 ≤ n),
    |((π ⟨i + 1, Finset.mem_Icc.2 ⟨by omega, h2⟩⟩ : ℕ) : ℤ) -
      ((π ⟨i, Finset.mem_Icc.2 ⟨h1, by omega⟩⟩ : ℕ) : ℤ)| ≠ 1
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build NoAdjacentConsecutive
python3 scripts/check.py NoAdjacentConsecutive
```
