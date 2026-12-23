# five-distance-grid-10

**Problem.** [P3646](https://theoremdb.org/statements/P3646)

**In short.** Largest subset of the 10 × 10 grid with at most five distances

**Answer.** 9 points.

**Earlier and related work.** Answered before at TheoremDB.

## Main theorem

`FiveDist.largest_five_distance_subset` in [`FiveDist/Main.lean`](FiveDist/Main.lean)

```lean
theorem largest_five_distance_subset :
    IsGreatest {m : ℕ | ∃ A : Finset Plane, ↑A ⊆ grid ∧ (distances A).encard ≤ 5 ∧ A.card = m} 9
```

## Definitions used in the statement

From [`FiveDist/Main.lean`](FiveDist/Main.lean), line 151:

```lean
/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)
```

From [`FiveDist/Main.lean`](FiveDist/Main.lean), line 154:

```lean
/-- The grid `{0, ..., 9}²` in the plane. -/
def grid : Set Plane := {p | ∀ i, ∃ n : ℕ, n ≤ 9 ∧ p i = n}
```

From [`FiveDist/Main.lean`](FiveDist/Main.lean), line 157:

```lean
/-- The distances between distinct points of `A`. -/
def distances (A : Finset Plane) : Set ℝ := {d | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q}
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build FiveDist
python3 scripts/check.py FiveDist
```
