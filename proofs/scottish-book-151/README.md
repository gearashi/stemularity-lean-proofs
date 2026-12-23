# scottish-book-151

**Problem.** Scottish Book, Problem 151

**In short.** Is there a non-zero harmonic function on a region containing a cube that vanishes on all its edges (R. Wavre)?

**Answer.** Yes, a polynomial.

**Earlier and related work.** I. Vasilyev, [arXiv:2506.24116](https://arxiv.org/abs/2506.24116).

## Main theorem

`Wavre.scottish_book_151` in [`ScottishBook151.lean`](ScottishBook151.lean)

```lean
theorem scottish_book_151 (r : ℝ) (hr : 0 < r) :
    ∃ (Ω : Set E3) (h : E3 → ℝ), IsOpen Ω ∧ IsConnected Ω ∧ cube c b r ⊆ interior Ω ∧
      HarmonicOnNhd h Ω ∧ (∀ p ∈ edges c b r, h p = 0) ∧ ∃ p ∈ interior (cube c b r), h p ≠ 0
```

## Definitions used in the statement

From [`ScottishBook151.lean`](ScottishBook151.lean), line 23:

```lean
/-- Three-dimensional Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)
```

From [`ScottishBook151.lean`](ScottishBook151.lean), line 26:

```lean
/-- The solid closed cube with centre `c`, axes the orthonormal basis `b`, and side `2 * r`. -/
def cube (c : E3) (b : OrthonormalBasis (Fin 3) ℝ E3) (r : ℝ) : Set E3 :=
  {p | ∀ i, |⟪b i, p - c⟫| ≤ r}
```

From [`ScottishBook151.lean`](ScottishBook151.lean), line 31:

```lean
/-- The union of the twelve edges of the cube: the points of the cube lying on two faces with
different directions. -/
def edges (c : E3) (b : OrthonormalBasis (Fin 3) ℝ E3) (r : ℝ) : Set E3 :=
  {p | p ∈ cube c b r ∧ ∃ i j, i ≠ j ∧ |⟪b i, p - c⟫| = r ∧ |⟪b j, p - c⟫| = r}
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build ScottishBook151
python3 scripts/check.py ScottishBook151
```
