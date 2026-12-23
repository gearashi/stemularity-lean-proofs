# arnold-1997-3

**Problem.** Arnold's Problems, 1997-3

**In short.** If dα = α ∧ β on the disk and α is non-zero on the boundary and zero along it, must dβ vanish somewhere (A. A. Agrachev, M. Ya. Zhitomirskii)?

**Answer.** No (an explicit pair on the disk).

**Earlier and related work.** We found no earlier answer in print.

## Main theorem

`Arnold1997_3.not_diskClaim` in [`Arnold1997.lean`](Arnold1997.lean)

```lean
theorem not_diskClaim (n : WithTop ℕ∞) : ¬ DiskClaim n
```

## Definitions used in the statement

From [`Arnold1997.lean`](Arnold1997.lean), line 42:

```lean
/-- The claim for the disk for forms of class `C^n` (`n = ∞`: smooth, `n = ⊤`: real-analytic),
main reading: `α ≠ 0` at every boundary point and `α` is zero on the vectors tangent to the
boundary. -/
def DiskClaim (n : WithTop ℕ∞) : Prop :=
  ∀ α β : OneForm, ContDiff ℝ n α → ContDiff ℝ n β →
    (∀ p ∈ circle, α p ≠ 0) → (∀ p ∈ circle, α p (tangent p) = 0) →
    (∀ p ∈ disk, ∀ u v, d α p u v = wedge α β p u v) →
    ∃ p ∈ disk, ∀ u v, d β p u v = 0
```

From [`Arnold1997.lean`](Arnold1997.lean), line 21:

```lean
/-- A differential 1-form on the plane. -/
abbrev OneForm := Plane → (Plane →L[ℝ] ℝ)
```

From [`Arnold1997.lean`](Arnold1997.lean), line 34:

```lean
/-- The unit circle, the boundary of the disk. -/
def circle : Set Plane := {p | p.1 ^ 2 + p.2 ^ 2 = 1}
```

From [`Arnold1997.lean`](Arnold1997.lean), line 37:

```lean
/-- The vector tangent to the circle at `p` (rotation of `p` by a quarter turn). -/
def tangent (p : Plane) : Plane := (-p.2, p.1)
```

From [`Arnold1997.lean`](Arnold1997.lean), line 31:

```lean
/-- The closed unit disk. -/
def disk : Set Plane := {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1}
```

From [`Arnold1997.lean`](Arnold1997.lean), line 24:

```lean
/-- The exterior derivative of a 1-form, evaluated on two constant vectors. -/
noncomputable def d (α : OneForm) (p u v : Plane) : ℝ :=
  fderiv ℝ α p u v - fderiv ℝ α p v u
```

From [`Arnold1997.lean`](Arnold1997.lean), line 28:

```lean
/-- The wedge product of two 1-forms, evaluated on two vectors. -/
def wedge (α β : OneForm) (p u v : Plane) : ℝ := α p u * β p v - α p v * β p u
```

From [`Arnold1997.lean`](Arnold1997.lean), line 18:

```lean
/-- The plane, with coordinates `p.1 = x` and `p.2 = y`. -/
abbrev Plane := ℝ × ℝ
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Arnold1997
python3 scripts/check.py Arnold1997
```
