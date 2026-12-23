# three-point-quadrature

**Problem.** [P2518](https://theoremdb.org/statements/P2518)

**In short.** Best symmetric equal-weight 3-point rule for a bounded second derivative

**Answer.** a = (8√14 − 29)/6.

**Earlier and related work.** Answered before at TheoremDB.

## Main theorem

`ThreePointQuadrature.theoremdb_P2518` in [`ThreePointQuadrature.lean`](ThreePointQuadrature.lean)

```lean
theorem theoremdb_P2518 :
    aStar ∈ Icc (0:ℝ) (1/2) ∧ C aStar = CStar ∧
    (∀ a ∈ Icc (0:ℝ) (1/2), IsGreatest (errors (Q a)) (C a)) ∧
    (∀ a ∈ Icc (0:ℝ) (1/2), CStar ≤ C a ∧ (C a = CStar → a = aStar))
```

## Definitions used in the statement

From [`ThreePointQuadrature.lean`](ThreePointQuadrature.lean), line 662:

```lean
/-- The optimal outer node. -/
def aStar : ℝ := (8 * √14 - 29)/6
```

From [`ThreePointQuadrature.lean`](ThreePointQuadrature.lean), line 594:

```lean
/-- The sharp constant of the equal-weight rule with outer node `a`. -/
def C (a : ℝ) : ℝ := sSup (errors (Q a))
```

From [`ThreePointQuadrature.lean`](ThreePointQuadrature.lean), line 665:

```lean
/-- The optimal sharp constant. -/
def CStar : ℝ := (3355 - 896 * √14)/648
```

From [`ThreePointQuadrature.lean`](ThreePointQuadrature.lean), line 420:

```lean
/-- The set of absolute errors over the class. -/
def errors (R : (ℝ → ℝ) → ℝ) : Set ℝ :=
  (fun f : ℝ → ℝ => |(∫ x in (0:ℝ)..1, f x) - R f|) '' UnitClass
```

From [`ThreePointQuadrature.lean`](ThreePointQuadrature.lean), line 417:

```lean
/-- The equal-weight rule of TheoremDB problem P2518. -/
def Q (a : ℝ) (f : ℝ → ℝ) : ℝ := (f a + f (1/2) + f (1 - a)) / 3
```

From [`ThreePointQuadrature.lean`](ThreePointQuadrature.lean), line 37:

```lean
/-- The unit ball `‖f''‖_∞ ≤ 1` of `W^{2,∞}(0,1)`. -/
def UnitClass : Set (ℝ → ℝ) :=
  {f | ContinuousOn f (Icc 0 1) ∧ ∃ g : ℝ → ℝ,
    AEStronglyMeasurable g (volume.restrict (Ioo 0 1)) ∧
    (∀ᵐ x ∂(volume.restrict (Ioo (0:ℝ) 1)), |g x| ≤ 1) ∧ HasWeakSecondDeriv f g}
```

From [`ThreePointQuadrature.lean`](ThreePointQuadrature.lean), line 32:

```lean
/-- `g` is a second weak derivative of `f` on `(0,1)`. -/
def HasWeakSecondDeriv (f g : ℝ → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, IsTest φ →
    ∫ x in (0:ℝ)..1, f x * deriv (deriv φ) x = ∫ x in (0:ℝ)..1, g x * φ x
```

From [`ThreePointQuadrature.lean`](ThreePointQuadrature.lean), line 28:

```lean
/-- Smooth test functions with compact support inside the open interval `(0,1)`. -/
def IsTest (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ioo 0 1
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build ThreePointQuadrature
python3 scripts/check.py ThreePointQuadrature
```
