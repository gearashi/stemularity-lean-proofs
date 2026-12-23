# sub-gaussian-convex-order

**Problem.** One-dimensional sub-Gaussian comparison

**In short.** What is the least C for which a 1-sub-Gaussian variable is below √C times a Gaussian in convex order?

**Answer.** C = π/2.

**Earlier and related work.** Y. Zhang, [arXiv:2604.26819](https://arxiv.org/abs/2604.26819). Google DeepMind has a separate Lean proof in [formal-papers-2026](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2604.26819).

## Main theorem

`SubGaussianConvexOrder.sharp_constant` in [`SubGaussianConvexOrder/Main.lean`](SubGaussianConvexOrder/Main.lean)

```lean
theorem sharp_constant : IsLeast {C : ℝ | Admissible C} (π / 2)
```

## Definitions used in the statement

From [`SubGaussianConvexOrder/Main.lean`](SubGaussianConvexOrder/Main.lean), line 39:

```lean
/-- `C` is admissible if `E φ(X) ≤ E φ(√C G)` for every real random variable `X`, on any probability
space, with `E exp (l X) ≤ exp (l² / 2)` for all `l`, and for every convex `φ : ℝ → ℝ`. -/
def Admissible (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ),
    AEMeasurable X P → IsSubGaussian P X → ∀ φ : ℝ → ℝ, ConvexOn ℝ univ φ →
      extExp P (fun ω => φ (X ω)) ≤ extExp (gaussianReal 0 1) (fun x => φ (√C * x))
```

From [`SubGaussianConvexOrder/Main.lean`](SubGaussianConvexOrder/Main.lean), line 27:

```lean
/-- `E exp (l X) ≤ exp (l² / 2)` for every real `l`. The expectation is the Lebesgue integral with
values in `[0, ∞]`, so that no integrability has to be assumed. -/
def IsSubGaussian {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) : Prop :=
  ∀ l : ℝ, ∫⁻ ω, ENNReal.ofReal (exp (l * X ω)) ∂P ≤ ENNReal.ofReal (exp (l ^ 2 / 2))
```

From [`SubGaussianConvexOrder/Main.lean`](SubGaussianConvexOrder/Main.lean), line 33:

```lean
/-- The expectation of a real function with values in `[-∞, ∞]`: the integral of the positive part
minus the integral of the negative part. For convex functions of the variables considered here the
negative part always has a finite integral (`lintegral_neg_part_lt_top`). -/
def extExp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ) : EReal :=
  ((∫⁻ ω, ENNReal.ofReal (Y ω) ∂P : ENNReal) : EReal)
    - ((∫⁻ ω, ENNReal.ofReal (-Y ω) ∂P : ENNReal) : EReal)
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build SubGaussianConvexOrder
python3 scripts/check.py SubGaussianConvexOrder
```
