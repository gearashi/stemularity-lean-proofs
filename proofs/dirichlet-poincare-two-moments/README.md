# dirichlet-poincare-two-moments

**Problem.** [P2516](https://theoremdb.org/statements/P2516)

**In short.** Sharp Dirichlet–Poincaré constant on [0,1] with zero mean and zero first moment

**Answer.** 4z² with tan z = z, about 80.7629.

**Earlier and related work.** Known in an equivalent form since M. Janet (1931).

## Main theorem

`DirichletPoincare.sharp_constant` in [`DirichletPoincare/Main.lean`](DirichletPoincare/Main.lean)

```lean
theorem sharp_constant :
    ∃ z : ℝ, IsLeast {y : ℝ | 0 < y ∧ tan y = y} z ∧
      IsLeast quotients (4 * z ^ 2) ∧ sInf quotients = 4 * z ^ 2 ∧
      (2019072855634517187241 / 25000000000000000000 : ℝ) < sInf quotients ∧
      sInf quotients < (12323442722488347321 / 152587890625000000 : ℝ)
```

## Definitions used in the statement

From [`DirichletPoincare/Main.lean`](DirichletPoincare/Main.lean), line 14:

```lean
/-- The values of the Rayleigh quotient on the admissible class: nonzero `u ∈ H₀¹(0,1)` with
`∫ u = 0` and `∫ x u = 0`. -/
def quotients : Set ℝ :=
  {r | ∃ u : ℝ → ℝ, IsH01 u ∧ (∃ x ∈ Icc (0 : ℝ) 1, u x ≠ 0) ∧
    ∫ x in (0 : ℝ)..1, u x = 0 ∧ ∫ x in (0 : ℝ)..1, x * u x = 0 ∧
    r = (∫ x in (0 : ℝ)..1, deriv u x ^ 2) / ∫ x in (0 : ℝ)..1, u x ^ 2}
```

From [`DirichletPoincare/Bound.lean`](DirichletPoincare/Bound.lean), line 13:

```lean
/-- `H₀¹(0,1)` through its absolutely continuous representatives: `u` is absolutely continuous on
`[0,1]`, its derivative is square integrable and both endpoint values vanish. -/
structure IsH01 (u : ℝ → ℝ) : Prop where
  ac : AbsolutelyContinuousOnInterval u 0 1
  deriv_sq : MemLp (deriv u) 2 (volume.restrict (Ioc (0 : ℝ) 1))
  zero_left : u 0 = 0
  zero_right : u 1 = 0
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build DirichletPoincare
python3 scripts/check.py DirichletPoincare
```
