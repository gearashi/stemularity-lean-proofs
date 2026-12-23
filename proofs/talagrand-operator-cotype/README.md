# talagrand-operator-cotype

**Problem.** M. Talagrand's operator cotype problem

**In short.** Is the Rademacher cotype constant bounded by the Gaussian one and the (q,1)-summing norm?

**Answer.** No, for every q ≥ 2. Kwapień's related decomposition question also has the answer no.

**Earlier and related work.** X. Wu, [arXiv:2609.19731](https://arxiv.org/abs/2609.19731).

## Main theorems

`OperatorCotype.talagrand_operator_cotype` in [`OperatorCotype.lean`](OperatorCotype.lean)

```lean
theorem talagrand_operator_cotype (q : ℝ) (hq : 2 ≤ q) :
    ¬ ∃ L : ℝ≥0, ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (U : X →L[ℝ] Y),
      signCotype q U ≤ L * max (gaussCotype q U) (summingNorm q U)
```

`OperatorCotype.kwapien_decomposition` in [`OperatorCotype.lean`](OperatorCotype.lean)

```lean
theorem kwapien_decomposition :
    ¬ ∃ K : ℝ≥0, ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (m : ℕ) (x : Fin m → X), ∃ y z : Fin m → X, x = y + z ∧
        gaussAvg y ≤ K * signAvg x ∧ signMax z ≤ K * signAvg x
```

## Definitions used in the statement

From [`OperatorCotype.lean`](OperatorCotype.lean), line 747:

```lean
/-- The Rademacher cotype-`q` constant `C_q^r(U)` (infinite if no constant is admissible). -/
noncomputable def signCotype (q : ℝ) (U : X →L[ℝ] Y) : ℝ≥0∞ :=
  ⨅ (A : ℝ≥0) (_ : IsSignCotype q U A), (A : ℝ≥0∞)
```

From [`OperatorCotype.lean`](OperatorCotype.lean), line 743:

```lean
/-- The Gaussian cotype-`q` constant `C_q^g(U)` (infinite if no constant is admissible). -/
noncomputable def gaussCotype (q : ℝ) (U : X →L[ℝ] Y) : ℝ≥0∞ :=
  ⨅ (A : ℝ≥0) (_ : IsGaussCotype q U A), (A : ℝ≥0∞)
```

From [`OperatorCotype.lean`](OperatorCotype.lean), line 751:

```lean
/-- The `(q,1)`-summing norm `‖U‖_{q,1}` (infinite if no constant is admissible). -/
noncomputable def summingNorm (q : ℝ) (U : X →L[ℝ] Y) : ℝ≥0∞ :=
  ⨅ (A : ℝ≥0) (_ : IsSumming q U A), (A : ℝ≥0∞)
```

From [`OperatorCotype.lean`](OperatorCotype.lean), line 329:

```lean
/-- The average `E ‖∑ g i • x i‖`. -/
noncomputable def gaussAvg {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : Fin m → X) : ℝ :=
  ∫ g, ‖vec x g‖ ∂(stdGauss m)
```

From [`OperatorCotype.lean`](OperatorCotype.lean), line 554:

```lean
/-- The average `E ‖∑ ε i • x i‖` over all `2 ^ m` choices of signs. -/
noncomputable def signAvg (x : Fin m → X) : ℝ :=
  (∑ ε : Fin m → ℤˣ, ‖∑ i, sgn ε i • x i‖) / 2 ^ m
```

From [`OperatorCotype.lean`](OperatorCotype.lean), line 558:

```lean
/-- The maximum of `‖∑ η i • x i‖` over all choices of signs. -/
noncomputable def signMax (x : Fin m → X) : ℝ := ⨆ η : Fin m → ℤˣ, ‖∑ i, sgn η i • x i‖
```

From [`OperatorCotype.lean`](OperatorCotype.lean), line 735:

```lean
/-- `A` is admissible in the Rademacher cotype-`q` inequality for `U`. -/
def IsSignCotype (q : ℝ) (U : X →L[ℝ] Y) (A : ℝ≥0) : Prop :=
  ∀ (m : ℕ) (x : Fin m → X), imageNorm q U x ≤ A * signAvg x
```

From [`OperatorCotype.lean`](OperatorCotype.lean), line 731:

```lean
/-- `A` is admissible in the Gaussian cotype-`q` inequality for `U`. -/
def IsGaussCotype (q : ℝ) (U : X →L[ℝ] Y) (A : ℝ≥0) : Prop :=
  ∀ (m : ℕ) (x : Fin m → X), imageNorm q U x ≤ A * gaussAvg x
```

From [`OperatorCotype.lean`](OperatorCotype.lean), line 739:

```lean
/-- `A` is admissible in the `(q,1)`-summing inequality for `U`. -/
def IsSumming (q : ℝ) (U : X →L[ℝ] Y) (A : ℝ≥0) : Prop :=
  ∀ (m : ℕ) (x : Fin m → X), imageNorm q U x ≤ A * signMax x
```

From [`OperatorCotype.lean`](OperatorCotype.lean), line 288:

```lean
/-- The random vector `∑ g i • x i`. -/
def vec {X : Type u} [AddCommMonoid X] [Module ℝ X] (x : Fin m → X) (g : Fin m → ℝ) : X :=
  ∑ i, g i • x i
```

From [`OperatorCotype.lean`](OperatorCotype.lean), line 28:

```lean
/-- The law of `m` independent standard Gaussian variables. -/
noncomputable def stdGauss (m : ℕ) : Measure (Fin m → ℝ) := Measure.pi fun _ => gaussianReal 0 1
```

From [`OperatorCotype.lean`](OperatorCotype.lean), line 551:

```lean
/-- The real numbers `±1` attached to a choice of signs. -/
def sgn (ε : Fin m → ℤˣ) (i : Fin m) : ℝ := ((ε i : ℤ) : ℝ)
```

From [`OperatorCotype.lean`](OperatorCotype.lean), line 727:

```lean
/-- `(∑ ‖U (x i)‖ ^ q) ^ (1 / q)` -/
noncomputable def imageNorm (q : ℝ) (U : X →L[ℝ] Y) {m : ℕ} (x : Fin m → X) : ℝ :=
  (∑ i, ‖U (x i)‖ ^ q) ^ (1 / q)
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build OperatorCotype
python3 scripts/check.py OperatorCotype
```

## Statement file and comparison

[`OperatorCotypeChallenge.lean`](OperatorCotypeChallenge.lean) contains only the definitions and the statements, with `sorry` in place of the proofs. [`OperatorCotypeSolution.lean`](OperatorCotypeSolution.lean) gives the proved theorems under the same names. Sources, scope and AI use are described in [`formalization.yaml`](formalization.yaml). On Linux with bubblewrap, this command compares the two files and checks the proofs again:

```
lake comparator --config proofs/talagrand-operator-cotype/comparator.json
```
