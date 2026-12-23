module

public import Mathlib

@[expose] public section

/-!
# Talagrand's operator cotype problem and Kwapień's decomposition problem: statements

This file only states the results. The proofs are in `OperatorCotype.lean`.

Let `U : X → Y` be a bounded linear operator between real Banach spaces and let `q ≥ 2`. Three
constants compare `(∑ ‖U x_i‖^q)^(1/q)`, for finite sequences `x_1, …, x_m` in `X`, with

* `E ‖∑ g_i x_i‖`, where the `g_i` are independent standard Gaussians: the Gaussian cotype constant
  `C_q^g(U)` (`gaussCotype`);
* `E ‖∑ ε_i x_i‖`, where the `ε_i` are independent random signs: the Rademacher cotype constant
  `C_q^r(U)` (`signCotype`);
* `max ‖∑ η_i x_i‖` over all signs `η_i`: the `(q,1)`-summing norm `‖U‖_{q,1}` (`summingNorm`).

M. Talagrand asked whether there is a universal constant `L` with
`C_q^r(U) ≤ L · max (C_q^g(U), ‖U‖_{q,1})` for every `U` (Research Problem 19.1.2 in *Upper and Lower
Bounds for Stochastic Processes*, 2nd ed., Springer 2021). He had proved this for `q = 2` when `X` is a
space `C(K)` (Geom. Funct. Anal. 4, 1994). X. Wu (arXiv:2609.19731, 2026) showed that the answer is no
for `q = 2`. The first theorem below says that the answer is no for every fixed real `q ≥ 2`.

S. Kwapień's question (Problem 1.3 in W. Bednorz and R. Latała, Ann. of Math. 180, 2014) is whether
every sequence in a Banach space splits as `x = y + z` so that the Gaussian average of `y` and the sign
maximum of `z` are both controlled by the average of `‖∑ ε_i x_i‖`. Wu deduced that no universal
constant works. The second theorem below is that statement for finite sequences.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal BigOperators

universe u

namespace OperatorCotype

/-- The law of `m` independent standard Gaussian variables. -/
noncomputable def stdGauss (m : ℕ) : Measure (Fin m → ℝ) := Measure.pi fun _ => gaussianReal 0 1

section averages
variable {m : ℕ}

/-- The vector `∑ g i • x i`. -/
def vec {X : Type u} [AddCommMonoid X] [Module ℝ X] (x : Fin m → X) (g : Fin m → ℝ) : X :=
  ∑ i, g i • x i

/-- The average `E ‖∑ g i • x i‖` for independent standard Gaussian variables `g i`. The integrand is
always integrable, so this Bochner integral is the usual expectation. -/
noncomputable def gaussAvg {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : Fin m → X) : ℝ :=
  ∫ g, ‖vec x g‖ ∂(stdGauss m)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The real numbers `±1` attached to a choice of signs. -/
def sgn (ε : Fin m → ℤˣ) (i : Fin m) : ℝ := ((ε i : ℤ) : ℝ)

/-- The average `E ‖∑ ε i • x i‖` over all `2 ^ m` choices of signs. -/
noncomputable def signAvg (x : Fin m → X) : ℝ :=
  (∑ ε : Fin m → ℤˣ, ‖∑ i, sgn ε i • x i‖) / 2 ^ m

/-- The maximum of `‖∑ η i • x i‖` over all choices of signs. The supremum is over a finite nonempty
set, so it is a maximum. -/
noncomputable def signMax (x : Fin m → X) : ℝ := ⨆ η : Fin m → ℤˣ, ‖∑ i, sgn η i • x i‖

end averages

section constants
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- `(∑ ‖U (x i)‖ ^ q) ^ (1 / q)`. -/
noncomputable def imageNorm (q : ℝ) (U : X →L[ℝ] Y) {m : ℕ} (x : Fin m → X) : ℝ :=
  (∑ i, ‖U (x i)‖ ^ q) ^ (1 / q)

/-- `A` is admissible in the Gaussian cotype-`q` inequality for `U`: for all finite sequences,
`(∑ ‖U x_i‖^q)^(1/q) ≤ A · E ‖∑ g_i x_i‖`. -/
def IsGaussCotype (q : ℝ) (U : X →L[ℝ] Y) (A : ℝ≥0) : Prop :=
  ∀ (m : ℕ) (x : Fin m → X), imageNorm q U x ≤ A * gaussAvg x

/-- `A` is admissible in the Rademacher cotype-`q` inequality for `U`: for all finite sequences,
`(∑ ‖U x_i‖^q)^(1/q) ≤ A · E ‖∑ ε_i x_i‖`. -/
def IsSignCotype (q : ℝ) (U : X →L[ℝ] Y) (A : ℝ≥0) : Prop :=
  ∀ (m : ℕ) (x : Fin m → X), imageNorm q U x ≤ A * signAvg x

/-- `A` is admissible in the `(q,1)`-summing inequality for `U`: for all finite sequences,
`(∑ ‖U x_i‖^q)^(1/q) ≤ A · max ‖∑ η_i x_i‖`. -/
def IsSumming (q : ℝ) (U : X →L[ℝ] Y) (A : ℝ≥0) : Prop :=
  ∀ (m : ℕ) (x : Fin m → X), imageNorm q U x ≤ A * signMax x

/-- The Gaussian cotype-`q` constant `C_q^g(U)`: the infimum of the admissible constants, and `∞` if
there is none. -/
noncomputable def gaussCotype (q : ℝ) (U : X →L[ℝ] Y) : ℝ≥0∞ :=
  ⨅ (A : ℝ≥0) (_ : IsGaussCotype q U A), (A : ℝ≥0∞)

/-- The Rademacher cotype-`q` constant `C_q^r(U)`: the infimum of the admissible constants, and `∞` if
there is none. -/
noncomputable def signCotype (q : ℝ) (U : X →L[ℝ] Y) : ℝ≥0∞ :=
  ⨅ (A : ℝ≥0) (_ : IsSignCotype q U A), (A : ℝ≥0∞)

/-- The `(q,1)`-summing norm `‖U‖_{q,1}`: the infimum of the admissible constants, and `∞` if there is
none. -/
noncomputable def summingNorm (q : ℝ) (U : X →L[ℝ] Y) : ℝ≥0∞ :=
  ⨅ (A : ℝ≥0) (_ : IsSumming q U A), (A : ℝ≥0∞)

end constants

/-- **Talagrand's operator cotype problem has a negative answer for every `q ≥ 2`.** For no real
`q ≥ 2` is there a finite constant `L` with `C_q^r(U) ≤ L · max (C_q^g(U), ‖U‖_{q,1})` for all bounded
operators `U` between Banach spaces. So no `L` works even if it may depend on `q`. -/
theorem talagrand_operator_cotype (q : ℝ) (hq : 2 ≤ q) :
    ¬ ∃ L : ℝ≥0, ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (U : X →L[ℝ] Y),
      signCotype q U ≤ L * max (gaussCotype q U) (summingNorm q U) := by
  sorry

/-- **Kwapień's decomposition problem has a negative answer.** There is no finite constant `K` such
that in every Banach space every finite sequence `x` splits as `x = y + z` with
`E ‖∑ g_i y_i‖ ≤ K · E ‖∑ ε_i x_i‖` and `max ‖∑ η_i z_i‖ ≤ K · E ‖∑ ε_i x_i‖`. -/
theorem kwapien_decomposition :
    ¬ ∃ K : ℝ≥0, ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (m : ℕ) (x : Fin m → X), ∃ y z : Fin m → X, x = y + z ∧
        gaussAvg y ≤ K * signAvg x ∧ signMax z ≤ K * signAvg x := by
  sorry

end OperatorCotype
