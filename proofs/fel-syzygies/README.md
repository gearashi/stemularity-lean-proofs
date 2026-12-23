# fel-syzygies

**Problem.** Fel's conjecture on syzygies

**In short.** Does Fel's formula for the degree sums of syzygies hold for every numerical semigroup?

**Answer.** Yes.

**Earlier and related work.** E. Chen, K. Lau, S. Lee, K. Ono, J. Zhang and others, [J. Combin. Theory Ser. A 224 (2026)](https://doi.org/10.1016/j.jcta.2026.106237), with their own Lean proof.

## Main theorems

`Fel083.fel_conjecture` in [`Fel083.lean`](Fel083.lean)

```lean
theorem fel_conjecture (T : ∀ r, MvPolynomial (Fin r) ℚ) (hT : IsFelT T)
    (S : AddSubmonoid ℕ) (hS : ((S : Set ℕ)ᶜ).Finite) {m : ℕ} (hm : 0 < m)
    (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) (hgcd : univ.gcd d = 1)
    (hgen : AddSubmonoid.closure (Set.range d) = S)
    {ι : Type*} [Fintype ι] (h s : ι → ℕ)
    (hH : (prodPoly d : ℤ⟦X⟧) * hilbertSeries S = 1 + ∑ i, (-1) ^ h i * X ^ s i) (p : ℕ) :
    ∑ i, (-1) ^ (h i + 1) * (s i : ℚ) ^ (m + p) =
      (-1) ^ m * ((m + p)! / p ! : ℚ) * (∏ i, (d i : ℚ)) *
        (∑ r ∈ range (p + 1), (p.choose r : ℚ) *
            MvPolynomial.eval (fun k : Fin (p - r) => ∑ i, (d i : ℚ) ^ ((k : ℕ) + 1)) (T (p - r)) * gapSum S hS r +
          2 ^ (p + 1) / (p + 1) *
            MvPolynomial.eval
              (fun k : Fin (p + 1) => (∑ i, (d i : ℚ) ^ ((k : ℕ) + 1) - 1) / 2 ^ ((k : ℕ) + 1))
              (T (p + 1)))
```

`Fel083.fel_formula` in [`Fel083.lean`](Fel083.lean)

```lean
theorem fel_formula (S : AddSubmonoid ℕ) (hS : ((S : Set ℕ)ᶜ).Finite) {m : ℕ} (hm : 0 < m)
    (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) (_hgcd : univ.gcd d = 1)
    (_hgen : AddSubmonoid.closure (Set.range d) = S)
    (Q : Polynomial ℤ) (hQ : (prodPoly d : ℤ⟦X⟧) * hilbertSeries S = Q) (p : ℕ) :
    K d Q p = ∑ r ∈ range (p + 1),
        (p.choose r : ℚ) * Tsigma (fun i => (d i : ℚ)) (p - r) * gapSum S hS r +
      2 ^ (p + 1) / (p + 1) * Tdelta (fun i => (d i : ℚ)) (p + 1)
```

## Definitions used in the statement

From [`Fel083.lean`](Fel083.lean), line 70:

```lean
/-- Fel's definition of the polynomials `T_r(X_1, …, X_r)` in the power sums `X_k = ∑ x_j^k`
(variable number `k : Fin r` is `X_{k+1}`):
`P_n(x) = (-1)^{m+1} n!/(n-m)! · x_1 ⋯ x_m · T_{n-m}(X_1, …, X_{n-m})` for all `n ≥ m ≥ 1`. -/
def IsFelT (T : ∀ r, MvPolynomial (Fin r) ℚ) : Prop :=
  ∀ r m : ℕ, 0 < m → ∀ x : Fin m → ℚ,
    felP x (r + m) = (-1) ^ (m + 1) * ((r + m)! / r ! : ℚ) * (∏ i, x i) *
      MvPolynomial.eval (fun k : Fin r => ∑ i, x i ^ ((k : ℕ) + 1)) (T r)
```

From [`Fel083.lean`](Fel083.lean), line 33:

```lean
/-- `P_S(z) = ∏ (1 - z ^ d_i)`. -/
noncomputable def prodPoly {m : ℕ} (d : Fin m → ℕ) : Polynomial ℤ :=
  ∏ i, (1 - Polynomial.X ^ d i)
```

From [`Fel083.lean`](Fel083.lean), line 29:

```lean
/-- Hilbert series `H_S(z) = ∑_{s ∈ S} z ^ s`. -/
noncomputable def hilbertSeries (S : AddSubmonoid ℕ) : ℤ⟦X⟧ :=
  open Classical in PowerSeries.mk fun n => if n ∈ S then 1 else 0
```

From [`Fel083.lean`](Fel083.lean), line 37:

```lean
/-- Gap power sum `G_r(S) = ∑_{g ∉ S} g ^ r`. -/
noncomputable def gapSum (S : AddSubmonoid ℕ) (hS : ((S : Set ℕ)ᶜ).Finite) (r : ℕ) : ℚ :=
  ∑ g ∈ hS.toFinset, (g : ℚ) ^ r
```

From [`Fel083.lean`](Fel083.lean), line 45:

```lean
/-- `K_p = (-1)^m p! / ((m+p)! π_m) · C_{m+p}`. -/
noncomputable def K {m : ℕ} (d : Fin m → ℕ) (Q : Polynomial ℤ) (p : ℕ) : ℚ :=
  (-1) ^ m * p ! / ((m + p)! * ∏ i, (d i : ℚ)) * altSum Q (m + p)
```

From [`Fel083.lean`](Fel083.lean), line 58:

```lean
/-- `T_n(σ) = n! [t^n] A(t)`. -/
noncomputable def Tsigma {m : ℕ} (x : Fin m → ℚ) (n : ℕ) : ℚ := n ! * coeff n (A x)
```

From [`Fel083.lean`](Fel083.lean), line 61:

```lean
/-- `T_n(δ) = n! / 2^n [t^n] B(t)`. -/
noncomputable def Tdelta {m : ℕ} (x : Fin m → ℚ) (n : ℕ) : ℚ := n ! / 2 ^ n * coeff n (B x)
```

From [`Fel083.lean`](Fel083.lean), line 64:

```lean
/-- Fel's `P_n(x_1, …, x_m) = ∑ x_i^n - ∑ (x_i + x_j)^n + ⋯ - (-1)^m (x_1 + ⋯ + x_m)^n`. -/
def felP {m : ℕ} (x : Fin m → ℚ) (n : ℕ) : ℚ :=
  ∑ J ∈ (univ : Finset (Fin m)).powerset.erase ∅, (-1) ^ (#J + 1) * (∑ i ∈ J, x i) ^ n
```

From [`Fel083.lean`](Fel083.lean), line 41:

```lean
/-- For `Q = 1 - ∑_{j ≥ 1} c_j z ^ j`, the sum `C_n = ∑_{j ≥ 1} c_j j ^ n`. -/
noncomputable def altSum (Q : Polynomial ℤ) (n : ℕ) : ℚ :=
  ∑ j ∈ Q.support.erase 0, (-(Q.coeff j : ℚ)) * (j : ℚ) ^ n
```

From [`Fel083.lean`](Fel083.lean), line 52:

```lean
/-- `A(t) = ∏ (e^{x_i t} - 1) / (x_i t)`. -/
noncomputable def A {m : ℕ} (x : Fin m → ℚ) : ℚ⟦X⟧ := ∏ i, expFactor (x i)
```

From [`Fel083.lean`](Fel083.lean), line 55:

```lean
/-- `B(t) = t / (e^t - 1) · A(t)`. -/
noncomputable def B {m : ℕ} (x : Fin m → ℚ) : ℚ⟦X⟧ := (expFactor 1)⁻¹ * A x
```

From [`Fel083.lean`](Fel083.lean), line 49:

```lean
/-- `(e^{at} - 1) / (at) = ∑ a^k t^k / (k+1)!`, see `X_mul_expFactor`. -/
noncomputable def expFactor (a : ℚ) : ℚ⟦X⟧ := PowerSeries.mk fun k => a ^ k / ((k + 1)! : ℚ)
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Fel083
python3 scripts/check.py Fel083
```
