module

public import Mathlib

@[expose] public section

/-!
# Fel's formula for the syzygy degrees of a numerical semigroup

An independent proof (problem 083 of the STEMularity list).  It does not use the AxiomProver files.

* `fel_formula`: the statement of TheoremDB P11106, with `T_n(σ)` and `T_n(δ)` read off the generating
  functions `A(t)` and `B(t)`, and the Hilbert numerator `Q` determined by `P_S H_S = Q`.
* `existsUnique_isFelT`: Fel's universal polynomials `T_r(X₁, …, X_r)` exist and are unique, starting from
  his own definition (arXiv:2012.13357, equations (24), (25)).
* `fel_conjecture`: Conjecture 1 of arXiv:2012.13357 as Fel wrote it: the universal polynomials are
  evaluated at `σ_k = ∑ d_i ^ k` and at `δ_k = (σ_k - 1) / 2 ^ k`, and `C_k(S)` is the alternating
  power sum of the syzygy degrees.
-/

open Finset PowerSeries
open scoped Nat

namespace Fel083

/-! ## Definitions -/

/-- Hilbert series `H_S(z) = ∑_{s ∈ S} z ^ s`. -/
noncomputable def hilbertSeries (S : AddSubmonoid ℕ) : ℤ⟦X⟧ :=
  open Classical in PowerSeries.mk fun n => if n ∈ S then 1 else 0

/-- `P_S(z) = ∏ (1 - z ^ d_i)`. -/
noncomputable def prodPoly {m : ℕ} (d : Fin m → ℕ) : Polynomial ℤ :=
  ∏ i, (1 - Polynomial.X ^ d i)

/-- Gap power sum `G_r(S) = ∑_{g ∉ S} g ^ r`. -/
noncomputable def gapSum (S : AddSubmonoid ℕ) (hS : ((S : Set ℕ)ᶜ).Finite) (r : ℕ) : ℚ :=
  ∑ g ∈ hS.toFinset, (g : ℚ) ^ r

/-- For `Q = 1 - ∑_{j ≥ 1} c_j z ^ j`, the sum `C_n = ∑_{j ≥ 1} c_j j ^ n`. -/
noncomputable def altSum (Q : Polynomial ℤ) (n : ℕ) : ℚ :=
  ∑ j ∈ Q.support.erase 0, (-(Q.coeff j : ℚ)) * (j : ℚ) ^ n

/-- `K_p = (-1)^m p! / ((m+p)! π_m) · C_{m+p}`. -/
noncomputable def K {m : ℕ} (d : Fin m → ℕ) (Q : Polynomial ℤ) (p : ℕ) : ℚ :=
  (-1) ^ m * p ! / ((m + p)! * ∏ i, (d i : ℚ)) * altSum Q (m + p)

/-- `(e^{at} - 1) / (at) = ∑ a^k t^k / (k+1)!`, see `X_mul_expFactor`. -/
noncomputable def expFactor (a : ℚ) : ℚ⟦X⟧ := PowerSeries.mk fun k => a ^ k / ((k + 1)! : ℚ)

/-- `A(t) = ∏ (e^{x_i t} - 1) / (x_i t)`. -/
noncomputable def A {m : ℕ} (x : Fin m → ℚ) : ℚ⟦X⟧ := ∏ i, expFactor (x i)

/-- `B(t) = t / (e^t - 1) · A(t)`. -/
noncomputable def B {m : ℕ} (x : Fin m → ℚ) : ℚ⟦X⟧ := (expFactor 1)⁻¹ * A x

/-- `T_n(σ) = n! [t^n] A(t)`. -/
noncomputable def Tsigma {m : ℕ} (x : Fin m → ℚ) (n : ℕ) : ℚ := n ! * coeff n (A x)

/-- `T_n(δ) = n! / 2^n [t^n] B(t)`. -/
noncomputable def Tdelta {m : ℕ} (x : Fin m → ℚ) (n : ℕ) : ℚ := n ! / 2 ^ n * coeff n (B x)

/-- Fel's `P_n(x_1, …, x_m) = ∑ x_i^n - ∑ (x_i + x_j)^n + ⋯ - (-1)^m (x_1 + ⋯ + x_m)^n`. -/
def felP {m : ℕ} (x : Fin m → ℚ) (n : ℕ) : ℚ :=
  ∑ J ∈ (univ : Finset (Fin m)).powerset.erase ∅, (-1) ^ (#J + 1) * (∑ i ∈ J, x i) ^ n

/-- Fel's definition of the polynomials `T_r(X_1, …, X_r)` in the power sums `X_k = ∑ x_j^k`
(variable number `k : Fin r` is `X_{k+1}`):
`P_n(x) = (-1)^{m+1} n!/(n-m)! · x_1 ⋯ x_m · T_{n-m}(X_1, …, X_{n-m})` for all `n ≥ m ≥ 1`. -/
def IsFelT (T : ∀ r, MvPolynomial (Fin r) ℚ) : Prop :=
  ∀ r m : ℕ, 0 < m → ∀ x : Fin m → ℚ,
    felP x (r + m) = (-1) ^ (m + 1) * ((r + m)! / r ! : ℚ) * (∏ i, x i) *
      MvPolynomial.eval (fun k : Fin r => ∑ i, x i ^ ((k : ℕ) + 1)) (T r)

/-! ## Exponentials -/

lemma coeff_rescale_exp (a : ℚ) (n : ℕ) : coeff n (rescale a (exp ℚ)) = a ^ n / n ! := by
  rw [coeff_rescale, coeff_exp]; simp [div_eq_mul_inv]

lemma X_mul_expFactor (a : ℚ) : C a * X * expFactor a = rescale a (exp ℚ) - 1 := by
  ext n
  rw [mul_assoc, coeff_C_mul, map_sub, coeff_rescale_exp]
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, expFactor, coeff_mk, coeff_one]; simp; ring

lemma exp_pow (n : ℕ) : exp ℚ ^ n = rescale (n : ℚ) (exp ℚ) := exp_pow_eq_rescale_exp n

lemma constantCoeff_expFactor (a : ℚ) : constantCoeff (expFactor a) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, expFactor, coeff_mk]; simp

lemma E_mul_inv : expFactor 1 * (expFactor 1)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_expFactor]; exact one_ne_zero)

lemma prod_one_sub_rescale {m : ℕ} (x : Fin m → ℚ) :
    ∏ i, (1 - rescale (x i) (exp ℚ)) = C ((-1) ^ m * ∏ i, x i) * X ^ m * A x := by
  have h : ∀ i, 1 - rescale (x i) (exp ℚ) = C (-1) * C (x i) * X * expFactor (x i) := fun i => by
    have := X_mul_expFactor (x i)
    rw [map_neg, map_one]; linear_combination this
  simp only [h, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, A, map_mul, map_pow, map_prod]

/-! ## The main identity -/

/-- Substituting `z = e^t` in an integer polynomial. -/
lemma coeff_aeval_exp (q : Polynomial ℤ) (n : ℕ) :
    coeff n (Polynomial.aeval (exp ℚ) q) = ∑ j ∈ q.support, (q.coeff j : ℚ) * (j : ℚ) ^ n / n ! := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self _), map_sum]
  symm
  apply sum_subset_zero_on_sdiff
  · intro j hj
    exact mem_range.2 (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp j hj))
  · intro j hj
    have : q.coeff j = 0 := by simpa using (mem_sdiff.1 hj).2
    simp [this]
  · intro j _
    rw [exp_pow, Algebra.smul_def, eq_intCast, ← map_intCast (C (R := ℚ)), coeff_C_mul,
      coeff_rescale_exp, mul_div_assoc]

/-- `H_S + Φ_S = 1 / (1 - z)`. -/
lemma hilbert_add_gaps (S : AddSubmonoid ℕ) (hS : ((S : Set ℕ)ᶜ).Finite) :
    hilbertSeries S + ((∑ g ∈ hS.toFinset, Polynomial.X ^ g : Polynomial ℤ) : ℤ⟦X⟧) =
      PowerSeries.mk 1 := by
  ext n
  rw [map_add, Polynomial.coeff_coe, Polynomial.finsetSum_coeff]
  simp only [hilbertSeries, coeff_mk, Polynomial.coeff_X_pow, Pi.one_apply]
  by_cases hn : n ∈ S <;> simp [hn]

/-- The polynomial identity `P (1 - (1 - z) Φ) = (1 - z) Q`. -/
lemma poly_identity (S : AddSubmonoid ℕ) (hS : ((S : Set ℕ)ᶜ).Finite) {m : ℕ} (d : Fin m → ℕ)
    (Q : Polynomial ℤ) (hQ : (prodPoly d : ℤ⟦X⟧) * hilbertSeries S = Q) :
    prodPoly d * (1 - (1 - Polynomial.X) * ∑ g ∈ hS.toFinset, Polynomial.X ^ g) =
      (1 - Polynomial.X) * Q := by
  apply Polynomial.coe_injective ℤ
  have h1 := hilbert_add_gaps S hS
  have h2 : (PowerSeries.mk 1 : ℤ⟦X⟧) * (1 - X) = 1 := PowerSeries.mk_one_mul_one_sub_eq_one ℤ
  push_cast
  rw [← hQ]
  linear_combination (prodPoly d : ℤ⟦X⟧) * (-h2 - (1 - X) * h1)

/-- The generating function identity `-Q(e^t) = (-1)^m π (t^{m-1} B + t^m A Φ(e^t))`. -/
lemma series_identity (S : AddSubmonoid ℕ) (hS : ((S : Set ℕ)ᶜ).Finite) {m : ℕ} (d : Fin (m + 1) → ℕ)
    (Q : Polynomial ℤ) (hQ : (prodPoly d : ℤ⟦X⟧) * hilbertSeries S = Q) :
    -(Polynomial.aeval (exp ℚ) Q) = C ((-1) ^ (m + 1) * ∏ i, (d i : ℚ)) *
      (X ^ m * (B (fun i => (d i : ℚ)) +
        X * ((∑ g ∈ hS.toFinset, exp ℚ ^ g) * A (fun i => (d i : ℚ))))) := by
  have h := congrArg (Polynomial.aeval (exp ℚ)) (poly_identity S hS d Q hQ)
  have hP : Polynomial.aeval (exp ℚ) (prodPoly d) =
      C ((-1) ^ (m + 1) * ∏ i, (d i : ℚ)) * X ^ (m + 1) * A (fun i => (d i : ℚ)) := by
    rw [← prod_one_sub_rescale]; simp [prodPoly, exp_pow]
  simp only [map_mul, map_sub, map_one, Polynomial.aeval_X, map_sum, map_pow] at h
  have hP' := hP
  simp only [map_mul, map_pow] at hP' ⊢
  rw [hP'] at h
  have hE : exp ℚ - 1 = X * expFactor 1 := by
    have := X_mul_expFactor 1
    simpa using this.symm
  have hE1 := E_mul_inv
  have hX : (X : ℚ⟦X⟧) ≠ 0 := X_ne_zero
  apply mul_left_cancel₀ hX
  have h3 : (1 : ℚ⟦X⟧) - exp ℚ = -(X * expFactor 1) := by rw [← hE]; ring
  rw [h3] at h
  rw [B]
  linear_combination (-(expFactor 1)⁻¹) * h +
    (X * Polynomial.aeval (exp ℚ) Q + C (-1) ^ (m + 1) * C (∏ i, (d i : ℚ)) * X ^ (m + 1) *
      A (fun i => (d i : ℚ)) * X * ∑ g ∈ hS.toFinset, exp ℚ ^ g) * hE1

lemma coeff_aeval_exp_altSum (Q : Polynomial ℤ) {n : ℕ} (hn : 0 < n) :
    -(coeff n (Polynomial.aeval (exp ℚ) Q)) = altSum Q n / n ! := by
  rw [coeff_aeval_exp, altSum, sum_div, ← sum_neg_distrib]
  symm
  apply sum_subset_zero_on_sdiff (erase_subset _ _)
  · intro j hj
    have : j = 0 := by
      by_contra h
      exact (mem_sdiff.1 hj).2 (mem_erase.2 ⟨h, (mem_sdiff.1 hj).1⟩)
    simp [this, hn.ne']
  · intro j _; ring

/-- **Fel's formula**, statement of TheoremDB P11106. -/
theorem fel_formula (S : AddSubmonoid ℕ) (hS : ((S : Set ℕ)ᶜ).Finite) {m : ℕ} (hm : 0 < m)
    (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) (_hgcd : univ.gcd d = 1)
    (_hgen : AddSubmonoid.closure (Set.range d) = S)
    (Q : Polynomial ℤ) (hQ : (prodPoly d : ℤ⟦X⟧) * hilbertSeries S = Q) (p : ℕ) :
    K d Q p = ∑ r ∈ range (p + 1),
        (p.choose r : ℚ) * Tsigma (fun i => (d i : ℚ)) (p - r) * gapSum S hS r +
      2 ^ (p + 1) / (p + 1) * Tdelta (fun i => (d i : ℚ)) (p + 1) := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h := congrArg (coeff (m + 1 + p)) (series_identity S hS d Q hQ)
  rw [map_neg, coeff_aeval_exp_altSum Q (by omega), coeff_C_mul,
    show m + 1 + p = (p + 1) + m by ring, coeff_X_pow_mul, map_add, coeff_succ_X_mul,
    coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  have hπ : (∏ i, (d i : ℚ)) ≠ 0 := prod_ne_zero_iff.2 fun i _ => by exact_mod_cast (hd i).ne'
  have hf : ((p + 1 + m)! : ℚ) ≠ 0 := by positivity
  have hp : ((p + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hs : ((-1 : ℚ) ^ (m + 1)) * (-1) ^ (m + 1) = 1 := by rw [← mul_pow]; simp
  rw [div_eq_iff hf] at h
  have hA : (p ! : ℚ) * ∑ k ∈ range p.succ, coeff k (∑ g ∈ hS.toFinset, exp ℚ ^ g) *
      coeff (p - k) (A fun i => (d i : ℚ)) = ∑ r ∈ range (p + 1),
        (p.choose r : ℚ) * Tsigma (fun i => (d i : ℚ)) (p - r) * gapSum S hS r := by
    rw [mul_sum]
    refine sum_congr rfl fun r hr => ?_
    have hr' : r ≤ p := Nat.lt_succ_iff.1 (mem_range.1 hr)
    rw [map_sum, gapSum, Tsigma, Nat.cast_choose ℚ hr']
    simp only [exp_pow, coeff_rescale_exp, ← sum_div]
    have h1 : (r ! : ℚ) ≠ 0 := by positivity
    have h2 : ((p - r)! : ℚ) ≠ 0 := by positivity
    field_simp
  rw [← hA, K, Tdelta, show m + 1 + p = p + 1 + m by omega, h, Nat.factorial_succ p]
  push_cast at hp ⊢
  field_simp
  linear_combination (coeff (p + 1) (B fun i => (d i : ℚ)) + ∑ k ∈ range p.succ,
    coeff k (∑ g ∈ hS.toFinset, exp ℚ ^ g) * coeff (p - k) (A fun i => (d i : ℚ))) * hs

/-- The Hilbert numerator exists and is unique, so the hypothesis `hQ` of `fel_formula` is a definition. -/
theorem existsUnique_numerator (S : AddSubmonoid ℕ) (hS : ((S : Set ℕ)ᶜ).Finite) {m : ℕ} (hm : 0 < m)
    (d : Fin m → ℕ) : ∃! Q : Polynomial ℤ, (prodPoly d : ℤ⟦X⟧) * hilbertSeries S = Q := by
  have hdvd : (1 - Polynomial.X : Polynomial ℤ) ∣ prodPoly d := by
    have h1 : (1 - Polynomial.X : Polynomial ℤ) ∣ 1 - Polynomial.X ^ d ⟨0, hm⟩ := by
      simpa using sub_dvd_pow_sub_pow (1 : Polynomial ℤ) Polynomial.X (d ⟨0, hm⟩)
    exact h1.trans (dvd_prod_of_mem (fun i => (1 - Polynomial.X ^ d i : Polynomial ℤ)) (mem_univ _))
  obtain ⟨R, hR⟩ := hdvd
  have hQ : (prodPoly d : ℤ⟦X⟧) * hilbertSeries S =
      (R - prodPoly d * ∑ g ∈ hS.toFinset, Polynomial.X ^ g : Polynomial ℤ) := by
    have h1 := hilbert_add_gaps S hS
    have h2 : (PowerSeries.mk 1 : ℤ⟦X⟧) * (1 - X) = 1 := PowerSeries.mk_one_mul_one_sub_eq_one ℤ
    have hR' : (prodPoly d : ℤ⟦X⟧) = (1 - X) * (R : ℤ⟦X⟧) := by rw [hR]; push_cast; rfl
    rw [Polynomial.coe_sub, Polynomial.coe_mul]
    linear_combination (prodPoly d : ℤ⟦X⟧) * h1 + (R : ℤ⟦X⟧) * h2 + PowerSeries.mk 1 * hR'
  exact ⟨_, hQ, fun Q' hQ' => Polynomial.coe_injective ℤ (by rw [← hQ', ← hQ])⟩

/-! ## Fel's universal polynomials -/

/-- Coefficients of the logarithmic derivative of `(e^t - 1) / t`. -/
noncomputable def ell (k : ℕ) : ℚ := coeff k (d⁄dX (expFactor 1) * (expFactor 1)⁻¹)

/-- `U_n(X_1, X_2, …) = T_n / n!`; variable number `k` is the power sum `X_{k+1}`. -/
noncomputable def U : ℕ → MvPolynomial ℕ ℚ
  | 0 => 1
  | n + 1 => MvPolynomial.C (1 / ((n : ℚ) + 1)) *
      ∑ k : Fin (n + 1), MvPolynomial.C (ell k) * MvPolynomial.X (k : ℕ) * U (n - k)
decreasing_by omega

/-- `F = exp (∑ ell_k w_k t^{k+1} / (k+1))`, expressed by a differential equation. -/
def LogODE (F : ℚ⟦X⟧) (w : ℕ → ℚ) : Prop :=
  constantCoeff F = 1 ∧ d⁄dX F = F * PowerSeries.mk fun k => ell k * w k

lemma LogODE.coeff {F : ℚ⟦X⟧} {w : ℕ → ℚ} (h : LogODE F w) (n : ℕ) :
    PowerSeries.coeff n F = MvPolynomial.eval w (U n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [coeff_zero_eq_constantCoeff_apply, h.1, U]; simp
    | succ n =>
      have h2 := congrArg (PowerSeries.coeff n) h.2
      rw [coeff_derivative, mul_comm F, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h2
      have hn : (n : ℚ) + 1 ≠ 0 := by positivity
      rw [U, map_mul, MvPolynomial.eval_C, map_sum, eq_div_of_mul_eq hn h2, div_eq_inv_mul, one_div,
        ← Fin.sum_univ_eq_sum_range
          (fun k => PowerSeries.coeff k (PowerSeries.mk fun k => ell k * w k) * PowerSeries.coeff (n - k) F)]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [coeff_mk, ih (n - k) (by omega)]
      simp

lemma LogODE.mul {F G : ℚ⟦X⟧} {v w : ℕ → ℚ} (hF : LogODE F v) (hG : LogODE G w) :
    LogODE (F * G) (v + w) := by
  refine ⟨by rw [map_mul, hF.1, hG.1, one_mul], ?_⟩
  have : (PowerSeries.mk fun k => ell k * (v + w) k) =
      (PowerSeries.mk fun k => ell k * v k) + PowerSeries.mk fun k => ell k * w k := by
    ext k; simp [mul_add]
  rw [this, Derivation.leibniz, hF.2, hG.2, smul_eq_mul, smul_eq_mul]; ring

lemma LogODE.inv {F : ℚ⟦X⟧} {w : ℕ → ℚ} (h : LogODE F w) : LogODE F⁻¹ (-w) := by
  refine ⟨by rw [constantCoeff_inv, h.1, inv_one], ?_⟩
  have : (PowerSeries.mk fun k => ell k * (-w) k) = -PowerSeries.mk fun k => ell k * w k := by
    ext k; simp
  have hF : F * F⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [h.1]; exact one_ne_zero)
  rw [this, derivative_inv', h.2]
  linear_combination (-F⁻¹ * PowerSeries.mk fun k => ell k * w k) * hF

lemma LogODE.rescale {F : ℚ⟦X⟧} {w : ℕ → ℚ} (h : LogODE F w) (a : ℚ) :
    LogODE (PowerSeries.rescale a F) fun k => a ^ (k + 1) * w k := by
  refine ⟨by rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]; simpa using h.1, ?_⟩
  have h1 : d⁄dX (PowerSeries.rescale a F) = C a * PowerSeries.rescale a (d⁄dX F) := by
    ext n; simp only [coeff_derivative, coeff_rescale, coeff_C_mul]; ring
  have h2 : (PowerSeries.mk fun k => ell k * (a ^ (k + 1) * w k)) =
      C a * PowerSeries.rescale a (PowerSeries.mk fun k => ell k * w k) := by
    ext n; simp only [coeff_mk, coeff_rescale, coeff_C_mul]; ring
  rw [h1, h2, h.2, map_mul]; ring

lemma LogODE.expFactor (a : ℚ) : LogODE (Fel083.expFactor a) fun k => a ^ (k + 1) := by
  have h1 : LogODE (Fel083.expFactor 1) 1 := by
    refine ⟨constantCoeff_expFactor 1, ?_⟩
    have : (PowerSeries.mk fun k => ell k * (1 : ℕ → ℚ) k) =
        d⁄dX (Fel083.expFactor 1) * (Fel083.expFactor 1)⁻¹ := by
      ext k; simp [ell]
    rw [this]; linear_combination (-d⁄dX (Fel083.expFactor 1)) * E_mul_inv
  have h2 : Fel083.expFactor a = PowerSeries.rescale a (Fel083.expFactor 1) := by
    ext k; simp [Fel083.expFactor, coeff_rescale, div_eq_mul_inv]
  rw [h2]; simpa using h1.rescale a

lemma LogODE.A {m : ℕ} (x : Fin m → ℚ) : LogODE (Fel083.A x) fun k => ∑ i, x i ^ (k + 1) := by
  have : ∀ s : Finset (Fin m), LogODE (∏ i ∈ s, Fel083.expFactor (x i)) fun k => ∑ i ∈ s, x i ^ (k + 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨by simp, ?_⟩
      have : (PowerSeries.mk fun k => ell k * ∑ i ∈ (∅ : Finset (Fin m)), x i ^ (k + 1)) = 0 := by
        ext k; simp
      rw [this]; simp
    | insert i s hi ih =>
      rw [prod_insert hi]
      convert (LogODE.expFactor (x i)).mul ih using 1
      ext k; rw [sum_insert hi]; rfl
  exact this univ

lemma Tsigma_eq {m : ℕ} (x : Fin m → ℚ) (n : ℕ) :
    Tsigma x n = n ! * MvPolynomial.eval (fun k => ∑ i, x i ^ (k + 1)) (U n) := by
  rw [Tsigma, (LogODE.A x).coeff]

/-- `T_n(δ)` read off `B(t)` is the universal polynomial at `δ_k = (σ_k - 1) / 2^k`. -/
lemma Tdelta_eq {m : ℕ} (x : Fin m → ℚ) (n : ℕ) :
    Tdelta x n = n ! * MvPolynomial.eval (fun k => (∑ i, x i ^ (k + 1) - 1) / 2 ^ (k + 1)) (U n) := by
  have h := (((LogODE.expFactor 1).inv.mul (LogODE.A x)).rescale (1 / 2)).coeff n
  rw [coeff_rescale] at h
  have h2 : (fun k : ℕ => (1 / 2 : ℚ) ^ (k + 1) * ((-fun k : ℕ => (1 : ℚ) ^ (k + 1)) + fun k : ℕ => ∑ i, x i ^ (k + 1) : ℕ → ℚ) k)
      = fun k => (∑ i, x i ^ (k + 1) - 1) / 2 ^ (k + 1) := by
    ext k; simp only [Pi.add_apply, Pi.neg_apply, one_pow, one_div, inv_pow]; ring
  rw [h2] at h
  rw [Tdelta, B, ← h, one_div, inv_pow]; ring

/-- `U n` only involves the first `n` variables. -/
lemma eval_U_congr (n : ℕ) {v w : ℕ → ℚ} (h : ∀ k < n, v k = w k) :
    MvPolynomial.eval v (U n) = MvPolynomial.eval w (U n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [U]
    | succ n =>
      rw [U]
      simp only [map_mul, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [h k k.2, ih (n - k) (by omega) fun j hj => h j (by omega)]

/-- Fel's `P_n` through the generating function. -/
lemma felP_eq {m : ℕ} (hm : 0 < m) (x : Fin m → ℚ) (r : ℕ) :
    felP x (r + m) = (-1) ^ (m + 1) * ((r + m)! / r ! : ℚ) * (∏ i, x i) * Tsigma x r := by
  have hsum : ∀ J : Finset (Fin m), ∏ i ∈ J, rescale (x i) (exp ℚ) = rescale (∑ i ∈ J, x i) (exp ℚ) := by
    intro J
    induction J using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, exp_mul_exp_eq_exp_add]
  have h : ∏ i, (1 - rescale (x i) (exp ℚ)) =
      ∑ J ∈ (univ : Finset (Fin m)).powerset, C ((-1) ^ #J) * rescale (∑ i ∈ J, x i) (exp ℚ) := by
    simp only [sub_eq_add_neg, prod_one_add]
    refine sum_congr rfl fun J _ => ?_
    rw [prod_neg, hsum]; simp
  have h2 := congrArg (coeff (r + m)) (h.symm.trans (prod_one_sub_rescale x))
  rw [mul_assoc, coeff_C_mul, mul_comm (X ^ m), coeff_mul_X_pow, map_sum] at h2
  simp only [coeff_C_mul, coeff_rescale_exp] at h2
  rw [← add_sum_erase _ _ (empty_mem_powerset _)] at h2
  rw [sum_empty, zero_pow (by omega), zero_div, mul_zero, zero_add] at h2
  have hf : ((r + m)! : ℚ) ≠ 0 := by positivity
  have hr : (r ! : ℚ) ≠ 0 := by positivity
  have h3 : felP x (r + m) = -((r + m)! : ℚ) * ∑ J ∈ (univ : Finset (Fin m)).powerset.erase ∅,
      (-1) ^ #J * ((∑ i ∈ J, x i) ^ (r + m) / (r + m)!) := by
    rw [felP, mul_sum]
    refine sum_congr rfl fun J _ => ?_
    field_simp; ring
  rw [h3, h2, Tsigma]; field_simp; ring

/-- Evaluating a substituted polynomial. -/
lemma eval_bind₁ {σ τ : Type*} (f : σ → MvPolynomial τ ℚ) (c : τ → ℚ) (q : MvPolynomial σ ℚ) :
    MvPolynomial.eval c (MvPolynomial.bind₁ f q) =
      MvPolynomial.eval (fun i => MvPolynomial.eval c (f i)) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, MvPolynomial.eval_X]
    congr 2
    exact MvPolynomial.aeval_X _ _

/-- Any family satisfying Fel's definition agrees with `n! U_n` at every point. -/
lemma IsFelT.eval_eq {T : ∀ r, MvPolynomial (Fin r) ℚ} (hT : IsFelT T) (r : ℕ) (w : ℕ → ℚ) :
    MvPolynomial.eval (fun k : Fin r => w k) (T r) = r ! * MvPolynomial.eval w (U r) := by
  -- Step 1: at power sums of nonzero numbers this is the definition.
  have step1 : ∀ m : ℕ, 0 < m → ∀ x : Fin m → ℚ, (∀ i, x i ≠ 0) →
      MvPolynomial.eval (fun k : Fin r => ∑ i, x i ^ ((k : ℕ) + 1)) (T r) =
        r ! * MvPolynomial.eval (fun k => ∑ i, x i ^ (k + 1)) (U r) := by
    intro m hm x hx
    have h := (hT r m hm x).symm.trans (felP_eq hm x r)
    rw [Tsigma_eq] at h
    refine mul_left_cancel₀ ?_ h
    have : ∏ i, x i ≠ 0 := prod_ne_zero_iff.2 fun i _ => hx i
    positivity
  -- Step 2: at `w_k = ∑_j c_j (j+1)^{k+1}` with positive integers `c_0, …, c_r`: repeat `j+1` `c_j` times.
  have step2 : ∀ c : Fin (r + 1) → ℕ, (∀ j, 0 < c j) →
      MvPolynomial.eval (fun k : Fin r => ∑ j, (c j : ℚ) * ((j : ℚ) + 1) ^ ((k : ℕ) + 1)) (T r) =
        r ! * MvPolynomial.eval (fun k => ∑ j, (c j : ℚ) * ((j : ℚ) + 1) ^ (k + 1)) (U r) := by
    intro c hc
    let ι := Σ j : Fin (r + 1), Fin (c j)
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    have hs : ∀ k : ℕ, ∑ i, (((e i).1 : ℚ) + 1) ^ (k + 1) = ∑ j, (c j : ℚ) * ((j : ℚ) + 1) ^ (k + 1) := by
      intro k
      rw [Equiv.sum_comp e (fun y : ι => ((y.1 : ℚ) + 1) ^ (k + 1)), Fintype.sum_sigma]
      simp
    have : Nonempty ι := ⟨⟨0, ⟨0, hc 0⟩⟩⟩
    have h := step1 _ Fintype.card_pos (fun i => ((e i).1 : ℚ) + 1) fun i => by positivity
    simpa only [hs] using h
  -- Step 3: both sides are polynomials in `c`, so the equality holds for all rational `c`.
  have step3 : ∀ c : Fin (r + 1) → ℚ,
      MvPolynomial.eval (fun k : Fin r => ∑ j, c j * ((j : ℚ) + 1) ^ ((k : ℕ) + 1)) (T r) =
        r ! * MvPolynomial.eval (fun k => ∑ j, c j * ((j : ℚ) + 1) ^ (k + 1)) (U r) := by
    let L : ℕ → MvPolynomial (Fin (r + 1)) ℚ := fun k =>
      ∑ j : Fin (r + 1), MvPolynomial.X j * MvPolynomial.C (((j : ℚ) + 1) ^ (k + 1))
    have hL : ∀ c k, MvPolynomial.eval c (L k) = ∑ j, c j * ((j : ℚ) + 1) ^ (k + 1) := by
      intro c k; simp [L]
    have key : MvPolynomial.bind₁ (fun k : Fin r => L k) (T r) =
        MvPolynomial.C (r ! : ℚ) * MvPolynomial.bind₁ L (U r) := by
      refine MvPolynomial.funext_set (fun _ => Set.range fun n : ℕ => ((n + 1 : ℕ) : ℚ))
        (fun _ => Set.infinite_range_of_injective ?_) fun c hc => ?_
      · intro a b hab; simpa using hab
      · choose n hn using fun j => hc j (Set.mem_univ j)
        have h := step2 (fun j => n j + 1) fun j => Nat.succ_pos _
        have hn' : ∀ j, ((n j + 1 : ℕ) : ℚ) = c j := hn
        simp only [hn'] at h
        rw [map_mul, MvPolynomial.eval_C, eval_bind₁, eval_bind₁]
        simpa only [hL] using h
    intro c
    have h := congrArg (MvPolynomial.eval c) key
    rw [map_mul, MvPolynomial.eval_C, eval_bind₁, eval_bind₁] at h
    simpa only [hL] using h
  -- Step 4: every `w_0, …, w_r` has this form (Vandermonde).
  let V : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ := Matrix.vandermonde fun j => (j : ℚ) + 1
  have hV : IsUnit V.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
    intro a b hab
    exact Fin.ext (by exact_mod_cast add_right_cancel hab)
  let c' : Fin (r + 1) → ℚ := Matrix.vecMul (fun k : Fin (r + 1) => w k) V⁻¹
  have hc' : Matrix.vecMul c' V = fun k : Fin (r + 1) => w k := by
    simp only [c']
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hV, Matrix.vecMul_one]
  have hw : ∀ k < r + 1, ∑ j : Fin (r + 1), c' j / ((j : ℚ) + 1) * ((j : ℚ) + 1) ^ (k + 1) = w k := by
    intro k hk
    have := congrFun hc' ⟨k, hk⟩
    simp only [Matrix.vecMul, dotProduct, V, Matrix.vandermonde_apply] at this
    rw [← this]
    refine sum_congr rfl fun j _ => ?_
    have : (j : ℚ) + 1 ≠ 0 := by positivity
    rw [pow_succ]; field_simp
  have h := step3 fun j => c' j / ((j : ℚ) + 1)
  rw [eval_U_congr r (w := w) fun k hk => hw k (by omega)] at h
  rw [← h]
  congr 2
  ext k; exact (hw k (by omega)).symm

/-- Fel's polynomials exist and are unique. -/
theorem existsUnique_isFelT : ∃! T : ∀ r, MvPolynomial (Fin r) ℚ, IsFelT T := by
  let T0 : ∀ r, MvPolynomial (Fin r) ℚ := fun r => MvPolynomial.C (r ! : ℚ) *
    MvPolynomial.bind₁ (fun k => if h : k < r then MvPolynomial.X ⟨k, h⟩ else 0) (U r)
  have hT0 : IsFelT T0 := by
    intro r m hm x
    rw [felP_eq hm, Tsigma_eq, map_mul, MvPolynomial.eval_C, eval_bind₁]
    congr 2
    refine eval_U_congr r fun k hk => ?_
    simp [hk]
  refine ⟨T0, hT0, fun T hT => ?_⟩
  funext r
  refine MvPolynomial.funext fun w => ?_
  have h1 := hT.eval_eq r fun k => if h : k < r then w ⟨k, h⟩ else 0
  have h2 := hT0.eval_eq r fun k => if h : k < r then w ⟨k, h⟩ else 0
  simpa using h1.trans h2.symm

/-! ## Fel's conjecture in its original form -/

/-- **Conjecture 1 of arXiv:2012.13357** (equations (5), (22), (23), (27)).
`S` is the numerical semigroup generated by `d_1, …, d_m`, its Hilbert numerator is
`1 + ∑ (-1)^{h i} z^{s i}` (`s i` a syzygy degree, `h i` its homological degree), `T` are Fel's
universal polynomials. -/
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
              (T (p + 1))) := by
  let Q : Polynomial ℤ := 1 + ∑ i, (-1) ^ h i * Polynomial.X ^ s i
  have hQ : (prodPoly d : ℤ⟦X⟧) * hilbertSeries S = Q := by
    rw [hH, ← Polynomial.coeToPowerSeries.ringHom_apply]
    simp only [Q, map_add, map_one, map_sum, map_mul, map_pow, map_neg]
    simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  have hC : altSum Q (m + p) = ∑ i, (-1) ^ (h i + 1) * (s i : ℚ) ^ (m + p) := by
    have hf : ((m + p)! : ℚ) ≠ 0 := by positivity
    have h1 := coeff_aeval_exp_altSum Q (n := m + p) (by omega)
    rw [eq_div_iff hf] at h1
    rw [← h1]
    simp only [Q, map_add, map_one, map_sum, map_mul, map_pow, map_neg, Polynomial.aeval_X, coeff_one,
      ite_eq_right (show m + p ≠ 0 by omega), zero_add, neg_mul, sum_mul, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [exp_pow, show ((-1 : ℚ⟦X⟧) ^ h i) = C ((-1) ^ h i) by simp, coeff_C_mul, coeff_rescale_exp]
    field_simp; ring
  have hF := fel_formula S hS hm d hd hgcd hgen Q hQ p
  simp only [Tsigma_eq, Tdelta_eq] at hF
  have e1 : ∀ r, (r ! : ℚ) * MvPolynomial.eval (fun k => ∑ i, (d i : ℚ) ^ (k + 1)) (U r) =
      MvPolynomial.eval (fun k : Fin r => ∑ i, (d i : ℚ) ^ ((k : ℕ) + 1)) (T r) := fun r =>
    (hT.eval_eq r fun k => ∑ i, (d i : ℚ) ^ (k + 1)).symm
  have e2 : ((p + 1)! : ℚ) *
      MvPolynomial.eval (fun k => (∑ i, (d i : ℚ) ^ (k + 1) - 1) / 2 ^ (k + 1)) (U (p + 1)) =
      MvPolynomial.eval
              (fun k : Fin (p + 1) => (∑ i, (d i : ℚ) ^ ((k : ℕ) + 1) - 1) / 2 ^ ((k : ℕ) + 1))
        (T (p + 1)) := (hT.eval_eq (p + 1) fun k => (∑ i, (d i : ℚ) ^ (k + 1) - 1) / 2 ^ (k + 1)).symm
  simp only [e1, e2] at hF
  rw [← hF, K, hC]
  have hπ : (∏ i, (d i : ℚ)) ≠ 0 := prod_ne_zero_iff.2 fun i _ => by exact_mod_cast (hd i).ne'
  have hf : ((m + p)! : ℚ) ≠ 0 := by positivity
  have hp : (p ! : ℚ) ≠ 0 := by positivity
  have hs : ((-1 : ℚ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; simp
  field_simp
  linear_combination (-∑ i, (-1 : ℚ) ^ (h i + 1) * (s i : ℚ) ^ (m + p)) * hs

end Fel083
