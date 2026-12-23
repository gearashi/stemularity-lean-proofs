/-
Problem 056 (STEMularity), TheoremDB P2662.
Algebra over an arbitrary field K:
* a monic quintic is irreducible iff it has no root and no monic quadratic factor;
* `x^2 + p x + q` divides `x^5 + a x^2 + b x + c` iff two explicit remainder
  coefficients vanish;
* the scaling `(a, b, c) ↦ (u^3 a, u^4 b, u^5 c)` (u ≠ 0) preserves irreducibility.
-/
module

public import Mathlib

@[expose] public section

open Polynomial

namespace Quintic056

variable {K : Type*} [Field K]

/-- The quintic `x^5 + a x^2 + b x + c`. -/
noncomputable def quint (a b c : K) : K[X] := X ^ 5 + C a * X ^ 2 + C b * X + C c

lemma natDegree_quint (a b c : K) : (quint a b c).natDegree = 5 := by
  unfold quint; compute_degree!

lemma monic_quint (a b c : K) : (quint a b c).Monic := by
  unfold quint; monicity!

lemma quint_ne_one (a b c : K) : quint a b c ≠ 1 := by
  intro h
  have := natDegree_quint a b c
  rw [h, natDegree_one] at this
  exact absurd this (by norm_num)

lemma eval_quint (a b c r : K) : (quint a b c).eval r = r ^ 5 + a * r ^ 2 + b * r + c := by
  simp [quint]

/-- Coefficient of `x` in the remainder of `quint a b c` modulo `x^2 + p x + q`. -/
def rem1 (a b p q : K) : K := p ^ 4 - 3 * p ^ 2 * q + q ^ 2 - a * p + b

/-- Constant term of the remainder of `quint a b c` modulo `x^2 + p x + q`. -/
def rem0 (a c p q : K) : K := p ^ 3 * q - 2 * p * q ^ 2 - a * q + c

/-- Division with remainder by `x^2 + p x + q`, written out. -/
lemma quint_divmod (a b c p q : K) :
    quint a b c =
      (X ^ 2 + C p * X + C q) * (X ^ 3 - C p * X ^ 2 + C (p ^ 2 - q) * X + C (2 * p * q - p ^ 3 + a))
        + (C (rem1 a b p q) * X + C (rem0 a c p q)) := by
  simp only [quint, rem1, rem0, map_sub, map_add, map_mul, map_pow, map_ofNat]
  ring

/-- The irreducibility criterion used throughout, in elementary terms. -/
def Good (a b c : K) : Prop :=
  (∀ r : K, r ^ 5 + a * r ^ 2 + b * r + c ≠ 0) ∧
    ∀ p q : K, ¬ (rem1 a b p q = 0 ∧ rem0 a c p q = 0)

lemma natDegree_quad (p q : K) : (X ^ 2 + C p * X + C q).natDegree = 2 := by
  compute_degree!

lemma monic_quad (p q : K) : (X ^ 2 + C p * X + C q).Monic := by
  monicity!

lemma quad_dvd_quint_iff (a b c p q : K) :
    (X ^ 2 + C p * X + C q) ∣ quint a b c ↔ rem1 a b p q = 0 ∧ rem0 a c p q = 0 := by
  constructor
  · intro h
    have h' : (X ^ 2 + C p * X + C q) ∣ (C (rem1 a b p q) * X + C (rem0 a c p q)) := by
      have hd := dvd_sub h (dvd_mul_right (X ^ 2 + C p * X + C q)
        (X ^ 3 - C p * X ^ 2 + C (p ^ 2 - q) * X + C (2 * p * q - p ^ 3 + a)))
      rwa [quint_divmod a b c p q, add_sub_cancel_left] at hd
    have hz : C (rem1 a b p q) * X + C (rem0 a c p q) = 0 := by
      apply eq_zero_of_dvd_of_natDegree_lt h'
      rw [natDegree_quad]
      have : (C (rem1 a b p q) * X + C (rem0 a c p q)).natDegree ≤ 1 := by compute_degree
      omega
    have h1 := congrArg (fun f : K[X] => f.coeff 1) hz
    have h0 := congrArg (fun f : K[X] => f.coeff 0) hz
    simp at h1 h0
    exact ⟨h1, h0⟩
  · rintro ⟨h1, h0⟩
    refine ⟨X ^ 3 - C p * X ^ 2 + C (p ^ 2 - q) * X + C (2 * p * q - p ^ 3 + a), ?_⟩
    rw [quint_divmod a b c p q, h1, h0]
    simp

/-- A monic polynomial of degree two is `x^2 + p x + q`. -/
lemma Monic.eq_quad {g : K[X]} (hg : g.Monic) (hd : g.natDegree = 2) :
    g = X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0) := by
  conv_lhs => rw [g.as_sum_range_C_mul_X_pow, hd]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h2 : g.coeff 2 = 1 := by rw [← hd]; exact hg.coeff_natDegree
  rw [h2]
  simp only [map_one, one_mul, pow_zero, mul_one, pow_one]
  ring

/-- Irreducibility of `x^5 + a x^2 + b x + c` in elementary terms. -/
theorem irreducible_quint_iff (a b c : K) : Irreducible (quint a b c) ↔ Good a b c := by
  rw [(monic_quint a b c).irreducible_iff_lt_natDegree_lt (quint_ne_one a b c),
    natDegree_quint]
  constructor
  · intro h
    refine ⟨fun r hr => ?_, fun p q hpq => ?_⟩
    · refine h (X - C r) (monic_X_sub_C r) (by simp) ?_
      rw [dvd_iff_isRoot, IsRoot, eval_quint]
      exact hr
    · refine h _ (monic_quad p q) (by rw [natDegree_quad]; decide) ?_
      exact (quad_dvd_quint_iff a b c p q).2 hpq
  · rintro ⟨hroot, hquad⟩ g hg hdeg hdvd
    have hdeg' : g.natDegree = 1 ∨ g.natDegree = 2 := by
      simp only [Finset.mem_Ioc] at hdeg
      omega
    rcases hdeg' with h1 | h2
    · have hgx := hg.eq_X_add_C h1
      rw [hgx, ← sub_neg_eq_add, ← map_neg C, dvd_iff_isRoot, IsRoot, eval_quint] at hdvd
      exact hroot _ hdvd
    · rw [Monic.eq_quad hg h2, quad_dvd_quint_iff] at hdvd
      exact hquad _ _ hdvd

lemma not_irreducible_of_root {a b c : K} (r : K) (h : r ^ 5 + a * r ^ 2 + b * r + c = 0) :
    ¬ Irreducible (quint a b c) := by
  rw [irreducible_quint_iff]
  exact fun hg => hg.1 r h

lemma not_irreducible_of_quad {a b c : K} (p q : K) (h1 : rem1 a b p q = 0)
    (h0 : rem0 a c p q = 0) : ¬ Irreducible (quint a b c) := by
  rw [irreducible_quint_iff]
  exact fun hg => hg.2 p q ⟨h1, h0⟩

/-- One direction of the scaling symmetry. -/
lemma Good.scale {a b c : K} (h : Good a b c) {u : K} (hu : u ≠ 0) :
    Good (u ^ 3 * a) (u ^ 4 * b) (u ^ 5 * c) := by
  obtain ⟨hroot, hquad⟩ := h
  refine ⟨fun r hr => ?_, fun p q hpq => ?_⟩
  · apply hroot (u⁻¹ * r)
    have e : (u⁻¹ * r) ^ 5 + a * (u⁻¹ * r) ^ 2 + b * (u⁻¹ * r) + c
        = (u⁻¹) ^ 5 * (r ^ 5 + u ^ 3 * a * r ^ 2 + u ^ 4 * b * r + u ^ 5 * c) := by
      field_simp
    rw [e, hr, mul_zero]
  · apply hquad (u⁻¹ * p) (u⁻¹ ^ 2 * q)
    obtain ⟨h1, h0⟩ := hpq
    constructor
    · have e : rem1 a b (u⁻¹ * p) (u⁻¹ ^ 2 * q) = (u⁻¹) ^ 4 * rem1 (u ^ 3 * a) (u ^ 4 * b) p q := by
        simp only [rem1]; field_simp
      rw [e, h1, mul_zero]
    · have e : rem0 a c (u⁻¹ * p) (u⁻¹ ^ 2 * q) = (u⁻¹) ^ 5 * rem0 (u ^ 3 * a) (u ^ 5 * c) p q := by
        simp only [rem0]; field_simp
      rw [e, h0, mul_zero]

/-- Scaling symmetry: `(a, b, c) ↦ (u^3 a, u^4 b, u^5 c)` preserves irreducibility. -/
theorem irreducible_scale_iff (a b c : K) {u : K} (hu : u ≠ 0) :
    Irreducible (quint (u ^ 3 * a) (u ^ 4 * b) (u ^ 5 * c)) ↔ Irreducible (quint a b c) := by
  rw [irreducible_quint_iff, irreducible_quint_iff]
  constructor
  · intro h
    have := h.scale (inv_ne_zero hu)
    have e3 : u⁻¹ ^ 3 * (u ^ 3 * a) = a := by field_simp
    have e4 : u⁻¹ ^ 4 * (u ^ 4 * b) = b := by field_simp
    have e5 : u⁻¹ ^ 5 * (u ^ 5 * c) = c := by field_simp
    rwa [e3, e4, e5] at this
  · intro h
    exact h.scale hu

end Quintic056
