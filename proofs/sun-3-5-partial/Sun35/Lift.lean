module

public import Mathlib

@[expose] public section

/-!
# The finite differential invariant and the lift from `p` to `p^2`

Section 2 of O. Babanskyy, *Sun's supercongruence for an Apéry-like sequence*,
aiXiv:2610.00155v3 (6 Oct 2026): Lemma 2.1, Proposition 2.2 and Theorem 2.3, for a general
integer sequence `v` with the recurrence of `v_n = C(2n,n) u_n`.
-/

open Polynomial Finset

namespace Sun35

section General

variable {R : Type*} [CommRing R]

/-- The Euler operator `θ = X d/dX`. -/
noncomputable def th (F : R[X]) : R[X] := X * derivative F

@[simp] lemma th_add (F G : R[X]) : th (F + G) = th F + th G := by simp [th, mul_add]
@[simp] lemma th_sub (F G : R[X]) : th (F - G) = th F - th G := by simp [th, mul_sub]
@[simp] lemma th_neg (F : R[X]) : th (-F) = -th F := by simp [th]
lemma th_mul (F G : R[X]) : th (F * G) = th F * G + F * th G := by
  simp only [th, derivative_mul]; ring
@[simp] lemma th_C (r : R) : th (C r) = 0 := by simp [th]
@[simp] lemma th_X : th (X : R[X]) = X := by simp [th]
@[simp] lemma th_one : th (1 : R[X]) = 0 := by simp [th]
@[simp] lemma th_ofNat (n : ℕ) [n.AtLeastTwo] : th (OfNat.ofNat n : R[X]) = 0 := by simp [th]
lemma th_sq (F : R[X]) : th (F ^ 2) = 2 * F * th F := by rw [sq, th_mul]; ring

lemma th_C_mul_X_pow (r : R) (n : ℕ) : th (C r * X ^ n) = C (r * n) * X ^ n := by
  simp only [th, derivative_C_mul_X_pow]
  cases n with
  | zero => simp
  | succ n => simp only [Nat.add_sub_cancel]; ring

lemma th_map {S : Type*} [CommRing S] (f : R →+* S) (F : R[X]) : (th F).map f = th (F.map f) := by
  simp [th, derivative_map]

lemma coeff_th (F : R[X]) (n : ℕ) : (th F).coeff n = n * F.coeff n := by
  cases n with
  | zero => simp [th]
  | succ n => simp only [th, coeff_X_mul, coeff_derivative]; push_cast; ring

lemma eval_zero_th (F : R[X]) : (th F).eval 0 = 0 := by simp [th]

variable (a b c : R)

/-- `D(t) = 1 - 4 a t + 16 c t^2`. -/
noncomputable def Dp : R[X] := 1 - C (4 * a) * X + C (16 * c) * X ^ 2

/-- The operator `L` of (2.4), in the expanded form (2.5). -/
noncomputable def Lop (F : R[X]) : R[X] :=
  Dp a c * th (th (th F)) + (C (-6 * a) * X + C (48 * c) * X ^ 2) * th (th F)
    + (C (-2 * (a + 2 * b)) * X + C (44 * c) * X ^ 2) * th F
    + (C (-2 * b) * X + C (12 * c) * X ^ 2) * F

/-- The quadratic invariant `I` of (2.6). -/
noncomputable def Iop (F : R[X]) : R[X] :=
  Dp a c * (2 * F * th (th F) - th F ^ 2) + th (Dp a c) * F * th F
    + (C (-4 * b) * X + C (12 * c) * X ^ 2) * F ^ 2

lemma th_Dp : th (Dp a c) = C (-4 * a) * X + C (32 * c) * X ^ 2 := by
  have h2 : th (C (16 * c) * X ^ 2 : R[X]) = C (16 * c * 2) * X ^ 2 := by
    simpa using th_C_mul_X_pow (16 * c) 2
  have h1 : th (C (4 * a) * X : R[X]) = C (4 * a) * X := by
    simpa using th_C_mul_X_pow (4 * a) 1
  simp only [Dp, th_add, th_sub, th_one, h1, h2]
  simp only [map_mul, map_neg, map_ofNat]; ring

lemma th_Dp2 : th (C (-4 * a) * X + C (32 * c) * X ^ 2 : R[X]) =
    C (-4 * a) * X + C (64 * c) * X ^ 2 := by
  have h2 : th (C (32 * c) * X ^ 2 : R[X]) = C (32 * c * 2) * X ^ 2 := by
    simpa using th_C_mul_X_pow (32 * c) 2
  have h1 : th (C (-4 * a) * X : R[X]) = C (-4 * a) * X := by
    simpa using th_C_mul_X_pow (-4 * a) 1
  simp only [th_add, h1, h2]
  simp only [map_mul, map_neg, map_ofNat]; ring

lemma th_E : th (C (-4 * b) * X + C (12 * c) * X ^ 2 : R[X]) =
    C (-4 * b) * X + C (24 * c) * X ^ 2 := by
  have h2 : th (C (12 * c) * X ^ 2 : R[X]) = C (12 * c * 2) * X ^ 2 := by
    simpa using th_C_mul_X_pow (12 * c) 2
  have h1 : th (C (-4 * b) * X : R[X]) = C (-4 * b) * X := by
    simpa using th_C_mul_X_pow (-4 * b) 1
  simp only [th_add, h1, h2]
  simp only [map_mul, map_neg, map_ofNat]; ring

/-- Lemma 2.1: `θ I(Y) = 2 Y L Y`. -/
theorem th_Iop (F : R[X]) : th (Iop a b c F) = 2 * F * Lop a b c F := by
  have hD := th_Dp a c
  have hD2 := th_Dp2 a c
  have hE := th_E b c
  have h2 : th (2 : R[X]) = 0 := by simp [th]
  simp only [Iop, Lop, th_add, th_sub, th_mul, th_sq, hD, hD2, hE, h2]
  simp only [Dp, map_mul, map_neg, map_add, map_ofNat]
  ring

/-- `L` on a monomial. -/
lemma Lop_monomial (r : R) (n : ℕ) :
    Lop a b c (C r * X ^ n) = C (r * n ^ 3) * X ^ n
      + C (-2 * (2 * n + 1) * (a * n ^ 2 + a * n + b) * r) * X ^ (n + 1)
      + C (4 * c * (n + 1) * (2 * n + 1) * (2 * n + 3) * r) * X ^ (n + 2) := by
  simp only [Lop, Dp, th_C_mul_X_pow]
  simp only [map_mul, map_neg, map_add, map_sub, map_ofNat, map_natCast, map_one, map_pow]
  ring

lemma Lop_add (F G : R[X]) : Lop a b c (F + G) = Lop a b c F + Lop a b c G := by
  simp only [Lop, th_add]; ring

lemma Lop_map {S : Type*} [CommRing S] (f : R →+* S) (F : R[X]) :
    (Lop a b c F).map f = Lop (f a) (f b) (f c) (F.map f) := by
  simp [Lop, Dp, ← th_map, Polynomial.map_add, Polynomial.map_mul, map_ofNat f]

lemma Dp_map {S : Type*} [CommRing S] (f : R →+* S) :
    (Dp a c).map f = Dp (f a) (f c) := by
  simp only [Dp, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    map_C, map_X, Polynomial.map_one, map_mul, map_ofNat, Polynomial.map_ofNat]

lemma Iop_map {S : Type*} [CommRing S] (f : R →+* S) (F : R[X]) :
    (Iop a b c F).map f = Iop (f a) (f b) (f c) (F.map f) := by
  simp only [Iop, th_Dp]
  simp [Dp, ← th_map, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, map_ofNat f]

/-- The three iterated Euler operators in ordinary derivatives. -/
lemma th_three (F : R[X]) :
    th (th (th F)) = X * derivative F + 3 * X ^ 2 * derivative^[2] F
      + X ^ 3 * derivative^[3] F := by
  simp only [th, derivative_mul, derivative_X, Function.iterate_succ_apply',
    Function.iterate_zero_apply]
  simp; ring

lemma th_two (F : R[X]) :
    th (th F) = X * derivative F + X ^ 2 * derivative^[2] F := by
  simp only [th, derivative_mul, derivative_X, Function.iterate_succ_apply',
    Function.iterate_zero_apply]
  ring

/-- `L` in ordinary derivatives: the leading coefficient is `X^3 D`. -/
lemma Lop_deriv (F : R[X]) : ∃ Q2 Q1 Q0 : R[X],
    Lop a b c F = X ^ 3 * Dp a c * derivative^[3] F + Q2 * derivative^[2] F
      + Q1 * derivative F + Q0 * F := by
  refine ⟨3 * X ^ 2 * Dp a c + (C (-6 * a) * X + C (48 * c) * X ^ 2) * X ^ 2,
    X * Dp a c + (C (-6 * a) * X + C (48 * c) * X ^ 2) * X
      + (C (-2 * (a + 2 * b)) * X + C (44 * c) * X ^ 2) * X,
    C (-2 * b) * X + C (12 * c) * X ^ 2, ?_⟩
  rw [Lop, th_three, th_two]
  simp only [th]
  ring

end General

section Multiplicity

/-- A zero of a nonzero polynomial of small degree, annihilated by an operator whose
leading coefficient does not vanish there, is at most a double zero
(proof of Theorem 2.3, second paragraph). -/
theorem not_triple_root {K : Type*} [Field K] (F D Q2 Q1 Q0 : K[X]) (A : K) (M : ℕ)
    (hF : F ≠ 0) (hdeg : F.natDegree ≤ M) (h2M : 2 ≤ M)
    (hM : ∀ m : ℕ, 1 ≤ m → m ≤ M → (m : K) ≠ 0)
    (hA : A ≠ 0) (hDA : D.eval A ≠ 0)
    (hL : X ^ 3 * D * derivative^[3] F + Q2 * derivative^[2] F + Q1 * derivative F + Q0 * F = 0)
    (h0 : F.eval A = 0) (h1 : (derivative F).eval A = 0)
    (h2 : (derivative^[2] F).eval A = 0) : False := by
  set m := F.rootMultiplicity A with hm
  have hnz : ∀ j ≤ M, j ≠ 0 → (j : K) ∈ nonZeroDivisors K := fun j hj hj0 =>
    mem_nonZeroDivisors_of_ne_zero (hM j (Nat.one_le_iff_ne_zero.mpr hj0) hj)
  -- m ≤ natDegree F ≤ M
  have hmdeg : m ≤ M := by
    have hdvd := pow_rootMultiplicity_dvd F A
    have := natDegree_le_of_dvd hdvd hF
    rw [natDegree_pow, natDegree_X_sub_C, mul_one] at this
    omega
  have hm3 : 2 < m := by
    apply lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors' hF
    · intro j hj
      interval_cases j
      · simpa using h0
      · simpa using h1
      · simpa using h2
    · intro j hj hj0; exact hnz j (by omega) hj0
  -- the third derivative is not zero
  have hF3 : derivative^[3] F ≠ 0 := by
    intro h3
    have : m < m := by
      apply lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors' hF
      · intro j hj
        rcases Nat.lt_or_ge j 3 with hj3 | hj3
        · interval_cases j
          · simpa using h0
          · simpa using h1
          · simpa using h2
        · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj3
          rw [add_comm, Function.iterate_add_apply, h3]
          simp [iterate_derivative_zero]
      · intro j hj hj0; exact hnz j (by omega) hj0
    omega
  -- multiplicities of the derivatives
  have r1 : (derivative F).rootMultiplicity A = m - 1 :=
    derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors h0 (hnz m hmdeg (by omega))
  have r2 : (derivative^[2] F).rootMultiplicity A = m - 2 := by
    have hroot : (derivative F).IsRoot A := h1
    have := derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors hroot
      (by rw [r1]; exact hnz (m - 1) (by omega) (by omega))
    rw [Function.iterate_succ_apply', Function.iterate_one, this, r1]; omega
  have r3 : (derivative^[3] F).rootMultiplicity A = m - 3 := by
    have hroot : (derivative^[2] F).IsRoot A := h2
    have := derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors hroot
      (by rw [r2]; exact hnz (m - 2) (by omega) (by omega))
    rw [Function.iterate_succ_apply', this, r2]; omega
  -- (X - A)^(m-2) divides the leading term
  have d0 : (X - C A) ^ (m - 2) ∣ F :=
    (pow_dvd_pow _ (by omega)).trans (pow_rootMultiplicity_dvd F A)
  have d1 : (X - C A) ^ (m - 2) ∣ derivative F := by
    have := pow_rootMultiplicity_dvd (derivative F) A
    rw [r1] at this
    exact (pow_dvd_pow _ (by omega)).trans this
  have d2 : (X - C A) ^ (m - 2) ∣ derivative^[2] F := by
    have := pow_rootMultiplicity_dvd (derivative^[2] F) A
    rwa [r2] at this
  have hlead : X ^ 3 * D * derivative^[3] F = -(Q2 * derivative^[2] F + Q1 * derivative F + Q0 * F) := by
    linear_combination hL
  have dl : (X - C A) ^ (m - 2) ∣ X ^ 3 * D * derivative^[3] F := by
    rw [hlead]
    exact (((d2.mul_left _).add (d1.mul_left _)).add (d0.mul_left _)).neg_right
  have hD0 : D ≠ 0 := by rintro rfl; simp at hDA
  have hX3 : (X ^ 3 : K[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  have hne : X ^ 3 * D * derivative^[3] F ≠ 0 := mul_ne_zero (mul_ne_zero hX3 hD0) hF3
  have hle := (le_rootMultiplicity_iff hne).mpr dl
  rw [rootMultiplicity_mul hne, rootMultiplicity_mul (mul_ne_zero hX3 hD0), r3,
    rootMultiplicity_eq_zero (by simp [hA]), rootMultiplicity_eq_zero hDA] at hle
  omega

end Multiplicity

section Integer

variable (a b c : ℤ) (v : ℕ → ℤ)

/-- The truncation `U_N = ∑_{n ≤ N} v_n X^n`. -/
noncomputable def U (N : ℕ) : ℤ[X] := ∑ n ∈ range (N + 1), C (v n) * X ^ n

lemma coeff_U (N n : ℕ) : (U v N).coeff n = if n ≤ N then v n else 0 := by
  simp only [U, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Nat.lt_succ_iff]

/-- The recurrence (2.3) of `v_n = C(2n,n) u_n`, written at `n = N + 1`. -/
def VRec : Prop := ∀ N : ℕ, ((N : ℤ) + 1) ^ 3 * v (N + 1) =
  2 * (2 * N + 1) * (a * N * (N + 1) + b) * v N - 4 * c * N * (2 * N - 1) * (2 * N + 1) * v (N - 1)

/-- The residual of the truncation, equation (2.7), for every `N`. -/
theorem Lop_U (hrec : VRec a b c v) (N : ℕ) :
    Lop a b c (U v N) =
      C (-2 * (2 * N + 1) * (a * N * (N + 1) + b) * v N
          + 4 * c * N * (2 * N - 1) * (2 * N + 1) * v (N - 1)) * X ^ (N + 1)
      + C (4 * c * (N + 1) * (2 * N + 1) * (2 * N + 3) * v N) * X ^ (N + 2) := by
  induction N with
  | zero =>
    simp only [U, zero_add, range_one, sum_singleton, pow_zero, mul_one]
    have := Lop_monomial a b c (v 0) 0
    simp only [pow_zero, mul_one] at this
    rw [this]
    simp only [CharP.cast_eq_zero, map_mul, map_add, map_neg, map_ofNat, map_pow, map_zero,
      map_sub, map_one, zero_add, pow_one]
    ring
  | succ N ih =>
    have hU : U v (N + 1) = U v N + C (v (N + 1)) * X ^ (N + 1) := by
      simp [U, sum_range_succ _ (N + 1)]
    rw [hU, Lop_add, ih, Lop_monomial]
    have h := congrArg C (hrec N)
    simp only [Nat.add_sub_cancel]
    push_cast
    simp only [map_mul, map_add, map_neg, map_ofNat, map_pow, map_sub, map_one, map_natCast] at h ⊢
    linear_combination (X ^ (N + 1) : ℤ[X]) * h

/-- Proposition 2.2: `I(U_{p-1}) ≡ 0 (mod p^2)`, coefficientwise. Here `p = N + 1`. -/
theorem Iop_U_dvd (hrec : VRec a b c v) (hv0 : v 0 = 1) (N : ℕ) (hp : (N + 1).Prime)
    (hpv : ((N : ℤ) + 1) ∣ v N) (n : ℕ) :
    ((N : ℤ) + 1) ^ 2 ∣ (Iop a b c (U v N)).coeff n := by
  set p : ℤ := (N : ℤ) + 1 with hpdef
  obtain ⟨e, he⟩ := hpv
  have hkey := congrArg (fun F => F.coeff n) (th_Iop a b c (U v N))
  rw [coeff_th, Lop_U a b c v hrec N] at hkey
  have e1 : -2 * (2 * (N : ℤ) + 1) * (a * N * (N + 1) + b) * v N
      + 4 * c * N * (2 * N - 1) * (2 * N + 1) * v (N - 1) = -(p ^ 3 * v (N + 1)) := by
    rw [hpdef]; linear_combination hrec N
  rw [e1] at hkey
  have hcoeff : (2 * U v N * (C (-(p ^ 3 * v (N + 1))) * X ^ (N + 1)
      + C (4 * c * (N + 1) * (2 * N + 1) * (2 * N + 3) * v N) * X ^ (N + 2))).coeff n
      = (if N + 1 ≤ n then 2 * (-(p ^ 3 * v (N + 1))) * (U v N).coeff (n - (N + 1)) else 0)
        + (if N + 2 ≤ n then 2 * (4 * c * (N + 1) * (2 * N + 1) * (2 * N + 3) * v N)
            * (U v N).coeff (n - (N + 2)) else 0) := by
    have : 2 * U v N * (C (-(p ^ 3 * v (N + 1))) * X ^ (N + 1)
        + C (4 * c * (N + 1) * (2 * N + 1) * (2 * N + 3) * v N) * X ^ (N + 2))
        = C (2 * (-(p ^ 3 * v (N + 1)))) * U v N * X ^ (N + 1)
          + C (2 * (4 * c * (N + 1) * (2 * N + 1) * (2 * N + 3) * v N)) * U v N * X ^ (N + 2) := by
      simp only [map_mul, map_ofNat]; ring
    rw [this, coeff_add, coeff_mul_X_pow', coeff_mul_X_pow', coeff_C_mul, coeff_C_mul]
  rw [hcoeff] at hkey
  have hp0 : p ≠ 0 := by positivity
  have hpp : Prime p := by
    rw [hpdef]; exact_mod_cast Nat.prime_iff_prime_int.mp hp
  have hN1 : 1 ≤ N := by have := hp.two_le; omega
  -- case analysis on n
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    rw [coeff_zero_eq_eval_zero]
    simp [Iop, eval_zero_th]
  rcases Nat.lt_or_ge (2 * (N + 1)) n with hbig | hsmall
  · -- beyond degree 2p every term vanishes
    have c1 : (U v N).coeff (n - (N + 1)) = 0 := by rw [coeff_U, if_neg (by omega)]
    have c2 : (U v N).coeff (n - (N + 2)) = 0 := by rw [coeff_U, if_neg (by omega)]
    rw [c1, c2] at hkey
    simp only [mul_zero, ite_self, add_zero] at hkey
    have : (Iop a b c (U v N)).coeff n = 0 := by
      have hn : (n : ℤ) ≠ 0 := by exact_mod_cast hnpos.ne'
      exact (mul_eq_zero.mp hkey).resolve_left hn
    rw [this]; exact dvd_zero _
  rcases eq_or_ne n (N + 1) with hnp | hnp
  · -- degree p
    subst hnp
    rw [if_pos le_rfl, if_neg (by omega), Nat.sub_self, coeff_U, if_pos (Nat.zero_le _), hv0]
      at hkey
    have : (Iop a b c (U v N)).coeff (N + 1) = p ^ 2 * (-2 * v (N + 1)) := by
      have h' : p * (Iop a b c (U v N)).coeff (N + 1) = p * (p ^ 2 * (-2 * v (N + 1))) := by
        rw [hpdef]; push_cast at hkey ⊢; linear_combination hkey
      exact mul_left_cancel₀ hp0 h'
    rw [this]; exact dvd_mul_right _ _
  rcases eq_or_ne n (2 * (N + 1)) with hn2 | hn2
  · -- degree 2p
    subst hn2
    rw [if_pos (by omega), if_pos (by omega), coeff_U, coeff_U, if_neg (by omega),
      if_pos (by omega), show 2 * (N + 1) - (N + 2) = N by omega] at hkey
    have : (Iop a b c (U v N)).coeff (2 * (N + 1)) =
        p ^ 2 * (4 * c * (2 * N + 1) * (2 * N + 3) * e * e) := by
      have h' : (2 * p) * (Iop a b c (U v N)).coeff (2 * (N + 1)) =
          (2 * p) * (p ^ 2 * (4 * c * (2 * N + 1) * (2 * N + 3) * e * e)) := by
        rw [he] at hkey; rw [hpdef]; push_cast at hkey ⊢; linear_combination hkey
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hp0) h'
    rw [this]; exact dvd_mul_right _ _
  · -- 0 < n < 2p, n ≠ p: n is prime to p
    have hcop : IsCoprime (n : ℤ) (p ^ 2) := by
      apply IsCoprime.pow_right
      rw [hpdef, show ((N : ℤ) + 1) = ((N + 1 : ℕ) : ℤ) by push_cast; ring, Int.isCoprime_iff_gcd_eq_one]
      rw [Int.gcd_natCast_natCast]
      apply Nat.Coprime.symm
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      rintro ⟨k, hk⟩
      rcases k with _ | _ | _ | k
      · omega
      · omega
      · omega
      · simp only [Nat.mul_add, Nat.mul_one] at hk
        omega
    apply hcop.symm.dvd_of_dvd_mul_left
    rw [hkey]
    apply dvd_add
    · split_ifs
      · exact ⟨-(2 * p * v (N + 1) * (U v N).coeff (n - (N + 1))), by ring⟩
      · exact dvd_zero _
    · split_ifs
      · rw [he]; exact ⟨2 * (4 * c * (2 * N + 1) * (2 * N + 3) * e) *
          (U v N).coeff (n - (N + 2)), by rw [hpdef]; ring⟩
      · exact dvd_zero _

/-- Theorem 2.3: at a parameter `t0` with `t0 D(t0)` prime to `p = N + 1`, a zero of
`U_{p-1}` modulo `p` is a zero modulo `p^2`. -/
theorem lift (hrec : VRec a b c v) (hv0 : v 0 = 1) (N : ℕ) (hp : (N + 1).Prime) (h3 : 3 < N + 1)
    (hpv : ((N : ℤ) + 1) ∣ v N) (t0 : ℤ)
    (hD : ¬ ((N : ℤ) + 1) ∣ t0 * (Dp a c).eval t0)
    (hU : ((N : ℤ) + 1) ∣ (U v N).eval t0) :
    ((N : ℤ) + 1) ^ 2 ∣ (U v N).eval t0 := by
  set p : ℤ := (N : ℤ) + 1 with hpdef
  have hpp : Prime p := by rw [hpdef]; exact_mod_cast Nat.prime_iff_prime_int.mp hp
  have : Fact (N + 1).Prime := ⟨hp⟩
  -- I(U)(t0) ≡ 0 (mod p^2)
  have hI : p ^ 2 ∣ (Iop a b c (U v N)).eval t0 := by
    obtain ⟨G, hG⟩ := (C_dvd_iff_dvd_coeff _ _).mpr (Iop_U_dvd a b c v hrec hv0 N hp hpv)
    rw [hG, eval_mul, eval_C]; exact dvd_mul_right _ _
  set U0 := (U v N).eval t0
  set U1 := (th (U v N)).eval t0
  set U2 := (th (th (U v N))).eval t0
  set D0 := (Dp a c).eval t0
  set T0 := (th (Dp a c)).eval t0
  have hIeval : (Iop a b c (U v N)).eval t0 =
      D0 * (2 * U0 * U2 - U1 ^ 2) + T0 * U0 * U1 + (-4 * b * t0 + 12 * c * t0 ^ 2) * U0 ^ 2 := by
    simp [Iop, U0, U1, U2, D0, T0]
  -- reduction modulo p
  let φ := Int.castRingHom (ZMod (N + 1))
  set F := (U v N).map φ with hFdef
  set A : ZMod (N + 1) := (t0 : ZMod (N + 1)) with hAdef
  have hcast : ∀ z : ℤ, (z : ZMod (N + 1)) = 0 ↔ p ∣ z := by
    intro z; rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rfl
  have evF : ∀ G : ℤ[X], ((G.map φ).eval A) = ((G.eval t0 : ℤ) : ZMod (N + 1)) := by
    intro G; rw [hAdef, eval_intCast_map]; rfl
  have hA : A ≠ 0 := by
    intro h; apply hD; rw [hAdef, hcast] at h; exact h.mul_right _
  have hDA : (Dp (φ a) (φ c)).eval A ≠ 0 := by
    rw [← Dp_map, evF]; intro h; apply hD; exact ((hcast _).mp h).mul_left _
  have hF0 : F.eval A = 0 := by rw [evF, hcast]; exact hU
  have hI0 : (Iop (φ a) (φ b) (φ c) F).eval A = 0 := by
    rw [← Iop_map, evF, hcast]; exact (dvd_pow_self p two_ne_zero).trans hI
  -- θF(A) = 0
  have hth1 : (th F).eval A = 0 := by
    have : (Iop (φ a) (φ b) (φ c) F).eval A =
        (Dp (φ a) (φ c)).eval A * (2 * F.eval A * (th (th F)).eval A - (th F).eval A ^ 2)
          + (th (Dp (φ a) (φ c))).eval A * F.eval A * (th F).eval A
          + (-4 * φ b * A + 12 * φ c * A ^ 2) * F.eval A ^ 2 := by
      simp [Iop]
    rw [hI0, hF0] at this
    have : (Dp (φ a) (φ c)).eval A * (th F).eval A ^ 2 = 0 := by linear_combination this
    exact pow_eq_zero_iff (n := 2) two_ne_zero |>.mp ((mul_eq_zero.mp this).resolve_left hDA)
  have hd1 : (derivative F).eval A = 0 := by
    have : (th F).eval A = A * (derivative F).eval A := by simp [th]
    rw [this] at hth1; exact (mul_eq_zero.mp hth1).resolve_left hA
  -- θ²F(A) ≠ 0
  have hLF : Lop (φ a) (φ b) (φ c) F = 0 := by
    rw [hFdef, ← Lop_map, Lop_U a b c v hrec N]
    have e1 : -2 * (2 * (N : ℤ) + 1) * (a * N * (N + 1) + b) * v N
        + 4 * c * N * (2 * N - 1) * (2 * N + 1) * v (N - 1) = -(p ^ 3 * v (N + 1)) := by
      rw [hpdef]; linear_combination hrec N
    rw [e1]
    have z1 : φ (-(p ^ 3 * v (N + 1))) = 0 := by
      rw [show φ _ = ((-(p ^ 3 * v (N + 1)) : ℤ) : ZMod (N + 1)) from rfl, hcast]
      exact ⟨-(p ^ 2 * v (N + 1)), by ring⟩
    have z2 : φ (4 * c * (N + 1) * (2 * N + 1) * (2 * N + 3) * v N) = 0 := by
      rw [show φ _ = ((4 * c * (N + 1) * (2 * N + 1) * (2 * N + 3) * v N : ℤ) : ZMod (N + 1))
        from rfl, hcast]
      exact ⟨4 * c * (2 * N + 1) * (2 * N + 3) * v N, by rw [hpdef]; ring⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X]
    rw [z1, z2]; simp
  have hF : F ≠ 0 := by
    intro h
    have := congrArg (fun G => G.coeff 0) h
    simp [hFdef, coeff_U, hv0] at this
  have hdeg : F.natDegree ≤ N := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    simp [hFdef, coeff_U, show ¬ k ≤ N by omega]
  have hM : ∀ m : ℕ, 1 ≤ m → m ≤ N → (m : ZMod (N + 1)) ≠ 0 := by
    intro m hm1 hmN h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hd2 : (derivative^[2] F).eval A ≠ 0 := by
    intro hd2
    obtain ⟨Q2, Q1, Q0, hQ⟩ := Lop_deriv (φ a) (φ b) (φ c) F
    rw [hLF] at hQ
    exact not_triple_root F (Dp (φ a) (φ c)) Q2 Q1 Q0 A N hF hdeg (by omega) hM hA hDA hQ.symm hF0 hd1 hd2
  have hU2 : ¬ p ∣ U2 := by
    rw [← hcast, ← evF, th_map, th_map, th_two]
    simp only [eval_add, eval_mul, eval_X, eval_pow, ← hFdef, hd1, mul_zero, zero_add]
    exact mul_ne_zero (pow_ne_zero _ hA) hd2
  have hU1 : p ∣ U1 := by
    rw [← hcast, ← evF, th_map, ← hFdef]; exact hth1
  have hD0 : ¬ p ∣ D0 := fun h => hD (h.mul_left _)
  -- final step
  obtain ⟨α, hα⟩ := hU
  obtain ⟨β, hβ⟩ := hU1
  rw [hIeval, hα, hβ] at hI
  have h2 : p ^ 2 ∣ p * (2 * D0 * U2 * α) := by
    have : D0 * (2 * (p * α) * U2 - (p * β) ^ 2) + T0 * (p * α) * (p * β)
        + (-4 * b * t0 + 12 * c * t0 ^ 2) * (p * α) ^ 2 =
        p * (2 * D0 * U2 * α) + p ^ 2 * (-(D0 * β ^ 2) + T0 * α * β
          + (-4 * b * t0 + 12 * c * t0 ^ 2) * α ^ 2) := by ring
    rw [this] at hI
    exact (dvd_add_left (dvd_mul_right _ _)).mp hI
  rw [pow_two] at h2
  have h3' := (mul_dvd_mul_iff_left (show p ≠ 0 by positivity)).mp h2
  have hp2 : ¬ p ∣ 2 := by
    intro h
    have := Int.le_of_dvd (by norm_num) h
    rw [hpdef] at this; omega
  have hα' : p ∣ α := by
    rcases hpp.dvd_or_dvd h3' with h | h
    · rcases hpp.dvd_or_dvd h with h | h
      · rcases hpp.dvd_or_dvd h with h | h
        · exact absurd h hp2
        · exact absurd h hD0
      · exact absurd h hU2
    · exact h
  rw [hα]; obtain ⟨γ, hγ⟩ := hα'; rw [hγ]; exact ⟨γ, by ring⟩

end Integer

end Sun35
