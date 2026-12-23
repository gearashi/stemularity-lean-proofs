module

public import Mathlib

@[expose] public section

/-!
# Kourovka Notebook 14.72 (K. N. Ponomarev): the answer is no

Question. Let `X` be a regular algebraic variety over a field of arbitrary characteristic, and `G` a
finite cyclic group of automorphisms of `X`. Suppose that the fixed point variety `X^G` of `G` is a
regular hypersurface of `X` (of codimension 1). Is the quotient variety `X/G` regular?

The example here is affine 4-space over any field `k` of characteristic 2, with
`σ : t ↦ t, y ↦ y + t, z₁ ↦ z₁ + t² y, z₂ ↦ z₂ + t y (y² + t y)`, an automorphism of order 4.
The scheme of fixed points of `G = ⟨σ⟩` is the hyperplane `t = 0`, `G` acts freely outside it, and
`X/G` is singular at the image of the origin.

Main statements: `counterexample`, `kourovka_14_72_scheme`, `kourovka_14_72_reduced`.
Checked with Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
-/

noncomputable section

/-! ## Part: Curve -/

section
open MvPolynomial
namespace Kourovka1472
variable {k : Type} [Field k]

/-- If two algebra maps agree modulo `J` on the variables, they agree modulo `J`. -/
lemma sub_mem_of_vars {R : Type} [CommRing R] [Algebra k R] {n : ℕ} (J : Ideal R)
    (c c' : MvPolynomial (Fin n) k →ₐ[k] R) (h : ∀ i, c' (X i) - c (X i) ∈ J)
    (f : MvPolynomial (Fin n) k) : c' f - c f ∈ J := by
  have : (Ideal.Quotient.mkₐ k J).comp c' = (Ideal.Quotient.mkₐ k J).comp c := by
    apply MvPolynomial.algHom_ext
    intro i
    simpa [Ideal.Quotient.mk_eq_mk_iff_sub_mem] using h i
  have := DFunLike.congr_fun this f
  simpa [Ideal.Quotient.mk_eq_mk_iff_sub_mem] using this

/-- The coefficient of the variable `X i`. -/
def lin {n : ℕ} (i : Fin n) (f : MvPolynomial (Fin n) k) : k := constantCoeff (pderiv i f)

/-- First order expansion along two curves through the origin. -/
lemma taylor {R : Type} [CommRing R] [Algebra k R] {n : ℕ} (I J : Ideal R)
    (c c' : MvPolynomial (Fin n) k →ₐ[k] R) (hc : ∀ i, c (X i) ∈ I) (hc' : ∀ i, c' (X i) ∈ I)
    (hd : ∀ i, c' (X i) - c (X i) ∈ J) (f : MvPolynomial (Fin n) k) :
    (c' f - c f) - ∑ i, algebraMap k R (lin i f) * (c' (X i) - c (X i)) ∈ I * J := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have h1 : ∀ e : MvPolynomial (Fin n) k →ₐ[k] R, e (C a) = algebraMap k R a := fun e => by
      rw [← MvPolynomial.algebraMap_eq]; exact e.commutes a
    simp [h1, lin]
  | add p q hp hq =>
    have := (I * J).add_mem hp hq
    convert this using 1
    simp only [lin, map_add, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X p i hp =>
    have h1 : ∀ j : Fin n, lin j (p * X i) = if j = i then constantCoeff p else 0 := by
      intro j
      by_cases hj : j = i
      · subst hj; simp [lin, Derivation.leibniz]
      · simp [lin, Derivation.leibniz, pderiv_X_of_ne (Ne.symm hj), hj]
    have h2 : c' p - algebraMap k R (constantCoeff p) ∈ I := by
      have := sub_mem_of_vars I ((Algebra.ofId k R).comp (aeval (fun _ => (0 : k)))) c'
        (fun j => by simpa using hc' j) p
      simpa [Algebra.ofId_apply, constantCoeff_eq, MvPolynomial.aeval_zero'] using this
    have h3 : c' p - c p ∈ J := sub_mem_of_vars J c c' hd p
    have h4 : (c' p - algebraMap k R (constantCoeff p)) * (c' (X i) - c (X i)) ∈ I * J :=
      Ideal.mul_mem_mul h2 (hd i)
    have h5 : c (X i) * (c' p - c p) ∈ I * J := Ideal.mul_mem_mul (hc i) h3
    have := (I * J).add_mem h4 h5
    convert this using 1
    have h6 : ∑ j, algebraMap k R (lin j (p * X i)) *
        (c' (X j) - c (X j)) = algebraMap k R (constantCoeff p) * (c' (X i) - c (X i)) := by
      rw [Finset.sum_eq_single i]
      · rw [h1, if_pos rfl]
      · intro j _ hj; rw [h1, if_neg hj]; simp
      · simp
    rw [h6, map_mul, map_mul]; ring

/-- Substituting the polynomial variable for `X i` and `0` for the others. -/
def ax {n : ℕ} (i : Fin n) : MvPolynomial (Fin n) k →ₐ[k] Polynomial k :=
  aeval (fun j => if j = i then Polynomial.X else 0)

lemma ax_coeff_zero {n : ℕ} (i : Fin n) (f : MvPolynomial (Fin n) k) :
    (ax i f).coeff 0 = constantCoeff f := by
  have : (Polynomial.constantCoeff.comp (ax i).toRingHom : MvPolynomial (Fin n) k →+* k) =
      constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [ax]
    · intro j; by_cases h : j = i <;> simp [ax, h]
  simpa using DFunLike.congr_fun this f

lemma ax_coeff_one {n : ℕ} (i : Fin n) (f : MvPolynomial (Fin n) k) :
    (ax i f).coeff 1 = lin i f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [ax, lin]
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq, lin]
  | mul_X p j hp =>
    by_cases hj : j = i
    · subst hj
      have : ax (k := k) j (X j) = Polynomial.X := by simp [ax]
      rw [map_mul, this, Polynomial.coeff_mul_X, ax_coeff_zero]
      simp [lin, Derivation.leibniz]
    · have : ax (k := k) i (X j) = 0 := by simp [ax, hj]
      rw [map_mul, this]
      simp [lin, Derivation.leibniz, pderiv_X_of_ne hj]
end Kourovka1472
end

/-! ## Part: Dim -/

section
namespace Kourovka1472
/-- Going up: an integral extension does not lower the Krull dimension. -/
lemma ringKrullDim_le_of_integral (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] (hinj : Function.Injective (algebraMap A B)) :
    ringKrullDim A ≤ ringKrullDim B := by
  have key : ∀ l : LTSeries (PrimeSpectrum A), ∃ l' : LTSeries (PrimeSpectrum B),
      l'.length = l.length ∧ PrimeSpectrum.comap (algebraMap A B) l'.last = l.last := by
    intro l
    induction l using RelSeries.inductionOn' with
    | singleton x =>
      obtain ⟨Q, -, hQ, hQ'⟩ := Ideal.exists_ideal_over_prime_of_isIntegral x.asIdeal
        (⊥ : Ideal B) (by
          change Ideal.comap (algebraMap A B) ⊥ ≤ _
          rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp hinj]
          exact bot_le)
      exact ⟨RelSeries.singleton _ ⟨Q, hQ⟩, rfl, PrimeSpectrum.ext hQ'⟩
    | snoc p x hx ih =>
      obtain ⟨l', h1, h2⟩ := ih
      have hx' : p.last < x := hx
      obtain ⟨Q, hle, hQ, hQ'⟩ := Ideal.exists_ideal_over_prime_of_isIntegral x.asIdeal
        l'.last.asIdeal (by
          change Ideal.comap (algebraMap A B) _ ≤ _
          have := congrArg PrimeSpectrum.asIdeal h2
          rw [PrimeSpectrum.comap_asIdeal] at this
          rw [this]; exact hx'.le)
      have hlt : l'.last < (⟨Q, hQ⟩ : PrimeSpectrum B) := by
        refine lt_of_le_of_ne hle ?_
        intro h
        apply hx'.ne
        rw [← h2, h]
        exact PrimeSpectrum.ext hQ'
      refine ⟨l'.snoc ⟨Q, hQ⟩ hlt, by simp [h1], ?_⟩
      rw [RelSeries.last_snoc, RelSeries.last_snoc]
      exact PrimeSpectrum.ext hQ'
  refine iSup_le fun l => ?_
  obtain ⟨l', h1, -⟩ := key l
  rw [← h1]
  exact Order.LTSeries.length_le_krullDim l'
end Kourovka1472
end

/-! ## Part: Alg -/

section
open MvPolynomial

namespace Kourovka1472

variable (k : Type) [Field k]

/-- The coordinate ring of affine 4-space; the coordinates are `t, y, z₁, z₂`. -/
abbrev B := MvPolynomial (Fin 4) k

/-- `t ↦ t, y ↦ y + t, z₁ ↦ z₁ + t² y, z₂ ↦ z₂ + t y (y² + t y)`. -/
def sHom : B k →ₐ[k] B k :=
  aeval ![X 0, X 1 + X 0, X 2 + X 0 ^ 2 * X 1, X 3 + X 0 * X 1 * (X 1 ^ 2 + X 0 * X 1)]

@[simp] lemma s0 : sHom k (X 0) = X 0 := by simp [sHom]
@[simp] lemma s1 : sHom k (X 1) = X 1 + X 0 := by simp [sHom]
@[simp] lemma s2 : sHom k (X 2) = X 2 + X 0 ^ 2 * X 1 := by simp [sHom]
@[simp] lemma s3 : sHom k (X 3) = X 3 + X 0 * X 1 * (X 1 ^ 2 + X 0 * X 1) := by simp [sHom]

lemma ss0 : sHom k (sHom k (X 0)) = X 0 := by simp

section char2
variable [CharP k 2]

lemma two_eq : (2 : B k) = 0 := by
  have : (2 : k) = 0 := CharTwo.two_eq_zero
  rw [← map_ofNat (C : k →+* B k) 2, this, map_zero]

lemma ss1 : sHom k (sHom k (X 1)) = X 1 := by
  simp only [s1, map_add, s0]; linear_combination (X 0 : B k) * two_eq k
lemma ss2 : sHom k (sHom k (X 2)) = X 2 + X 0 ^ 3 := by
  simp only [s2, map_add, map_mul, map_pow, s0, s1]
  linear_combination ((X 0 : B k) ^ 2 * X 1) * two_eq k
lemma ss3 : sHom k (sHom k (X 3)) = X 3 + X 0 ^ 2 * (X 1 ^ 2 + X 0 * X 1) := by
  simp only [s3, map_add, map_mul, map_pow, s0, s1]
  ring_nf
  linear_combination
    (((X 0 : B k) * X 1 ^ 3 + 2 * X 0 ^ 2 * X 1 ^ 2 + 2 * X 0 ^ 3 * X 1 + X 0 ^ 4)) * two_eq k

lemma sHom_pow_four (f : B k) : sHom k (sHom k (sHom k (sHom k f))) = f := by
  have : ((sHom k).comp ((sHom k).comp ((sHom k).comp (sHom k)))) = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    fin_cases i
    · simp
    · change sHom k (sHom k (sHom k (sHom k (X 1)))) = X 1
      rw [ss1, ss1]
    · change sHom k (sHom k (sHom k (sHom k (X 2)))) = X 2
      rw [ss2, map_add, map_add, ss2, map_pow, map_pow, ss0]
      linear_combination ((X 0 : B k) ^ 3) * two_eq k
    · change sHom k (sHom k (sHom k (sHom k (X 3)))) = X 3
      rw [ss3]
      simp only [map_add, map_mul, map_pow, ss0, ss1, ss3]
      linear_combination ((X 0 : B k) ^ 2 * (X 1 ^ 2 + X 0 * X 1)) * two_eq k
  exact DFunLike.congr_fun this f

/-- The automorphism of affine 4-space. -/
def σ : B k ≃ₐ[k] B k :=
  AlgEquiv.ofAlgHom (sHom k) ((sHom k).comp ((sHom k).comp (sHom k)))
    (AlgHom.ext fun f => sHom_pow_four k f) (AlgHom.ext fun f => sHom_pow_four k f)

@[simp] lemma σ_apply (f : B k) : σ k f = sHom k f := rfl

lemma σ_sq (f : B k) : (σ k ^ 2) f = sHom k (sHom k f) := rfl

lemma orderOf_σ : orderOf (σ k) = 4 := by
  have := orderOf_eq_prime_pow (p := 2) (n := 1) (x := σ k) (by
    intro h
    have h2 := DFunLike.congr_fun h (X 2)
    rw [show 2 ^ 1 = 2 from rfl, σ_sq, ss2] at h2
    have h3 : (X 0 : B k) ^ 3 = 0 := left_eq_add.mp h2.symm
    exact X_ne_zero (0 : Fin 4) (pow_eq_zero_iff (by norm_num) |>.mp h3))
    (AlgEquiv.ext fun f => sHom_pow_four k f)
  simpa using this

/-- Invariant polynomials have no `y`, `z₁`, `z₂` terms. -/
lemma lin_one {f : B k} (hf : sHom k f = f) : lin 1 f = 0 := by
  let c : B k →ₐ[k] Polynomial k := aeval ![Polynomial.X, 0, 0, 0]
  let c' := c.comp (sHom k)
  have h0 : c (X 0) = Polynomial.X := by simp [c]
  have h1 : c (X 1) = 0 := by simp [c]
  have h2 : c (X 2) = 0 := by simp [c]
  have h3 : c (X 3) = 0 := by simp [c]
  have h0' : c' (X 0) = Polynomial.X := by simp [c', h0]
  have h1' : c' (X 1) = Polynomial.X := by simp [c', h0, h1]
  have h2' : c' (X 2) = 0 := by simp [c', h0, h1, h2]
  have h3' : c' (X 3) = 0 := by simp [c', h0, h1, h3]
  have := taylor (Ideal.span {Polynomial.X}) (Ideal.span {(Polynomial.X : Polynomial k)}) c c'
    (by intro i; fin_cases i <;> simp [h0, h1, h2, h3, Ideal.mem_span_singleton])
    (by intro i; fin_cases i <;> simp [h0', h1', h2', h3', Ideal.mem_span_singleton])
    (by intro i; fin_cases i <;>
      simp [h0, h1, h2, h3, h0', h1', h2', h3', Ideal.mem_span_singleton]) f
  have hc : c' f = c f := by simp [c', hf]
  rw [Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton, hc, Fin.sum_univ_four,
    h0, h1, h2, h3, h0', h1', h2', h3', ← pow_two, Polynomial.X_pow_dvd_iff] at this
  simpa using this 1 (by norm_num)

lemma lin_two {f : B k} (hf : sHom k f = f) : lin 2 f = 0 := by
  let c : B k →ₐ[k] Polynomial k := aeval ![Polynomial.X, 0, 0, 0]
  let c' := c.comp ((sHom k).comp (sHom k))
  have h0 : c (X 0) = Polynomial.X := by simp [c]
  have h1 : c (X 1) = 0 := by simp [c]
  have h2 : c (X 2) = 0 := by simp [c]
  have h3 : c (X 3) = 0 := by simp [c]
  have h0' : c' (X 0) = Polynomial.X := by simp [c', h0]
  have h1' : c' (X 1) = 0 := by simp only [c', AlgHom.comp_apply, ss1, h1]
  have h2' : c' (X 2) = Polynomial.X ^ 3 := by
    simp only [c', AlgHom.comp_apply, ss2, map_add, map_pow, h0, h2, zero_add]
  have h3' : c' (X 3) = 0 := by
    simp only [c', AlgHom.comp_apply, ss3, map_add, map_mul, map_pow, h0, h1, h3]; ring
  have := taylor (Ideal.span {Polynomial.X}) (Ideal.span {(Polynomial.X : Polynomial k) ^ 3}) c c'
    (by intro i; fin_cases i <;> simp [h0, h1, h2, h3, Ideal.mem_span_singleton])
    (by intro i; fin_cases i <;> simp [h0', h1', h2', h3', Ideal.mem_span_singleton,
      dvd_pow_self])
    (by intro i; fin_cases i <;>
      simp [h0, h1, h2, h3, h0', h1', h2', h3', Ideal.mem_span_singleton]) f
  have hc : c' f = c f := by simp [c', hf]
  rw [Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton, hc, Fin.sum_univ_four,
    h0, h1, h2, h3, h0', h1', h2', h3', ← pow_succ', Polynomial.X_pow_dvd_iff] at this
  simpa [← Polynomial.C_eq_algebraMap, Polynomial.coeff_X_pow] using this 3 (by norm_num)

lemma lin_three {f : B k} (hf : sHom k f = f) : lin 3 f = 0 := by
  let c : B k →ₐ[k] Polynomial k := aeval ![Polynomial.X ^ 3, Polynomial.X, 0, 0]
  let c' := c.comp ((sHom k).comp (sHom k))
  have h0 : c (X 0) = Polynomial.X ^ 3 := by simp [c]
  have h1 : c (X 1) = Polynomial.X := by simp [c]
  have h2 : c (X 2) = 0 := by simp [c]
  have h3 : c (X 3) = 0 := by simp [c]
  have h0' : c' (X 0) = Polynomial.X ^ 3 := by simp [c', h0]
  have h1' : c' (X 1) = Polynomial.X := by simp only [c', AlgHom.comp_apply, ss1, h1]
  have h2' : c' (X 2) = Polynomial.X ^ 9 := by
    simp only [c', AlgHom.comp_apply, ss2, map_add, map_pow, h0, h2, zero_add]; ring
  have h3' : c' (X 3) = Polynomial.X ^ 8 * (1 + Polynomial.X ^ 2) := by
    simp only [c', AlgHom.comp_apply, ss3, map_add, map_mul, map_pow, h0, h1, h3]; ring
  have := taylor (Ideal.span {Polynomial.X}) (Ideal.span {(Polynomial.X : Polynomial k) ^ 8}) c c'
    (by intro i; fin_cases i <;> simp [h0, h1, h2, h3, Ideal.mem_span_singleton, dvd_pow_self])
    (by intro i; fin_cases i <;> simp [h0', h1', h2', h3', Ideal.mem_span_singleton,
      dvd_pow_self, Dvd.dvd.mul_right])
    (by intro i; fin_cases i <;>
      simp [h0, h1, h2, h3, h0', h1', h2', h3', Ideal.mem_span_singleton, pow_dvd_pow]) f
  have hc : c' f = c f := by simp [c', hf]
  rw [Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton, hc, Fin.sum_univ_four,
    h0, h1, h2, h3, h0', h1', h2', h3', ← pow_succ', Polynomial.X_pow_dvd_iff, lin_two k hf]
    at this
  have h8 := this 8 (by norm_num)
  simpa [← Polynomial.C_eq_algebraMap, Polynomial.coeff_X_pow_mul', mul_add, ← pow_add,
    Polynomial.coeff_X_pow] using h8

end char2
end Kourovka1472
end

/-! ## Part: Sing -/

section
open MvPolynomial IsLocalRing

namespace Kourovka1472

/-- The ideal of the scheme of fixed points `X^G` of `X = Spec R`: the quotient by it is the largest
quotient of `R` on which `G` acts trivially. -/
def fixedIdeal (G R : Type) [Group G] [CommRing R] [MulSemiringAction G R] : Ideal R :=
  Ideal.span {x | ∃ (g : G) (b : R), x = g • b - b}

variable (k : Type) [Field k] [CharP k 2]

/-- The cyclic group of order 4 generated by `σ`. -/
abbrev G : Subgroup (B k ≃ₐ[k] B k) := Subgroup.zpowers (σ k)

/-- The ring of invariants, the coordinate ring of `X / G`. -/
abbrev A : Subalgebra k (B k) := FixedPoints.subalgebra k (B k) (G k)

lemma mem_A {f : B k} : f ∈ A k ↔ sHom k f = f := by
  constructor
  · intro h
    exact h ⟨σ k, Subgroup.mem_zpowers _⟩
  · rintro h ⟨g, hg⟩
    change g f = f
    have : Subgroup.zpowers (σ k) ≤ MulAction.stabilizer (B k ≃ₐ[k] B k) f := by
      rw [Subgroup.zpowers_le]; exact h
    exact this hg

variable {k}

lemma inv' (f : A k) : sHom k f.1 = f.1 := (mem_A k).mp f.2

/-- The coefficient of `t z₂`. -/
def tz (f : B k) : k := constantCoeff (pderiv 0 (pderiv 3 f))

lemma tz_mul {f g : B k} (hf : lin 3 f = 0) (hg : lin 3 g = 0) :
    tz (f * g) = constantCoeff f * tz g + constantCoeff g * tz f := by
  simp only [lin] at hf hg
  simp only [tz, Derivation.leibniz, map_add, smul_eq_mul, map_mul, hf, hg]
  ring

lemma ax_two_mul (i : Fin 4) {f g : B k} (hf : lin i f = 0) (hg : lin i g = 0) :
    (ax i (f * g)).coeff 2 =
      constantCoeff f * (ax i g).coeff 2 + constantCoeff g * (ax i f).coeff 2 := by
  rw [map_mul, Polynomial.coeff_mul]
  rw [show Finset.HasAntidiagonal.antidiagonal 2 = {((0 : ℕ), 2), (1, 1), (2, 0)} from rfl]
  simp [ax_coeff_zero, ax_coeff_one, hf, hg, mul_comm]

lemma lin_mul (i : Fin 4) (f g : B k) :
    lin i (f * g) = constantCoeff f * lin i g + constantCoeff g * lin i f := by
  simp [lin, Derivation.leibniz]

/-- Five linear functionals on the invariants: the coefficients of `t, y², t z₂, z₁², z₂²`. -/
def five (f : B k) : Fin 5 → k :=
  ![lin 0 f, (ax 1 f).coeff 2, tz f, (ax 2 f).coeff 2, (ax 3 f).coeff 2]

lemma five_add (f g : B k) : five (f + g) = five f + five g := by
  funext i; fin_cases i <;> simp [five, lin, tz]

lemma five_mul (f g : A k) :
    five (f.1 * g.1) = constantCoeff f.1 • five g.1 + constantCoeff g.1 • five f.1 := by
  have hf := inv' f
  have hg := inv' g
  funext i; fin_cases i
  · simpa [five] using lin_mul 0 f.1 g.1
  · simpa [five] using ax_two_mul 1 (lin_one k hf) (lin_one k hg)
  · simpa [five] using tz_mul (lin_three k hf) (lin_three k hg)
  · simpa [five] using ax_two_mul 2 (lin_two k hf) (lin_two k hg)
  · simpa [five] using ax_two_mul 3 (lin_three k hf) (lin_three k hg)

/-- The square-zero ring `k ⊕ k⁵`. -/
abbrev T (k : Type) [Field k] := TrivSqZeroExt k (Fin 5 → k)

/-- A ring map from the invariants to `k ⊕ k⁵`. -/
def ψ : A k →+* T k where
  toFun f := TrivSqZeroExt.inl (constantCoeff f.1) + TrivSqZeroExt.inr (five f.1)
  map_one' := by
    ext i
    · simp
    · fin_cases i <;> simp [five, lin, tz, Polynomial.coeff_one]
  map_mul' f g := by
    apply TrivSqZeroExt.ext
    · simp
    · simp only [Subalgebra.coe_mul, five_mul]
      simp
  map_zero' := by
    ext i
    · simp
    · fin_cases i <;> simp [five, lin, tz]
  map_add' f g := by
    apply TrivSqZeroExt.ext
    · simp
    · simp [five_add]

@[simp] lemma ψ_fst (f : A k) : (ψ f).fst = constantCoeff f.1 := by simp [ψ]
@[simp] lemma ψ_snd (f : A k) : (ψ f).snd = five f.1 := by simp [ψ]

variable (k) in
/-- The point of `X / G` below the origin of affine 4-space. -/
def m : Ideal (A k) := RingHom.ker ((constantCoeff : B k →+* k).comp (algebraMap (A k) (B k)))

instance : (m k).IsPrime := RingHom.ker_isPrime _

lemma mem_m {f : A k} : f ∈ m k ↔ constantCoeff f.1 = 0 := Iff.rfl

lemma ψ_unit (f : (m k).primeCompl) : IsUnit (ψ f.1) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, ψ_fst, isUnit_iff_ne_zero]
  exact fun h => f.2 (mem_m.mpr h)

/-- The local ring of `X / G` at the image of the origin. -/
abbrev Am (k : Type) [Field k] [CharP k 2] := Localization.AtPrime (m k)

def Ψ : Am k →+* T k := IsLocalization.lift (M := (m k).primeCompl) ψ_unit

lemma Ψ_algebraMap (f : A k) : Ψ (algebraMap (A k) (Am k) f) = ψ f := IsLocalization.lift_eq _ _

lemma fst_Ψ_of_mem {x : Am k} (hx : x ∈ maximalIdeal (Am k)) : (Ψ x).fst = 0 := by
  obtain ⟨⟨f, s⟩, hf⟩ := IsLocalization.surj (m k).primeCompl x
  have h1 : algebraMap (A k) (Am k) f ∈ maximalIdeal (Am k) :=
    hf ▸ Ideal.mul_mem_right _ _ hx
  have h2 : constantCoeff f.1 = 0 :=
    mem_m.mp ((IsLocalization.AtPrime.to_map_mem_maximal_iff (Am k) (m k) _).mp h1)
  have h3 : constantCoeff s.1.1 ≠ 0 := fun h => s.2 (mem_m.mpr h)
  have h4 := congrArg (fun z => (Ψ z).fst) hf
  simp only [RingHom.map_mul, Ψ_algebraMap, TrivSqZeroExt.fst_mul, ψ_fst, h2] at h4
  exact (mul_eq_zero.mp h4).resolve_right h3

/-! ### Five invariants -/

/-- `Y = y² + t y`. -/
def Yy : B k := X 1 ^ 2 + X 0 * X 1

lemma sYy : sHom k (Yy : B k) = Yy := by
  simp only [Yy, map_add, map_mul, map_pow, s0, s1]
  linear_combination ((X 0 : B k) * X 1 + X 0 ^ 2) * two_eq k

def a0 : A k := ⟨X 0, (mem_A k).mpr (s0 k)⟩
def a1 : A k := ⟨Yy, (mem_A k).mpr sYy⟩
def a2 : A k := ⟨Yy * X 2 + X 0 * X 3, (mem_A k).mpr (by
  simp only [map_add, map_mul, sYy, s0, s2, s3]
  simp only [Yy]
  linear_combination ((X 0 : B k) ^ 2 * X 1 * (X 1 ^ 2 + X 0 * X 1)) * two_eq k)⟩
def a3 : A k := ⟨X 2 ^ 2 + X 0 ^ 3 * X 2 + X 0 ^ 3 * Yy * X 1, (mem_A k).mpr (by
  simp only [map_add, map_mul, map_pow, sYy, s0, s1, s2]
  simp only [Yy]
  linear_combination ((X 0 : B k) ^ 2 * X 1 * X 2 + X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 5 * X 1) * two_eq k)⟩
def a4 : A k := ⟨X 3 ^ 2 + X 0 ^ 2 * Yy * X 3 + X 0 * Yy ^ 3 * X 1, (mem_A k).mpr (by
  simp only [map_add, map_mul, map_pow, sYy, s0, s1, s3]
  simp only [Yy]
  linear_combination ((X 0 : B k) * X 1 * (X 1 ^ 2 + X 0 * X 1) * X 3
    + X 0 ^ 2 * (X 1 ^ 2 + X 0 * X 1) ^ 3) * two_eq k)⟩

/-- The five invariants, as a family. -/
def gen : Fin 5 → A k := ![a0, a1, a2, a3, a4]

lemma gen_mem (i : Fin 5) : gen i ∈ m k := by
  rw [mem_m]; fin_cases i <;> simp [gen, a0, a1, a2, a3, a4, Yy]

lemma five_gen (i : Fin 5) : five (gen i : A k).1 = Pi.single i 1 := by
  fin_cases i <;> funext j <;> fin_cases j <;>
    simp [gen, a0, a1, a2, a3, a4, Yy, five, lin, tz, ax, Derivation.leibniz, pderiv_X,
      Polynomial.coeff_X, Pi.single_apply]

/-- The maximal ideal of the local ring needs at least five generators. -/
lemma five_le [IsNoetherianRing (A k)] : 5 ≤ (maximalIdeal (Am k)).spanFinrank := by
  obtain ⟨s, hs, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    ((isNoetherianRing_iff_ideal_fg (Am k)).mp inferInstance (maximalIdeal (Am k)))
  rw [← hs]
  classical
  let V : Submodule k (Fin 5 → k) := Submodule.span k (s.image fun x => (Ψ x).snd : Finset _)
  have hV : ∀ x ∈ maximalIdeal (Am k), (Ψ x).snd ∈ V := by
    intro x hx
    rw [← hspan] at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (by simpa using ⟨x, hx, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy =>
      rw [RingHom.map_add Ψ x y, TrivSqZeroExt.snd_add]
      exact V.add_mem hx hy
    | smul a x hx' hx =>
      have h0 : (Ψ x).fst = 0 := fst_Ψ_of_mem (by rw [← hspan]; exact hx')
      simpa [h0] using V.smul_mem (Ψ a).fst hx
  have htop : V = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun k (Fin 5)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h1 : algebraMap (A k) (Am k) (gen i) ∈ maximalIdeal (Am k) :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff (Am k) (m k) _).mpr (gen_mem i)
    have h2 := hV _ h1
    rw [Ψ_algebraMap, ψ_snd, five_gen] at h2
    simpa using h2
  have h5 : Module.finrank k V = 5 := by rw [htop, finrank_top]; simp
  calc 5 = Module.finrank k V := h5.symm
    _ ≤ (s.image fun x => (Ψ x).snd).card := finrank_span_finset_le_card _
    _ ≤ s.card := Finset.card_image_le

end Kourovka1472
end

/-! ## Part: Main -/

section
open MvPolynomial IsLocalRing

namespace Kourovka1472

/-! ### The question -/

/-- Kourovka Notebook 14.72 for affine varieties, with `X^G` read as a scheme.
`X = Spec R` is a regular variety over a field `k`, `G` is a finite cyclic group of automorphisms
of `X` over `k`, the fixed locus `X^G` is regular of codimension 1. Is `X / G = Spec R^G` regular? -/
def QuestionScheme : Prop :=
  ∀ (k R G : Type) [Field k] [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    [IsRegularRing R] [Group G] [Finite G] [IsCyclic G] [MulSemiringAction G R]
    [SMulCommClass G k R] [FaithfulSMul G R],
    (fixedIdeal G R).IsPrime → (fixedIdeal G R).height = 1 → IsRegularRing (R ⧸ fixedIdeal G R) →
      IsRegularRing (FixedPoints.subalgebra k R G)

/-- The same question with `X^G` read as a variety, that is with its reduced structure. -/
def QuestionReduced : Prop :=
  ∀ (k R G : Type) [Field k] [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    [IsRegularRing R] [Group G] [Finite G] [IsCyclic G] [MulSemiringAction G R]
    [SMulCommClass G k R] [FaithfulSMul G R],
    (fixedIdeal G R).radical.IsPrime → (fixedIdeal G R).radical.height = 1 →
      IsRegularRing (R ⧸ (fixedIdeal G R).radical) →
      IsRegularRing (FixedPoints.subalgebra k R G)

variable (k : Type) [Field k] [CharP k 2]

lemma card_G : Nat.card (G k) = 4 := by rw [Nat.card_zpowers, orderOf_σ]

instance : Finite (G k) := Nat.finite_of_card_ne_zero (by rw [card_G]; norm_num)

lemma G_pow (g : G k) : ∃ n < 4, g.1 = σ k ^ n := by
  classical
  have h : IsOfFinOrder (σ k) := orderOf_pos_iff.mp (by rw [orderOf_σ]; norm_num)
  have h1 := h.mem_powers_iff_mem_range_orderOf.mp (h.mem_powers_iff_mem_zpowers.mpr g.2)
  rw [orderOf_σ] at h1
  obtain ⟨n, hn, h2⟩ := Finset.mem_image.mp h1
  exact ⟨n, Finset.mem_range.mp hn, h2.symm⟩

lemma sHom_sub_mem (f : B k) : sHom k f - f ∈ Ideal.span {(X 0 : B k)} := by
  refine sub_mem_of_vars _ (AlgHom.id k _) (sHom k) ?_ f
  intro i
  rw [Ideal.mem_span_singleton]
  fin_cases i
  · simp
  · simp
  · simpa using (dvd_pow_self (X 0 : B k) two_ne_zero).mul_right (X 1)
  · simpa [mul_assoc] using dvd_mul_right (X 0 : B k) _

/-- The scheme of fixed points is the hyperplane `t = 0`. -/
lemma fixedIdeal_eq : fixedIdeal (G k) (B k) = Ideal.span {X 0} := by
  apply le_antisymm
  · rw [fixedIdeal, Ideal.span_le]
    rintro _ ⟨g, b, rfl⟩
    obtain ⟨n, -, hn⟩ := G_pow k g
    have h : ∀ n : ℕ, ∀ b : B k, (σ k ^ n) b - b ∈ Ideal.span {(X 0 : B k)} := by
      intro n
      induction n with
      | zero => intro b; simp
      | succ n ih =>
        intro b
        have := Ideal.add_mem _ (ih (sHom k b)) (sHom_sub_mem k b)
        rw [pow_succ]
        simpa using this
    change g.1 b - b ∈ _
    rw [hn]; exact h n b
  · rw [Ideal.span_singleton_le_iff_mem]
    refine Ideal.subset_span ⟨⟨σ k, Subgroup.mem_zpowers _⟩, X 1, ?_⟩
    change _ = sHom k (X 1) - X 1
    rw [s1]; ring

lemma prime_t : Prime (X 0 : B k) := MvPolynomial.X_prime

instance : (Ideal.span {(X 0 : B k)}).IsPrime :=
  (Ideal.span_singleton_prime (prime_t k).ne_zero).mpr (prime_t k)

lemma height_t : (Ideal.span {(X 0 : B k)}).height = 1 := by
  apply le_antisymm
  · exact Ideal.height_span_singleton_le_one (by
      rw [← Ideal.span_singleton_eq_top.not]
      exact Ideal.IsPrime.ne_top inferInstance)
  · rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
    simpa using X_ne_zero (0 : Fin 4)

/-- Away from the hyperplane `t = 0` the action is free: every nontrivial `g` has all its fixed
points on that hyperplane. -/
lemma free_outside (g : G k) (hg : g ≠ 1) :
    (X 0 : B k) ∈ (Ideal.span {x | ∃ b : B k, x = g • b - b}).radical := by
  obtain ⟨n, hn, h⟩ := G_pow k g
  have key : ∀ b : B k, (σ k ^ n) b - b ∈ Ideal.span {x | ∃ b : B k, x = g • b - b} := by
    intro b; rw [← h]; exact Ideal.subset_span ⟨b, rfl⟩
  interval_cases n
  · exact absurd (Subtype.ext h) hg
  · refine ⟨1, ?_⟩
    have := key (X 1)
    simpa using this
  · refine ⟨3, ?_⟩
    have := key (X 2)
    rw [σ_sq, ss2] at this
    simpa using this
  · refine ⟨1, ?_⟩
    have := key (X 1)
    have e : (σ k ^ 3) (X 1) = sHom k (sHom k (sHom k (X 1))) := rfl
    rw [e, ss1, s1] at this
    simpa using this

/-- The projection of the coordinate ring to that of the hyperplane `t = 0`. -/
def toHyp : B k →ₐ[k] MvPolynomial (Fin 3) k := aeval (Fin.cons 0 X)
def ofHyp : MvPolynomial (Fin 3) k →ₐ[k] B k := aeval (fun i => X i.succ)

lemma to_of (f : MvPolynomial (Fin 3) k) : toHyp k (ofHyp k f) = f := by
  have : (toHyp k).comp (ofHyp k) = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext; intro i; simp [toHyp, ofHyp]
  exact DFunLike.congr_fun this f

lemma ker_toHyp : RingHom.ker (toHyp k).toRingHom = Ideal.span {(X 0 : B k)} := by
  apply le_antisymm
  · intro f hf
    have := sub_mem_of_vars (Ideal.span {(X 0 : B k)}) ((ofHyp k).comp (toHyp k))
      (AlgHom.id k _) (by
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [toHyp, Ideal.mem_span_singleton]
        · simp [toHyp, ofHyp]) f
    replace hf : toHyp k f = 0 := hf
    simpa [hf] using this
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change toHyp k (X 0) = 0
    simp [toHyp]

/-- The hyperplane is regular (it is affine 3-space). -/
instance : IsRegularRing (B k ⧸ Ideal.span {(X 0 : B k)}) := by
  let e := (Ideal.quotEquivOfEq (ker_toHyp k).symm).trans
    (RingHom.quotientKerEquivOfSurjective (f := (toHyp k).toRingHom)
      (fun f => ⟨ofHyp k f, to_of k f⟩))
  exact IsRegularRing.of_ringEquiv e.symm

instance : Algebra.IsInvariant (A k) (B k) (G k) := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩

instance : Algebra.IsIntegral (A k) (B k) := Algebra.IsInvariant.isIntegral (A k) (B k) (G k)

/-- The ring of invariants is a finitely generated algebra. -/
instance finiteType_A : Algebra.FiniteType k (A k) := by
  have h1 : Algebra.FiniteType (A k) (B k) := Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  have h2 : Module.Finite (A k) (B k) := Algebra.IsIntegral.finite
  exact ⟨fg_of_fg_of_fg k (A k) (B k) Algebra.FiniteType.out Module.Finite.fg_top
    Subtype.val_injective⟩

instance : IsNoetherianRing (A k) := Algebra.FiniteType.isNoetherianRing k (A k)

lemma dim_A : ringKrullDim (A k) ≤ 4 := by
  refine (ringKrullDim_le_of_integral (A k) (B k) Subtype.val_injective).trans ?_
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing]
  simp

lemma dim_Am : ringKrullDim (Am k) ≤ 4 := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (m k) (Am k)]
  exact (Ideal.height_le_ringKrullDim_of_ne_top (Ideal.IsPrime.ne_top inferInstance)).trans
    (dim_A k)

/-- The local ring of `X / G` at the image of the origin is not regular. -/
theorem not_regular_local : ¬ IsRegularLocalRing (Am k) := by
  intro h
  have h1 := h.spanFinrank_maximalIdeal
  have h2 : ((5 : ℕ) : WithBot ℕ∞) ≤ ((maximalIdeal (Am k)).spanFinrank : WithBot ℕ∞) := by
    exact_mod_cast five_le (k := k)
  rw [h1] at h2
  have h3 := h2.trans (dim_Am k)
  exact absurd h3 (by exact_mod_cast (by norm_num : ¬ (5 : ℕ) ≤ 4))

theorem not_regular : ¬ IsRegularRing (A k) := fun h =>
  not_regular_local k (h.isRegularLocalRing_localization (m k))

/-- Everything about the example in one statement, for every field `k` of characteristic 2:
`X` is affine 4-space, `G` is cyclic of order 4 and acts faithfully, the scheme of fixed points of
`G` is the hyperplane `t = 0`, the action is free outside this hyperplane, and the local ring of
`X / G` at the image of the origin has dimension at most 4 while its maximal ideal needs at least
5 generators, so `X / G` is not regular. -/
theorem counterexample :
    IsRegularRing (B k) ∧ IsCyclic (G k) ∧ Nat.card (G k) = 4 ∧
    fixedIdeal (G k) (B k) = Ideal.span {X 0} ∧
    (fixedIdeal (G k) (B k)).IsPrime ∧ (fixedIdeal (G k) (B k)).height = 1 ∧
    IsRegularRing (B k ⧸ fixedIdeal (G k) (B k)) ∧
    (∀ g : G k, g ≠ 1 →
      (X 0 : B k) ∈ (Ideal.span {x | ∃ b : B k, x = g • b - b}).radical) ∧
    Algebra.FiniteType k (A k) ∧
    ringKrullDim (Am k) ≤ 4 ∧ 5 ≤ (maximalIdeal (Am k)).spanFinrank ∧
    ¬ IsRegularRing (A k) := by
  refine ⟨inferInstance, inferInstance, card_G k, fixedIdeal_eq k, ?_, ?_, ?_, free_outside k,
    inferInstance, dim_Am k, five_le, not_regular k⟩
  · rw [fixedIdeal_eq]; infer_instance
  · rw [fixedIdeal_eq]; exact height_t k
  · rw [fixedIdeal_eq]; infer_instance

/-- The answer to Kourovka 14.72 is no, with the scheme structure on the fixed locus. -/
theorem kourovka_14_72_scheme : ¬ QuestionScheme := by
  intro h
  obtain ⟨-, -, -, -, h1, h2, h3, -⟩ := counterexample (ZMod 2)
  exact not_regular (ZMod 2) (h (ZMod 2) (B (ZMod 2)) (G (ZMod 2)) h1 h2 h3)

/-- The answer to Kourovka 14.72 is no, with the reduced structure on the fixed locus. -/
theorem kourovka_14_72_reduced : ¬ QuestionReduced := by
  intro h
  obtain ⟨-, -, -, -, h1, h2, h3, -⟩ := counterexample (ZMod 2)
  have e := h1.radical
  exact not_regular (ZMod 2) (h (ZMod 2) (B (ZMod 2)) (G (ZMod 2)) (by rwa [e]) (by rwa [e])
    (by rwa [e]))

end Kourovka1472
end

end
