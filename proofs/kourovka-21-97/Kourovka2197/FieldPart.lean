module

public import Mathlib

@[expose] public section

/-!
# Kourovka 21.97, part 4: facts on finite fields used for the block group
-/

namespace Kourovka2197

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Finite F] [Algebra (ZMod p) F]

omit [Finite F] in
/-- An element outside the prime field generates a field extension of prime degree. -/
theorem exists_aeval (hn : (Module.finrank (ZMod p) F).Prime) {c : F}
    (hc : c ∉ Set.range (algebraMap (ZMod p) F)) (x : F) :
    ∃ P : Polynomial (ZMod p), Polynomial.aeval c P = x := by
  have h1 : Algebra.adjoin (ZMod p) {c} = ⊤ := by
    have := Subalgebra.isSimpleOrder_of_finrank_prime (ZMod p) F hn
    rcases eq_bot_or_eq_top (Algebra.adjoin (ZMod p) {c}) with h | h
    · exfalso
      have : c ∈ Algebra.adjoin (ZMod p) {c} := Algebra.subset_adjoin rfl
      rw [h, Algebra.mem_bot] at this
      exact hc this
    · exact h
  have h2 : x ∈ Algebra.adjoin (ZMod p) {c} := by rw [h1]; trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h2
  exact h2

/-- Two automorphisms that agree on a generator are equal. -/
theorem algEquiv_ext (hn : (Module.finrank (ZMod p) F).Prime) {c : F}
    (hc : c ∉ Set.range (algebraMap (ZMod p) F)) {σ τ : F ≃ₐ[ZMod p] F} (h : σ c = τ c) :
    σ = τ := by
  ext x
  obtain ⟨P, rfl⟩ := exists_aeval hn hc x
  rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, h]

/-- An additive map that turns multiplication by `c` into multiplication by `d` is
a multiple of a field automorphism. -/
theorem semilinear (hn : (Module.finrank (ZMod p) F).Prime) {c d : F}
    (hc : c ∉ Set.range (algebraMap (ZMod p) F)) (f : F →+ F)
    (hf : ∀ x, f (c * x) = d * f x) (hne : ∃ x, f x ≠ 0) :
    f 1 ≠ 0 ∧ ∃ σ : F ≃ₐ[ZMod p] F, σ c = d ∧ ∀ x, f x = f 1 * σ x := by
  let g : F →ₗ[ZMod p] F := AddMonoidHom.toZModLinearMap p f
  have hg : ∀ x, g x = f x := fun _ => rfl
  have key : ∀ P : Polynomial (ZMod p), ∀ x,
      f (Polynomial.aeval c P * x) = Polynomial.aeval d P * f x := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => intro x; rw [map_add, map_add, add_mul, add_mul, map_add, hP, hQ]
    | monomial k a =>
      intro x
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
      have h1 : ∀ k : ℕ, ∀ x, f (c ^ k * x) = d ^ k * f x := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => intro x; rw [pow_succ, mul_assoc, ih, hf, pow_succ]; ring
      rw [mul_assoc, mul_assoc, ← Algebra.smul_def, ← Algebra.smul_def, ← h1, ← hg, map_smul, hg]
  have h1 : f 1 ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := hne
    obtain ⟨P, rfl⟩ := exists_aeval hn hc x
    apply hx
    have := key P 1
    rwa [mul_one, h0, mul_zero] at this
  refine ⟨h1, ?_⟩
  let τ : F →ₐ[ZMod p] F :=
    { toFun := fun x => f x / f 1
      map_one' := div_self h1
      map_zero' := by simp
      map_add' := fun x y => by rw [map_add, add_div]
      map_mul' := fun x y => by
        obtain ⟨P, rfl⟩ := exists_aeval hn hc x
        have := key P 1
        rw [mul_one] at this
        rw [key, this]
        field_simp
      commutes' := fun a => by
        rw [Algebra.algebraMap_eq_smul_one, ← hg, map_smul, hg, Algebra.smul_def, Algebra.smul_def,
          mul_one, mul_div_assoc, div_self h1, mul_one] }
  have hτ : Function.Bijective τ :=
    ⟨τ.toRingHom.injective, Finite.injective_iff_surjective.mp τ.toRingHom.injective⟩
  refine ⟨AlgEquiv.ofBijective τ hτ, ?_, ?_⟩
  · change f c / f 1 = d
    have := hf 1
    rw [mul_one] at this
    rw [this, mul_div_assoc, div_self h1, mul_one]
  · intro x
    change f x = f 1 * (f x / f 1)
    field_simp

/-- In odd prime degree no two automorphisms send a generator `c` to inverse elements. -/
theorem no_inverse (hn : (Module.finrank (ZMod p) F).Prime) (hodd : Module.finrank (ZMod p) F ≠ 2)
    {c : F} (hc : c ∉ Set.range (algebraMap (ZMod p) F)) (σ τ : F ≃ₐ[ZMod p] F) :
    σ c * τ c ≠ 1 := by
  intro h
  have hc0 : c ≠ 0 := fun h0 => hc ⟨0, by rw [map_zero, h0]⟩
  let ρ : F ≃ₐ[ZMod p] F := σ⁻¹ * τ
  have h1 : ρ c = c⁻¹ := by
    have h2 : τ c = (σ c)⁻¹ := eq_inv_of_mul_eq_one_right h
    change σ.symm (τ c) = c⁻¹
    rw [h2, map_inv₀, AlgEquiv.symm_apply_apply]
  have h2 : ρ ^ 2 = 1 := by
    apply algEquiv_ext hn hc
    change ρ (ρ c) = c
    rw [h1, map_inv₀, h1, inv_inv]
  have h3 : ρ ^ (Module.finrank (ZMod p) F) = 1 := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  have h4 : ρ = 1 := by
    have hcop : Nat.Coprime 2 (Module.finrank (ZMod p) F) :=
      (Nat.coprime_primes Nat.prime_two hn).mpr (Ne.symm hodd)
    have := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one h3)
    rw [hcop.gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at this
    exact this
  rw [h4] at h1
  have h5 : c * c = 1 := by
    have : c = c⁻¹ := h1
    nth_rewrite 2 [this]
    exact mul_inv_cancel₀ hc0
  rcases mul_self_eq_one_iff.mp h5 with h6 | h6
  · exact hc ⟨1, by rw [map_one, h6]⟩
  · exact hc ⟨-1, by rw [map_neg, map_one, h6]⟩

/-- `t ↦ (Tr t, Tr (c t))` -/
noncomputable def trPair (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (ZMod p) F] (c : F) :
    F →ₗ[ZMod p] ZMod p × ZMod p :=
  (Algebra.trace (ZMod p) F).prod ((Algebra.trace (ZMod p) F).comp (LinearMap.mulLeft (ZMod p) c))

omit [Finite F] in
theorem trPair_apply (c t : F) :
    trPair p c t = (Algebra.trace (ZMod p) F t, Algebra.trace (ZMod p) F (c * t)) := rfl

theorem trace_eq_zero {a : F} (h : ∀ t, Algebra.trace (ZMod p) F (a * t) = 0) : a = 0 := by
  by_contra ha
  obtain ⟨t, ht⟩ := Algebra.trace_surjective (ZMod p) F 1
  have := h (a⁻¹ * t)
  rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul, ht] at this
  exact one_ne_zero this

theorem trPair_surjective {c : F} (hc : c ∉ Set.range (algebraMap (ZMod p) F)) :
    Function.Surjective (trPair p c) := by
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  have hfa : ∀ a b : ZMod p, f (a, b) = a * f (1, 0) + b * f (0, 1) := by
    intro a b
    have : ((a, b) : ZMod p × ZMod p) = a • (1, 0) + b • (0, 1) := by simp
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h1 : algebraMap (ZMod p) F (f (1, 0)) + algebraMap (ZMod p) F (f (0, 1)) * c = 0 := by
    apply trace_eq_zero (p := p)
    intro t
    have h2 : f (trPair p c t) = 0 := hf ⟨t, rfl⟩
    rw [trPair_apply, hfa] at h2
    rw [add_mul, map_add, mul_assoc, ← Algebra.smul_def, ← Algebra.smul_def, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul]
    linear_combination h2
  have h3 : f (0, 1) = 0 := by
    by_contra h4
    apply hc
    have h5 : algebraMap (ZMod p) F (f (0, 1)) ≠ 0 := by simpa using h4
    refine ⟨-(f (1, 0)) / f (0, 1), ?_⟩
    rw [map_div₀, map_neg, div_eq_iff h5]
    linear_combination -h1
  have h6 : f (1, 0) = 0 := by
    rw [h3, map_zero, zero_mul, add_zero] at h1
    simpa using h1
  apply hf0
  ext
  · simpa using h6
  · simpa using h3

theorem card_matrix (p : ℕ) [Fact p.Prime] :
    Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod p)) = p ^ 4 := by
  rw [← Nat.card_eq_fintype_card]
  change Nat.card (Fin 2 → Fin 2 → ZMod p) = p ^ 4
  rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin,
    ← pow_mul]

/-- Rigidity: if `ζ (π t) = π (b σ t)` for an additive `ζ`, then `σ = 1` and `b` lies in the prime
field, as soon as the (prime) degree is larger than `p ^ 4`, the number of `2 × 2` matrices. -/
theorem rigid (hn : (Module.finrank (ZMod p) F).Prime)
    (hbig : p ^ 4 < Module.finrank (ZMod p) F)
    {c : F} (hc : c ∉ Set.range (algebraMap (ZMod p) F)) (σ : F ≃ₐ[ZMod p] F) {b : F} (hb : b ≠ 0)
    (ζ : ZMod p × ZMod p →+ ZMod p × ZMod p) (h : ∀ t, ζ (trPair p c t) = trPair p c (b * σ t)) :
    σ = 1 ∧ ∃ β : ZMod p, b = algebraMap (ZMod p) F β := by
  let g := AddMonoidHom.toZModLinearMap p ζ
  have hg : ∀ x, g x = ζ x := fun _ => rfl
  let A : Matrix (Fin 2) (Fin 2) (ZMod p) :=
    !![(g (1, 0)).1, (g (0, 1)).1; (g (1, 0)).2, (g (0, 1)).2]
  have hζ : ∀ u v : ZMod p, ζ (u, v) = (A 0 0 * u + A 0 1 * v, A 1 0 * u + A 1 1 * v) := by
    intro u v
    have : ((u, v) : ZMod p × ZMod p) = u • (1, 0) + v • (0, 1) := by simp
    rw [← hg, this, map_add, map_smul, map_smul]
    ext <;> simp [A, mul_comm]
  let s : F ≃ₐ[ZMod p] F := σ⁻¹
  have hs : ∀ a t : F, Algebra.trace (ZMod p) F (a * σ t) =
      Algebra.trace (ZMod p) F (s a * t) := by
    intro a t
    have h1 : σ (s a * t) = a * σ t := by
      rw [map_mul]
      congr 1
      exact AlgEquiv.apply_symm_apply σ a
    rw [← h1, Algebra.trace_eq_of_algEquiv]
  let ι := algebraMap (ZMod p) F
  have e1 : s b = ι (A 0 0) + ι (A 0 1) * c := by
    rw [← sub_eq_zero]
    apply trace_eq_zero (p := p)
    intro t
    have := congrArg Prod.fst (h t)
    rw [trPair_apply, trPair_apply, hζ] at this
    simp only [hs] at this
    rw [sub_mul, map_sub, ← this, add_mul, map_add, mul_assoc]
    simp only [ι, ← Algebra.smul_def, map_smul, smul_eq_mul, sub_self]
  have e2 : s c * s b = ι (A 1 0) + ι (A 1 1) * c := by
    rw [← sub_eq_zero]
    apply trace_eq_zero (p := p)
    intro t
    have := congrArg Prod.snd (h t)
    rw [trPair_apply, trPair_apply, hζ] at this
    simp only [← mul_assoc, hs, map_mul] at this
    rw [sub_mul, map_sub, ← this, add_mul, map_add, mul_assoc (ι (A 1 1))]
    simp only [ι, ← Algebra.smul_def, map_smul, smul_eq_mul, sub_self]
  have hsb : s b ≠ 0 := by simpa using hb
  have hι : ∀ (k : ℕ) (a : ZMod p), (s ^ k) (ι a) = ι a := fun k a => (s ^ k).commutes a
  have orbit : ∀ k : ℕ, ∃ l : F, l ≠ 0 ∧ ι ((A ^ k) 0 0) + ι ((A ^ k) 0 1) * c = l ∧
      ι ((A ^ k) 1 0) + ι ((A ^ k) 1 1) * c = l * (s ^ k) c := by
    intro k
    induction k with
    | zero => exact ⟨1, one_ne_zero, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨l, hl, h1, h2⟩ := ih
      have h3 := congrArg (s ^ k) e1
      have h4 := congrArg (s ^ k) e2
      simp only [map_add, map_mul, hι] at h3 h4
      have h5 : (s ^ (k + 1)) c = (s ^ k) (s c) := by rw [pow_succ]; rfl
      refine ⟨l * (s ^ k) (s b), mul_ne_zero hl ((map_ne_zero (s ^ k)).mpr hsb), ?_, ?_⟩
      · rw [pow_succ', Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, h3]
        simp only [map_add, map_mul]
        linear_combination ι (A 0 0) * h1 + ι (A 0 1) * h2
      · rw [h5, pow_succ', Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [map_add, map_mul]
        linear_combination ι (A 1 0) * h1 + ι (A 1 1) * h2 - l * h4
  have hs1 : s = 1 := by
    obtain ⟨i, j, hij, hAij⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Module.finrank (ZMod p) F) => A ^ (i : ℕ)) (by rw [card_matrix, Fintype.card_fin]; exact hbig)
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm hAij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    obtain ⟨l, hl, h1, h2⟩ := orbit i
    obtain ⟨l', hl', h1', h2'⟩ := orbit j
    rw [hAij] at h1 h2
    have hll : l = l' := h1.symm.trans h1'
    have h3 : (s ^ (i : ℕ)) c = (s ^ (j : ℕ)) c := by
      rw [← hll] at h2'
      exact mul_left_cancel₀ hl (h2.symm.trans h2')
    have h4 := algEquiv_ext hn hc h3
    have h5 : s ^ ((j : ℕ) - i) = 1 := by
      have : s ^ (j : ℕ) = s ^ (i : ℕ) * s ^ ((j : ℕ) - i) := by
        rw [← pow_add]; congr 1; have : (i : ℕ) < j := hlt; omega
      rw [this] at h4
      exact (mul_eq_left.mp h4.symm)
    have h6 : s ^ (Module.finrank (ZMod p) F) = 1 := by
      rw [← IsGalois.card_aut_eq_finrank]
      exact pow_card_eq_one'
    rcases (Nat.dvd_prime hn).mp (orderOf_dvd_of_pow_eq_one h6) with h7 | h7
    · exact orderOf_eq_one_iff.mp h7
    · exfalso
      have h8 := orderOf_dvd_of_pow_eq_one h5
      rw [h7] at h8
      have hlt' : (i : ℕ) < j := hlt
      have := Nat.le_of_dvd (by omega) h8
      have := j.isLt
      omega
  have hσ : σ = 1 := by
    have : σ = s⁻¹ := (inv_inv σ).symm
    rw [this, hs1, inv_one]
  refine ⟨hσ, A 0 0, ?_⟩
  rw [hs1] at e1 e2
  change b = ι (A 0 0) + ι (A 0 1) * c at e1
  change c * b = ι (A 1 0) + ι (A 1 1) * c at e2
  -- `c` is not a root of a nonzero quadratic polynomial
  have hq : A 0 1 = 0 := by
    let P : Polynomial (ZMod p) := Polynomial.C (A 0 1) * Polynomial.X ^ 2 +
      Polynomial.C (A 0 0 - A 1 1) * Polynomial.X + Polynomial.C (-A 1 0)
    have hP : Polynomial.aeval c P = 0 := by
      simp only [P, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_sub,
        map_neg]
      change ι (A 0 1) * c ^ 2 + (ι (A 0 0) - ι (A 1 1)) * c + -ι (A 1 0) = 0
      rw [e1] at e2
      linear_combination e2
    have hint : IsIntegral (ZMod p) c := Algebra.IsIntegral.isIntegral c
    have hdeg : (minpoly (ZMod p) c).natDegree = Module.finrank (ZMod p) F := by
      rw [← IntermediateField.adjoin.finrank hint]
      have : IntermediateField.adjoin (ZMod p) {c} = ⊤ := by
        rw [eq_top_iff]
        intro x _
        obtain ⟨Q, rfl⟩ := exists_aeval hn hc x
        exact IntermediateField.algebra_adjoin_le_adjoin _ _
          (Polynomial.aeval_mem_adjoin_singleton _ _)
      rw [this, IntermediateField.finrank_top']
    have hP0 : P = 0 := by
      by_contra hne
      have h1 := Polynomial.natDegree_le_of_dvd (minpoly.dvd (ZMod p) c hP) hne
      have h2 : P.natDegree ≤ 2 := Polynomial.natDegree_quadratic_le
      have h3 : 16 ≤ p ^ 4 := by
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ p ^ 4 := Nat.pow_le_pow_left (Fact.out : p.Prime).two_le 4
      omega
    have h4 := congrArg (fun Q : Polynomial (ZMod p) => Q.coeff 2) hP0
    simpa [P, Polynomial.coeff_X, Polynomial.coeff_C] using h4
  rw [hq, map_zero, zero_mul, add_zero] at e1
  exact e1

end Kourovka2197
