/-
Problem 058 (TheoremDB P3620): the minimum support size of a primitive idempotent in the
group algebra `F_2[C_31 × C_31]` is 496.

Main results
* `SparsestIdempotent.minimum_support` : 496 is the least support size of a primitive idempotent.
* `SparsestIdempotent.support_card` : every primitive idempotent has support 961 (exactly one,
  the sum of all group elements) or 496.
* `SparsestIdempotent.mersenne` : the same for every prime `p = 2 ^ m - 1`, with `p * 2 ^ (m - 1)`.
-/
module

public import Mathlib

@[expose] public section

open Finset

namespace SparsestIdempotent

/-- A primitive idempotent: a nonzero idempotent that is not the sum of two nonzero
orthogonal idempotents. -/
structure IsPrimitiveIdempotent {R : Type*} [Ring R] (e : R) : Prop where
  ne_zero : e ≠ 0
  idem : IsIdempotentElem e
  indecomposable : ∀ f g : R, IsIdempotentElem f → IsIdempotentElem g →
    f * g = 0 → g * f = 0 → e = f + g → f = 0 ∨ g = 0

/-! ### An idempotent `E` that absorbs everything of value 1 under a ring map to a field -/

section abstract_lemma

variable {R K : Type*} [CommRing R] [Field K] {E : R} (φ : R →+* K)

lemma primitive_of_absorb (hE : φ E = 1) (h : ∀ x, φ x = 1 → x * E = E) :
    IsPrimitiveIdempotent E := by
  have key : ∀ f g : R, IsIdempotentElem f → f * g = 0 → E = f + g → φ f = 1 → g = 0 := by
    intro f g hf hfg he h1
    have h2 := h f h1
    have h3 : f * E = f := by rw [he, mul_add, hfg, add_zero, hf.eq]
    have h4 : f = E := h3.symm.trans h2
    rw [← h4] at he
    simpa using he.symm
  refine ⟨?_, h E hE, ?_⟩
  · rintro rfl
    simp at hE
  · intro f g hf hg hfg hgf he
    have hs : φ f + φ g = 1 := by rw [← map_add, ← he, hE]
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 (hf.map φ) with h0 | h1
    · rw [h0, zero_add] at hs
      exact Or.inl (key g f hg hgf (he.trans (add_comm f g)) hs)
    · exact Or.inr (key f g hf hfg he h1)

lemma eq_of_absorb (hE : φ E = 1) (h : ∀ x, φ x = 1 → x * E = E) {e : R}
    (he : IsPrimitiveIdempotent e) (h1 : φ e ≠ 0) : e = E := by
  have h1' : φ e = 1 := (IsIdempotentElem.iff_eq_zero_or_one.1 (he.idem.map φ)).resolve_left h1
  have h2 := h e h1'
  have hEE : E * E = E := h E hE
  have hee : e * e = e := he.idem
  have h2' : E * e = E := by rw [mul_comm, h2]
  rcases he.indecomposable E (e - E) hEE
      (by unfold IsIdempotentElem; rw [mul_sub, sub_mul, sub_mul, hee, h2, h2', hEE]; ring)
      (by rw [mul_sub, h2', hEE, sub_self]) (by rw [sub_mul, h2, hEE, sub_self]) (by ring) with h | h
  · rw [h, map_zero] at hE
    exact absurd hE zero_ne_one
  · exact sub_eq_zero.1 h

end abstract_lemma

/-! ### Fourier transform on a finite abelian group of odd order -/

section fourier

variable {G K : Type*} [CommGroup G] [Fintype G] [DecidableEq G] [Field K] [Fintype K]
  [DecidableEq K] [Algebra (ZMod 2) K]

/-- The value of a group algebra element at a character. -/
noncomputable abbrev ft (χ : G →* K) : MonoidAlgebra (ZMod 2) G →ₐ[ZMod 2] K :=
  MonoidAlgebra.lift (ZMod 2) K G χ

omit [DecidableEq G] [Fintype K] [DecidableEq K] in
lemma ft_apply (χ : G →* K) (x : MonoidAlgebra (ZMod 2) G) :
    ft χ x = ∑ g, algebraMap (ZMod 2) K (x.coeff g) * χ g := by
  rw [ft, MonoidAlgebra.lift_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Algebra.smul_def]

omit [DecidableEq G] in
lemma coeff_mul' (x y : MonoidAlgebra (ZMod 2) G) (g : G) :
    (x * y).coeff g = ∑ h, x.coeff h * y.coeff (h⁻¹ * g) := by
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ (by simp)]

/-- The group algebra element with given coefficients. -/
noncomputable def ofFun (f : G → ZMod 2) : MonoidAlgebra (ZMod 2) G :=
  MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm f)

omit [CommGroup G] [DecidableEq G] in
@[simp] lemma coeff_ofFun (f : G → ZMod 2) (g : G) : (ofFun f).coeff g = f g := by
  simp [ofFun]

omit [CommGroup G] [Fintype G] [DecidableEq G] in
lemma ext' {x y : MonoidAlgebra (ZMod 2) G} (h : ∀ g, x.coeff g = y.coeff g) : x = y :=
  MonoidAlgebra.coeff_injective (Finsupp.ext h)

/-- The sum of all group elements. -/
noncomputable def E₀ (G : Type*) [CommGroup G] [Fintype G] : MonoidAlgebra (ZMod 2) G :=
  ofFun fun _ => 1

/-- The idempotent attached to a character, by the trace formula. -/
noncomputable def E (χ : G →* K) : MonoidAlgebra (ZMod 2) G :=
  ofFun fun g => Algebra.trace (ZMod 2) K (χ g⁻¹)

omit [DecidableEq G] [Fintype K] [DecidableEq K] in
lemma mul_E (χ : G →* K) (x : MonoidAlgebra (ZMod 2) G) (hx : ft χ x = 1) : x * E χ = E χ := by
  refine ext' fun g => ?_
  rw [coeff_mul']
  have : ∀ h : G, x.coeff h * (E χ).coeff (h⁻¹ * g)
      = Algebra.trace (ZMod 2) K (algebraMap (ZMod 2) K (x.coeff h) * χ h * χ g⁻¹) := by
    intro h
    rw [E, coeff_ofFun, mul_assoc, ← map_mul, ← Algebra.smul_def, map_smul, smul_eq_mul]
    congr 3
    simp [mul_comm]
  simp_rw [this]
  rw [← map_sum, ← Finset.sum_mul, ← ft_apply, hx, one_mul, E, coeff_ofFun]

omit [DecidableEq G] [Fintype K] [DecidableEq K] in
lemma mul_E₀ (x : MonoidAlgebra (ZMod 2) G) (hx : ft (1 : G →* K) x = 1) :
    x * E₀ G = E₀ G := by
  refine ext' fun g => ?_
  rw [coeff_mul']
  apply (algebraMap (ZMod 2) K).injective
  rw [ft_apply] at hx
  simpa [E₀] using hx

omit [CommGroup G] [DecidableEq G] [Fintype K] [DecidableEq K] in
lemma card_cast (hG : Odd (Fintype.card G)) : ((Fintype.card G : ℕ) : K) = 1 := by
  have : ((Fintype.card G : ℕ) : ZMod 2) = 1 := (ZMod.natCast_eq_one_iff_odd).2 hG
  rw [← map_natCast (algebraMap (ZMod 2) K), this, map_one]

omit [DecidableEq G] [Fintype K] [DecidableEq K] in
lemma ft_E₀ (hG : Odd (Fintype.card G)) : ft (1 : G →* K) (E₀ G) = 1 := by
  rw [ft_apply]
  simpa [E₀] using card_cast (K := K) hG

omit [DecidableEq G] [DecidableEq K] in
/-- If the values of `χ` fill `Kˣ`, the trace idempotent of `χ` has value 1 at `χ`. -/
lemma ft_E (hG : Odd (Fintype.card G)) (χ : G →* K) (hχ : ∀ u : Kˣ, ∃ g, χ g = u) :
    ft χ (E χ) = 1 := by
  classical
  rw [ft_apply]
  set m := Module.finrank (ZMod 2) K with hm
  have hmpos : 0 < m := Module.finrank_pos
  have hcard : Fintype.card K = 2 ^ m := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := K), ZMod.card]
  have h1 : ∀ g : G, algebraMap (ZMod 2) K ((E χ).coeff g) * χ g
      = ∑ i ∈ range m, χ g⁻¹ ^ 2 ^ i * χ g := by
    intro g
    rw [E, coeff_ofFun, FiniteField.algebraMap_trace_eq_sum_pow, Finset.sum_mul]
    simp [hm]
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.sum_eq_single 0]
  · have : ∀ g : G, χ g⁻¹ ^ 2 ^ 0 * χ g = 1 := by
      intro g
      rw [pow_zero, pow_one, ← map_mul, inv_mul_cancel, map_one]
    simp_rw [this]
    simpa using card_cast (K := K) hG
  · intro i hi hi0
    let ψ : G →* K :=
      { toFun := fun g => χ g⁻¹ ^ 2 ^ i * χ g
        map_one' := by simp
        map_mul' := fun a b => by simp only [mul_inv, map_mul, mul_pow]; ring }
    refine sum_hom_units_eq_zero ψ fun hψ => ?_
    obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Kˣ)
    obtain ⟨g, hg⟩ := hχ u
    have h2 : χ g⁻¹ ^ 2 ^ i * χ g = 1 := DFunLike.congr_fun hψ g
    have h3 : χ g⁻¹ * χ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have h4 : u ^ (2 ^ i - 1) = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, ← hg, Units.val_one]
      have h5 : χ g ^ 2 ^ i = χ g := by
        calc χ g ^ 2 ^ i = χ g ^ 2 ^ i * (χ g⁻¹ ^ 2 ^ i * χ g) := by rw [h2, mul_one]
          _ = (χ g⁻¹ * χ g) ^ 2 ^ i * χ g := by ring
          _ = χ g := by rw [h3, one_pow, one_mul]
      have h6 : χ g ≠ 0 := by rw [hg]; exact u.ne_zero
      apply mul_right_cancel₀ h6
      rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow, h5, one_mul]
    have h7 : 2 ^ m - 1 ∣ 2 ^ i - 1 := by
      rw [← hcard, ← Fintype.card_units, ← Nat.card_eq_fintype_card,
        ← orderOf_eq_card_of_forall_mem_zpowers hu]
      exact orderOf_dvd_of_pow_eq_one h4
    have h8 : 2 ^ i < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) (mem_range.1 hi)
    have h9 : 2 ≤ 2 ^ i := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (Nat.pos_of_ne_zero hi0)
    have := Nat.le_of_dvd (by omega) h7
    omega
  · intro h
    exact absurd (mem_range.2 hmpos) h

omit [DecidableEq G] [Fintype K] [DecidableEq K] in
/-- An element whose value at every character is 0 is 0. -/
lemma eq_zero_of_ft [HasEnoughRootsOfUnity K (Monoid.exponent G)] (hG : Odd (Fintype.card G))
    (x : MonoidAlgebra (ZMod 2) G) (hx : ∀ χ : G →* K, ft χ x = 0) : x = 0 := by
  classical
  refine ext' fun g => ?_
  have : Fintype (G →* Kˣ) := Fintype.ofFinite _
  -- evaluation at a group element, as a character of the dual group
  let ev : G → ((G →* Kˣ) →* K) := fun a =>
    { toFun := fun χ => (χ a : K), map_one' := by simp, map_mul' := fun a b => by simp }
  have hsum : ∀ a : G, a ≠ 1 → ∑ χ : G →* Kˣ, (χ a : K) = 0 := by
    intro a ha
    refine sum_hom_units_eq_zero (ev a) fun h => ?_
    obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G K ha
    exact hχ (Units.ext (DFunLike.congr_fun h χ))
  have hc : ((Fintype.card (G →* Kˣ) : ℕ) : K) = 1 := by
    rw [← Nat.card_eq_fintype_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G K,
      Nat.card_eq_fintype_card]
    exact card_cast hG
  have h1 : ∑ χ : G →* Kˣ, ft ((Units.coeHom K).comp χ) x * (χ g⁻¹ : K) = 0 :=
    Finset.sum_eq_zero fun χ _ => by rw [hx, zero_mul]
  simp_rw [ft_apply, Finset.sum_mul] at h1
  rw [Finset.sum_comm, Finset.sum_eq_single g] at h1
  · have h2 : ∀ χ : G →* Kˣ, algebraMap (ZMod 2) K (x.coeff g)
        * ((Units.coeHom K).comp χ) g * (χ g⁻¹ : K) = algebraMap (ZMod 2) K (x.coeff g) := by
      intro χ
      rw [mul_assoc]
      simp
    simp_rw [h2] at h1
    rw [Finset.sum_const, card_univ, nsmul_eq_mul, hc, one_mul] at h1
    simpa using h1
  · intro b _ hb
    have h2 : ∀ χ : G →* Kˣ, algebraMap (ZMod 2) K (x.coeff b)
        * ((Units.coeHom K).comp χ) b * (χ g⁻¹ : K)
        = algebraMap (ZMod 2) K (x.coeff b) * (χ (b * g⁻¹) : K) := by
      intro χ
      rw [mul_assoc]
      simp
    simp_rw [h2]
    rw [← Finset.mul_sum, hsum _ (by rwa [ne_eq, mul_inv_eq_one]), mul_zero]
  · intro h
    exact absurd (mem_univ g) h

/-! ### Supports -/

omit [DecidableEq G] [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod 2) K] in
lemma support_E₀ : (E₀ G).coeff.support.card = Fintype.card G := by
  have : (E₀ G).coeff.support = univ := by
    ext g; simp [E₀]
  rw [this, card_univ]

omit [DecidableEq G] in
/-- Half of the elements of `K` have trace 1. -/
lemma card_trace_eq_one :
    2 * #{u : Kˣ | Algebra.trace (ZMod 2) K u = 1} = Fintype.card K := by
  classical
  have hs := Algebra.trace_surjective (ZMod 2) K
  let T : K →+ ZMod 2 := (Algebra.trace (ZMod 2) K).toAddMonoidHom
  have h1 : #{x : K | T x = 0} = #{x : K | T x = 1} :=
    AddMonoidHom.card_fiber_eq_of_mem_range T (hs 0) (hs 1)
  have h2 : #{x : K | T x = 0} + #{x : K | T x = 1} = Fintype.card K := by
    rw [← card_univ, ← Finset.card_filter_add_card_filter_not (s := univ) (fun x : K => T x = 0)]
    congr 2
    ext x
    have : ∀ a : ZMod 2, a = 1 ↔ ¬ a = 0 := by decide
    simp [this]
  have h3 : #{u : Kˣ | Algebra.trace (ZMod 2) K u = 1} = #{x : K | T x = 1} := by
    refine Finset.card_bij (fun u _ => (u : K)) ?_ ?_ ?_
    · intro u hu
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2⟩
    · intro a _ b _ h; exact Units.ext h
    · intro x hx
      have hx' : T x = 1 := by simpa using hx
      have hx0 : x ≠ 0 := by rintro rfl; simp at hx'
      exact ⟨Units.mk0 x hx0, by simpa [T] using hx', rfl⟩
  omega

omit [DecidableEq G] in
/-- `|Kˣ| · 2 · |supp E χ| = |G| · |K|` when the values of `χ` fill `Kˣ`. -/
lemma support_E (χ : G →* K) (hχ : ∀ u : Kˣ, ∃ g, χ g = u) :
    Fintype.card Kˣ * (2 * (E χ).coeff.support.card) = Fintype.card G * Fintype.card K := by
  classical
  let ψ : G →* Kˣ := χ.toHomUnits
  have hψ : ∀ g, (ψ g : K) = χ g := fun g => rfl
  have hsurj : ∀ u : Kˣ, u ∈ Set.range ψ := by
    intro u
    obtain ⟨g, hg⟩ := hχ u
    exact ⟨g, Units.ext (by rw [hψ, hg])⟩
  have hfib : ∀ u : Kˣ, #{g | ψ g = u} = #{g | ψ g = 1} := fun u =>
    MonoidHom.card_fiber_eq_of_mem_range ψ (hsurj u) (hsurj 1)
  have h1 : Fintype.card G = Fintype.card Kˣ * #{g | ψ g = 1} := by
    rw [← card_univ (α := G),
      Finset.card_eq_sum_card_fiberwise (f := ψ) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
    simp_rw [hfib]
    simp
  have h2 : (E χ).coeff.support.card = #{g | Algebra.trace (ZMod 2) K (ψ g) = 1} := by
    refine Finset.card_bij (fun g _ => g⁻¹) ?_ ?_ ?_
    · intro g hg
      have h0 : Algebra.trace (ZMod 2) K (χ g⁻¹) ≠ 0 := by simpa [E] using hg
      have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      simpa only [mem_filter, mem_univ, true_and, hψ] using this _ h0
    · intro a _ b _ h; exact inv_injective h
    · intro g hg
      refine ⟨g⁻¹, ?_, inv_inv g⟩
      have h0 : Algebra.trace (ZMod 2) K (χ g) = 1 := by
        simpa only [mem_filter, mem_univ, true_and, hψ] using hg
      rw [Finsupp.mem_support_iff, E, coeff_ofFun, inv_inv, h0]
      exact one_ne_zero
  have h3 : #{g | Algebra.trace (ZMod 2) K (ψ g) = 1}
      = #{u : Kˣ | Algebra.trace (ZMod 2) K u = 1} * #{g | ψ g = 1} := by
    rw [Finset.card_eq_sum_card_fiberwise (f := ψ)
      (t := {u : Kˣ | Algebra.trace (ZMod 2) K u = 1}) (fun g hg => by simpa using hg)]
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← hfib u, Finset.filter_filter]
    congr 1
    ext g
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by rw [h]; exact hu, h⟩
  rw [h2, h3, h1, ← card_trace_eq_one (K := K)]
  ring

end fourier

/-! ### Mersenne primes -/

/-- The group `C_p × C_p`, written multiplicatively. -/
abbrev Csq (p : ℕ) : Type := Multiplicative (ZMod p) × Multiplicative (ZMod p)

theorem mersenne (p m : ℕ) [hp : Fact p.Prime] (hpm : p + 1 = 2 ^ m) :
    (∀ e : MonoidAlgebra (ZMod 2) (Csq p), IsPrimitiveIdempotent e →
      e = E₀ (Csq p) ∨ e.coeff.support.card = p * 2 ^ (m - 1)) ∧
    IsPrimitiveIdempotent (E₀ (Csq p)) ∧
    (E₀ (Csq p)).coeff.support.card = p ^ 2 ∧
    ∃ e : MonoidAlgebra (ZMod 2) (Csq p), IsPrimitiveIdempotent e ∧
      e.coeff.support.card = p * 2 ^ (m - 1) := by
  classical
  have hp2 := hp.out.two_le
  have hm : m ≠ 0 := by rintro rfl; omega
  let K := GaloisField 2 m
  have : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = p + 1 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 m hm, hpm]
  have hKu : Fintype.card Kˣ = p := by rw [Fintype.card_units, hK]; rfl
  have hGc : Fintype.card (Csq p) = p ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_multiplicative, ZMod.card, sq]
  have hodd : Odd (Fintype.card (Csq p)) := by
    rw [hGc]
    apply Odd.pow
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [Nat.odd_iff]
    rw [Nat.succ_eq_add_one, pow_succ] at hpm
    omega
  have hexp : Monoid.exponent (Csq p) ∣ p := by
    refine Monoid.exponent_dvd_of_forall_pow_eq_one fun g => ?_
    ext <;> apply Multiplicative.toAdd.injective <;> simp
  have hroots : HasEnoughRootsOfUnity K p := by
    obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Kˣ)
    have ho : orderOf u = p := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, hKu]
    refine ⟨⟨(u : K), ?_⟩, inferInstance⟩
    rw [IsPrimitiveRoot.coe_units_iff, ← ho]
    exact IsPrimitiveRoot.orderOf u
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hroots' : HasEnoughRootsOfUnity K (Monoid.exponent (Csq p)) :=
    HasEnoughRootsOfUnity.of_dvd K hexp
  -- a nontrivial character takes every nonzero value
  have hfill : ∀ χ : Csq p →* K, χ ≠ 1 → ∀ u : Kˣ, ∃ g, χ g = u := by
    intro χ hχ u
    have hr : χ.toHomUnits.range ≠ ⊥ := by
      intro h
      rw [MonoidHom.range_eq_bot_iff] at h
      apply hχ
      ext g
      have : (χ.toHomUnits g : K) = 1 := by rw [h]; rfl
      exact this
    have : Fact (Nat.card Kˣ).Prime := ⟨by rw [Nat.card_eq_fintype_card, hKu]; exact hp.out⟩
    have ht := (Subgroup.eq_bot_or_eq_top_of_prime_card χ.toHomUnits.range).resolve_left hr
    have hu : u ∈ χ.toHomUnits.range := by rw [ht]; trivial
    obtain ⟨g, hg⟩ := hu
    exact ⟨g, by rw [← hg]; rfl⟩
  have hsupp : ∀ χ : Csq p →* K, χ ≠ 1 → (E χ).coeff.support.card = p * 2 ^ (m - 1) := by
    intro χ hχ
    have h := support_E χ (hfill χ hχ)
    rw [hKu, hGc, hK, hpm] at h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    apply Nat.eq_of_mul_eq_mul_left (show 0 < p * 2 by omega)
    rw [mul_assoc, h, Nat.succ_sub_one, Nat.succ_eq_add_one, pow_succ 2 k]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    by_contra hcon
    push Not at hcon
    refine he.ne_zero (eq_zero_of_ft (K := K) hodd e fun χ => ?_)
    by_contra hne
    by_cases hχ : χ = 1
    · subst hχ
      exact hcon.1 (eq_of_absorb (ft (1 : Csq p →* K)).toRingHom (ft_E₀ hodd) mul_E₀ he hne)
    · apply hcon.2
      rw [eq_of_absorb (ft χ).toRingHom (ft_E hodd χ (hfill χ hχ)) (mul_E χ) he hne]
      exact hsupp χ hχ
  · exact primitive_of_absorb (ft (1 : Csq p →* K)).toRingHom (ft_E₀ hodd) mul_E₀
  · rw [support_E₀, hGc]
  · have ha : (Multiplicative.ofAdd (1 : ZMod p), (1 : Multiplicative (ZMod p))) ≠ 1 := by
      intro h
      have h1 := congrArg (fun x => Multiplicative.toAdd x.1) h
      exact one_ne_zero (α := ZMod p) h1
    obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Csq p) K ha
    have hχ : (Units.coeHom K).comp φ ≠ 1 := fun h => hφ (Units.ext (DFunLike.congr_fun h _))
    exact ⟨E ((Units.coeHom K).comp φ),
      primitive_of_absorb (ft _).toRingHom (ft_E hodd _ (hfill _ hχ)) (mul_E _), hsupp _ hχ⟩

/-! ### The case `p = 31` -/

/-- Every primitive idempotent of `F_2[C_31 × C_31]` is the sum of all 961 group elements or
has support 496. -/
theorem support_card
    (e : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 31) × Multiplicative (ZMod 31)))
    (he : IsPrimitiveIdempotent e) :
    ((∀ g, e.coeff g = 1) ∧ e.coeff.support.card = 961) ∨ e.coeff.support.card = 496 := by
  have : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  obtain ⟨h1, _, h3, _⟩ := mersenne 31 5 (by norm_num)
  rcases h1 e he with rfl | h
  · exact Or.inl ⟨fun g => by simp [E₀], by rw [h3]; norm_num⟩
  · exact Or.inr (by rw [h]; norm_num)

/-- **The minimum support of a primitive idempotent of `F_2[C_31 × C_31]` is 496.** -/
theorem minimum_support :
    IsLeast {n : ℕ | ∃ e : MonoidAlgebra (ZMod 2)
        (Multiplicative (ZMod 31) × Multiplicative (ZMod 31)),
      IsPrimitiveIdempotent e ∧ e.coeff.support.card = n} 496 := by
  have : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  obtain ⟨_, _, _, e, he, h4⟩ := mersenne 31 5 (by norm_num)
  refine ⟨⟨e, he, by rw [h4]; norm_num⟩, ?_⟩
  rintro n ⟨f, hf, rfl⟩
  rcases support_card f hf with h | h
  · rw [h.2]; norm_num
  · rw [h]

end SparsestIdempotent

#print axioms SparsestIdempotent.mersenne
#print axioms SparsestIdempotent.support_card
#print axioms SparsestIdempotent.minimum_support
