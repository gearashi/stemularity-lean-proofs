module

public import Kourovka2197.Prod

@[expose] public section

/-!
# Kourovka 21.97, part 2: Frobenius groups `C_r ⋊ C_s` with ratio `(r - 1) / s`
-/

namespace Kourovka2197

/-- The group of maps `t ↦ k t + x` with `x` in a field `K` and `k` in a subgroup `S` of `Kˣ`. -/
@[ext] structure Aff (K : Type) [Field K] (S : Subgroup Kˣ) where
  x : K
  k : S

namespace Aff

variable {K : Type} [Field K] {S : Subgroup Kˣ}

/-- the multiplier as an element of `K` -/
def u (g : Aff K S) : K := ((g.k : Kˣ) : K)

instance : Mul (Aff K S) := ⟨fun a b => ⟨a.x + a.u * b.x, a.k * b.k⟩⟩
instance : One (Aff K S) := ⟨⟨0, 1⟩⟩
instance : Inv (Aff K S) := ⟨fun a => ⟨-(((a.k⁻¹ : S) : Kˣ) : K) * a.x, a.k⁻¹⟩⟩

@[simp] theorem mul_x (a b : Aff K S) : (a * b).x = a.x + a.u * b.x := rfl
@[simp] theorem mul_k (a b : Aff K S) : (a * b).k = a.k * b.k := rfl
@[simp] theorem one_x : (1 : Aff K S).x = 0 := rfl
@[simp] theorem one_k : (1 : Aff K S).k = 1 := rfl
@[simp] theorem mul_u (a b : Aff K S) : (a * b).u = a.u * b.u := by simp [u]
@[simp] theorem one_u : (1 : Aff K S).u = 1 := by simp [u]

theorem u_ne_zero (a : Aff K S) : a.u ≠ 0 := Units.ne_zero _

instance : Group (Aff K S) :=
  Group.ofLeftAxioms
    (fun a b c => by
      ext
      · simp only [mul_x, mul_u]; ring
      · simp [mul_assoc])
    (fun a => by ext <;> simp)
    (fun a => by
      have h : ((((a.k⁻¹ : S) : Kˣ) : K)) * a.x + -(((a.k⁻¹ : S) : Kˣ) : K) * a.x = 0 := by ring
      ext
      · change -(((a.k⁻¹ : S) : Kˣ) : K) * a.x + (((a.k⁻¹ : S) : Kˣ) : K) * a.x = 0
        ring
      · change (((a.k⁻¹ * a.k : S) : Kˣ) : K) = ((1 : S) : Kˣ)
        simp)

/-- `Aff K S` as a set of pairs. -/
def equivProd : Aff K S ≃ K × S where
  toFun g := (g.x, g.k)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_eq : Nat.card (Aff K S) = Nat.card K * Nat.card S := by
  rw [Nat.card_congr equivProd, Nat.card_prod]

instance [Finite K] : Finite (Aff K S) := Finite.of_equiv _ equivProd.symm

/-- The automorphism of `Aff K S` given by conjugation with `t ↦ α t + b`. -/
def conjAut (b : K) (α : Kˣ) : MulAut (Aff K S) where
  toFun g := ⟨α * g.x + b * (1 - g.u), g.k⟩
  invFun g := ⟨((α⁻¹ : Kˣ) : K) * (g.x - b * (1 - g.u)), g.k⟩
  left_inv g := by
    ext
    · change ((α⁻¹ : Kˣ) : K) * (α * g.x + b * (1 - g.u) - b * (1 - g.u)) = g.x
      rw [add_sub_cancel_right, ← mul_assoc, Units.inv_mul, one_mul]
    · rfl
  right_inv g := by
    ext
    · change (α : K) * (((α⁻¹ : Kˣ) : K) * (g.x - b * (1 - g.u))) + b * (1 - g.u) = g.x
      rw [← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]
    · rfl
  map_mul' g h := by
    ext
    · change (α : K) * (g.x + g.u * h.x) + b * (1 - (g * h).u) =
        (α * g.x + b * (1 - g.u)) + g.u * (α * h.x + b * (1 - h.u))
      rw [mul_u]; ring
    · rfl

@[simp] theorem conjAut_x (b : K) (α : Kˣ) (g : Aff K S) :
    (conjAut b α g).x = α * g.x + b * (1 - g.u) := rfl
@[simp] theorem conjAut_k (b : K) (α : Kˣ) (g : Aff K S) : (conjAut b α g).k = g.k := rfl

theorem trans_pow (x : K) (n : ℕ) : ((⟨x, 1⟩ : Aff K S) ^ n) = ⟨n * x, 1⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext
    · simp [u]; ring
    · simp

theorem pow_k (g : Aff K S) (n : ℕ) : (g ^ n).k = g.k ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_k, ih, pow_succ]

end Aff

open Aff

variable {r : ℕ} [Fact r.Prime] {S : Subgroup (ZMod r)ˣ}

theorem aff_k_eq_one_iff (g : Aff (ZMod r) S) : g.k = 1 ↔ g ^ r = 1 := by
  constructor
  · intro h
    have : g = ⟨g.x, 1⟩ := by ext <;> simp [h]
    rw [this, trans_pow]
    ext <;> simp
  · intro h
    have h1 : g.k ^ r = 1 := by rw [← pow_k, h]; rfl
    have h2 : ((g.k : (ZMod r)ˣ)) ^ r = 1 := by exact_mod_cast congrArg Subtype.val h1
    have h3 : ((g.k : (ZMod r)ˣ)) ^ (r - 1) = 1 := ZMod.units_pow_card_sub_one_eq_one r _
    have h4 : (g.k : (ZMod r)ˣ) = 1 := by
      have h5 : (g.k : (ZMod r)ˣ) ^ (r - 1 + 1) = 1 := by
        rwa [Nat.sub_add_cancel (Fact.out : r.Prime).pos]
      rwa [pow_succ, h3, one_mul] at h5
    exact Subtype.ext h4

/-- `|Aut (C_r ⋊ S)| = r (r - 1)` for `r` prime and `S ≠ 1`. -/
theorem card_mulAut_aff (hS : ∃ k0 ∈ S, k0 ≠ 1) :
    Nat.card (MulAut (Aff (ZMod r) S)) = r * (r - 1) := by
  obtain ⟨k0, hk0, hne⟩ := hS
  have hne' : (1 : ZMod r) - (k0 : ZMod r) ≠ 0 := by
    intro h
    exact hne (Units.ext (sub_eq_zero.mp h).symm)
  have hbij : Function.Bijective
      (fun q : ZMod r × (ZMod r)ˣ => (conjAut q.1 q.2 : MulAut (Aff (ZMod r) S))) := by
    constructor
    · rintro ⟨b, α⟩ ⟨b', α'⟩ h
      have key : ∀ g, conjAut (S := S) b α g = conjAut b' α' g := fun g => DFunLike.congr_fun h g
      have e1 := congrArg Aff.x (key ⟨1, 1⟩)
      have e2 := congrArg Aff.x (key ⟨0, ⟨k0, hk0⟩⟩)
      simp only [conjAut_x, u, mul_one, mul_zero, zero_add, OneMemClass.coe_one, Units.val_one,
        sub_self, add_zero] at e1 e2
      exact Prod.ext (mul_right_cancel₀ hne' e2) (Units.ext e1)
    · intro φ
      have hk : ∀ g : Aff (ZMod r) S, g.k = 1 → (φ g).k = 1 := by
        intro g hg
        rw [aff_k_eq_one_iff] at hg ⊢
        rw [← map_pow, hg, map_one]
      -- translations
      let f : ZMod r →+ ZMod r :=
        { toFun := fun x => (φ ⟨x, 1⟩).x
          map_zero' := by
            have : (⟨0, 1⟩ : Aff (ZMod r) S) = 1 := rfl
            rw [this, map_one]; rfl
          map_add' := fun x y => by
            have h : (⟨x + y, 1⟩ : Aff (ZMod r) S) = ⟨x, 1⟩ * ⟨y, 1⟩ := by
              ext <;> simp [u]
            rw [h, map_mul, mul_x]
            have := hk ⟨x, 1⟩ rfl
            simp [u, this] }
      have hf : ∀ x, φ ⟨x, 1⟩ = ⟨f x, 1⟩ := fun x => Aff.ext rfl (hk _ rfl)
      have hlin : ∀ x, f x = f 1 * x := by
        intro x
        have := (AddMonoidHom.toZModLinearMap r f).map_smul x 1
        simpa [mul_comm] using this
      have hf1 : f 1 ≠ 0 := by
        intro h
        have : φ ⟨1, 1⟩ = φ 1 := by rw [hf, h, map_one]; rfl
        have := congrArg Aff.x (φ.injective this)
        exact one_ne_zero this
      -- the multiplier is preserved
      have hu : ∀ g : Aff (ZMod r) S, (φ g).k = g.k := by
        intro g
        have h : g * ⟨1, 1⟩ = ⟨g.u, 1⟩ * g := by
          ext
          · simp [u]; ring
          · simp
        have h2 := congrArg Aff.x (congrArg φ h)
        rw [map_mul, map_mul, hf, hf, hlin g.u] at h2
        have h3 : (φ g).u * f 1 = f 1 * g.u := by
          simpa [u, add_comm] using h2
        have h4 : (φ g).u = g.u := by
          rw [mul_comm] at h3
          exact mul_left_cancel₀ hf1 h3
        exact Subtype.ext (Units.ext h4)
      let g0 : Aff (ZMod r) S := ⟨0, ⟨k0, hk0⟩⟩
      refine ⟨((φ g0).x * (1 - (k0 : ZMod r))⁻¹, Units.mk0 (f 1) hf1), MulEquiv.ext fun g => ?_⟩
      refine Aff.ext ?_ (hu g).symm
      have hg : g = ⟨g.x, 1⟩ * ⟨0, g.k⟩ := by ext <;> simp
      have hcomm : (⟨0, g.k⟩ : Aff (ZMod r) S) * g0 = g0 * ⟨0, g.k⟩ := by
        ext
        · simp [g0]
        · simp [g0, mul_comm]
      have h5 := congrArg Aff.x (congrArg φ hcomm)
      rw [map_mul, map_mul, mul_x, mul_x] at h5
      have e1 : (φ (⟨0, g.k⟩ : Aff (ZMod r) S)).u = g.u := by simp [u, hu]
      have e2 : (φ g0).u = (k0 : ZMod r) := by simp [u, hu, g0]
      rw [e1, e2] at h5
      have e3 : (φ g).x = f g.x + (φ (⟨0, g.k⟩ : Aff (ZMod r) S)).x := by
        conv_lhs => rw [hg, map_mul, hf, mul_x]
        simp [u]
      change (f 1) * g.x + (φ g0).x * (1 - (k0 : ZMod r))⁻¹ * (1 - g.u) = (φ g).x
      rw [e3, hlin g.x, add_right_inj]
      field_simp
      linear_combination -h5
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_prod, Nat.card_zmod,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime (Fact.out : r.Prime)]

/-- For `r = 1 + d s` prime and `s > 1` there is a group of order `r s` whose ratio is `d`. -/
theorem exists_frobenius {r d s : ℕ} (hr : r.Prime) (h : r = 1 + d * s) (hs : 1 < s) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G), Nat.card G = r * s ∧ autRatio G = d := by
  have := Fact.mk hr
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h0
    · rw [zero_mul] at h; exact absurd (h ▸ hr) (by norm_num)
    · exact h0
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod r)ˣ)
  have hord : orderOf g = d * s := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hr, h]
    omega
  have hord' : orderOf (g ^ d) = s := by
    rw [orderOf_pow_of_dvd hd.ne' (by rw [hord]; exact dvd_mul_right _ _), hord,
      Nat.mul_div_cancel_left _ hd]
  let S : Subgroup (ZMod r)ˣ := Subgroup.zpowers (g ^ d)
  have hS : Nat.card S = s := by rw [Nat.card_zpowers, hord']
  have hne : ∃ k0 ∈ S, k0 ≠ 1 := by
    refine ⟨g ^ d, Subgroup.mem_zpowers _, fun h1 => ?_⟩
    rw [h1, orderOf_one] at hord'
    omega
  have hc : Nat.card (Aff (ZMod r) S) = r * s := by rw [Aff.card_eq, Nat.card_zmod, hS]
  refine ⟨Aff (ZMod r) S, inferInstance, inferInstance, hc, ?_⟩
  have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne_zero
  have hs0 : (s : ℚ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  have : r - 1 = d * s := by omega
  rw [autRatio, card_mulAut_aff hne, hc, this]
  push_cast
  field_simp

end Kourovka2197
