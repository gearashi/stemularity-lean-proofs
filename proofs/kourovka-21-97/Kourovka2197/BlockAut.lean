module

public import Kourovka2197.Block
public import Kourovka2197.FieldPart

@[expose] public section

/-!
# Kourovka 21.97, part 5: the automorphism group of the block group
-/

namespace Kourovka2197

open Blk

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Finite F] [Algebra (ZMod p) F]

/-- The block group: `x y : F`, `z : F_p ^ 2`, `k` a power of `c`, with
`π t = (Tr t, Tr (c t))`. -/
abbrev BG (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (ZMod p) F] (c : Fˣ) : Type :=
  Blk (trPair p (c : F)).toAddMonoidHom (Subgroup.zpowers c)

/-- `π` as an additive map -/
noncomputable abbrev pr (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (ZMod p) F] (c : Fˣ) :
    F →+ ZMod p × ZMod p := (trPair p (c : F)).toAddMonoidHom

/-- the generator of the last coordinate -/
def gen (c : Fˣ) : Subgroup.zpowers c := ⟨c, Subgroup.mem_zpowers c⟩

theorem p_smul (z : ZMod p × ZMod p) : p • z = 0 := by
  ext <;> simp

/-- The diagonal automorphisms. -/
noncomputable def diag (c α : Fˣ) (β : (ZMod p)ˣ) : MulAut (BG p c) :=
  diagAut α (Units.map (algebraMap (ZMod p) F).toMonoidHom β)
    (DistribMulAction.toAddEquiv (ZMod p × ZMod p) β) (by
      intro t
      change (β : ZMod p) • trPair p (c : F) t = trPair p (c : F) (algebraMap (ZMod p) F β * t)
      rw [← Algebra.smul_def, map_smul])

omit [Finite F] in
theorem diag_apply (c α : Fˣ) (β : (ZMod p)ˣ) (g : BG p c) :
    diag c α β g = ⟨α * g.x, algebraMap (ZMod p) F β * ((α : F)⁻¹ * g.y), (β : ZMod p) • g.z, g.k⟩ :=
  rfl

theorem coprime_card : Nat.Coprime p (Nat.card Fˣ) := by
  have hp : p.Prime := Fact.out
  have := Fintype.ofFinite F
  obtain ⟨n, hn⟩ : ∃ n, Nat.card F = p ^ n := by
    refine ⟨Module.finrank (ZMod p) F, ?_⟩
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hn
    have : 1 < Nat.card F := Finite.one_lt_card
    omega
  rw [Nat.card_units, hn]
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro h
  have h1 : p ∣ p ^ n := dvd_pow_self p hn0
  have h2 : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp.pos
  have h3 := (Nat.dvd_sub h1 h)
  have h4 : p ^ n - (p ^ n - 1) = 1 := by omega
  rw [h4] at h3
  exact hp.one_lt.ne' (Nat.dvd_one.mp h3)

/-- The normal Sylow `p`-subgroup is described by an equation. -/
theorem k_eq_one_iff (c : Fˣ) (g : BG p c) : g.k = 1 ↔ g ^ (p * p) = 1 := by
  have hchar : (p : F) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) F), ZMod.natCast_self, map_zero]
  constructor
  · intro h
    have h1 := pow_xy g h p
    rw [hchar, zero_mul, zero_mul] at h1
    have h2 : g ^ p = W _ _ (g ^ p).z := by
      ext1
      · exact h1.1
      · exact h1.2
      · rfl
      · rw [pow_k, h, one_pow]; rfl
    rw [pow_mul, h2, W_pow, p_smul]
    rfl
  · intro h
    have h1 : g.k ^ (p * p) = 1 := by rw [← pow_k, h]; rfl
    have h2 : (g.k : Fˣ) ^ (p * p) = 1 := by exact_mod_cast congrArg Subtype.val h1
    have h3 : (g.k : Fˣ) ^ (Nat.card Fˣ) = 1 := pow_card_eq_one'
    have hcop : Nat.Coprime (p * p) (Nat.card Fˣ) :=
      Nat.Coprime.mul_left (coprime_card (F := F)) (coprime_card (F := F))
    have h4 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one h3)
    rw [hcop.gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at h4
    exact Subtype.ext h4

theorem map_k {c : Fˣ} (φ : MulAut (BG p c)) {g : BG p c} (h : g.k = 1) : (φ g).k = 1 := by
  rw [k_eq_one_iff] at h ⊢
  rw [← map_pow, h, map_one]

omit [Finite F] in
theorem u_of_k {c : Fˣ} {g : BG p c} (h : g.k = 1) : g.u = 1 := by simp [u, h]

section Classify

variable (hn : (Module.finrank (ZMod p) F).Prime) (hbig : p ^ 4 < Module.finrank (ZMod p) F)
  {c : Fˣ} (hc : (c : F) ∉ Set.range (algebraMap (ZMod p) F))

include hn hbig hc

/-- The image of one of the two eigenspaces is one of the two eigenspaces. -/
theorem eigen (θ : F → BG p c) (hadd : ∀ x y, θ (x + y) = θ x * θ y) (hk : ∀ x, (θ x).k = 1)
    (hinj : ∀ x, θ x = 1 → x = 0) {d : F}
    (hx : ∀ x, (θ (c * x)).x = d * (θ x).x) (hy : ∀ x, (θ (c * x)).y = d⁻¹ * (θ x).y)
    (hz : ∀ x, (θ (c * x)).z = (θ x).z) :
    (∃ α : F, α ≠ 0 ∧ ∃ σ : F ≃ₐ[ZMod p] F, σ c = d ∧ ∀ x, θ x = X _ _ (α * σ x)) ∨
    (∃ α : F, α ≠ 0 ∧ ∃ σ : F ≃ₐ[ZMod p] F, σ c = d⁻¹ ∧ ∀ x, θ x = Y _ _ (α * σ x)) := by
  have hodd : Module.finrank (ZMod p) F ≠ 2 := by
    have : 2 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left (Fact.out : p.Prime).two_le 4
    omega
  have h0 : θ 0 = 1 := by
    have := hadd 0 0
    rw [add_zero] at this
    exact (mul_eq_left.mp this.symm)
  let f : F →+ F :=
    { toFun := fun x => (θ x).x
      map_zero' := by rw [h0]; rfl
      map_add' := fun x y => by rw [hadd, mul_x, u_of_k (hk x), one_mul] }
  let g : F →+ F :=
    { toFun := fun x => (θ x).y
      map_zero' := by rw [h0]; rfl
      map_add' := fun x y => by rw [hadd, mul_y, u_of_k (hk x), inv_one, one_mul] }
  have hc1 : (c : F) - 1 ≠ 0 := by
    intro h
    exact hc ⟨1, by rw [map_one]; exact (sub_eq_zero.mp h).symm⟩
  -- as soon as one of the two components vanishes, so does the last one
  have hzz : (∀ x y, (θ x).x * (θ y).y = 0) → ∀ x, (θ x).z = 0 := by
    intro h x
    have h1 : ∀ x y, (θ (x + y)).z = (θ x).z + (θ y).z := by
      intro x y
      rw [hadd, mul_z, u_of_k (hk x), inv_one, one_mul, h, map_zero, add_zero]
    have h2 := h1 (((c : F) - 1)⁻¹ * x) x
    have h3 : ((c : F) - 1)⁻¹ * x + x = c * (((c : F) - 1)⁻¹ * x) := by
      field_simp
      ring
    rw [h3, hz] at h2
    simpa using h2
  by_cases hf0 : ∀ x, f x = 0
  · by_cases hg0 : ∀ x, g x = 0
    · exfalso
      have h1 := hzz (fun x y => by
        have : (θ x).x = 0 := hf0 x
        rw [this, zero_mul])
      apply one_ne_zero (α := F)
      apply hinj
      ext1
      · exact hf0 1
      · exact hg0 1
      · exact h1 1
      · exact hk 1
    · right
      push Not at hg0
      obtain ⟨h1, σ, hσ, h2⟩ := semilinear hn hc g hy hg0
      refine ⟨g 1, h1, σ, hσ, fun x => ?_⟩
      ext1
      · exact hf0 x
      · exact h2 x
      · exact hzz (fun x y => by
          have : (θ x).x = 0 := hf0 x
          rw [this, zero_mul]) x
      · exact hk x
  · push Not at hf0
    obtain ⟨h1, σ, hσ, h2⟩ := semilinear hn hc f hx hf0
    by_cases hg0 : ∀ x, g x = 0
    · left
      refine ⟨f 1, h1, σ, hσ, fun x => ?_⟩
      ext1
      · exact h2 x
      · exact hg0 x
      · exact hzz (fun x y => by
          have : (θ y).y = 0 := hg0 y
          rw [this, mul_zero]) x
      · exact hk x
    · exfalso
      push Not at hg0
      obtain ⟨_, τ, hτ, _⟩ := semilinear hn hc g hy hg0
      apply no_inverse hn hodd hc σ τ
      rw [hσ, hτ]
      apply mul_inv_cancel₀
      rw [← hσ]
      simp

/-- The diagonal case. -/
theorem diag_case (ψ : MulAut (BG p c)) {k0 : Subgroup.zpowers c} (hT : ψ (T _ _ (gen c)) = T _ _ k0)
    {α α' : F} (hα : α ≠ 0) (hα' : α' ≠ 0) {σ σ' : F ≃ₐ[ZMod p] F}
    (hσ : σ c = ((k0 : Fˣ) : F)) (hσ' : σ' c = ((k0 : Fˣ) : F))
    (hX : ∀ x, ψ (X _ _ x) = X _ _ (α * σ x)) (hY : ∀ x, ψ (Y _ _ x) = Y _ _ (α' * σ' x)) :
    ∃ (a : Fˣ) (β : (ZMod p)ˣ), ψ = diag c a β := by
  obtain rfl : σ = σ' := algEquiv_ext hn hc (hσ.trans hσ'.symm)
  have hW : ∀ t, ψ (W _ _ (pr p c t)) = W _ _ (pr p c (α * α' * σ t)) := by
    intro t
    have h1 := X_Y (π := pr p c) (C := Subgroup.zpowers c) t 1
    rw [mul_one] at h1
    have h2 := congrArg ψ h1
    rw [map_mul, map_mul, map_mul, hX, hY, X_Y] at h2
    have h3 := mul_right_cancel h2
    rw [← h3, map_one]
    congr 2
    ring
  have hsurj : Function.Surjective (pr p c) := trPair_surjective hc
  have hW' : ∀ z, ψ (W _ _ z) = W _ _ (ψ (W _ _ z)).z := by
    intro z
    obtain ⟨t, rfl⟩ := hsurj z
    rw [hW]
    rfl
  let ζ : ZMod p × ZMod p →+ ZMod p × ZMod p :=
    { toFun := fun z => (ψ (W _ _ z)).z
      map_zero' := by rw [W_zero, map_one]; rfl
      map_add' := fun z z' => by rw [← W_mul, map_mul, hW' z, hW' z', W_mul]; rfl }
  have hζ : ∀ t, ζ (trPair p (c : F) t) = trPair p (c : F) (α * α' * σ t) := by
    intro t
    change (ψ (W _ _ (pr p c t))).z = pr p c _
    rw [hW]; rfl
  obtain ⟨hs, β, hβ⟩ := rigid hn hbig hc σ (mul_ne_zero hα hα') ζ hζ
  subst hs
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [map_zero] at hβ
    exact mul_ne_zero hα hα' hβ
  have hk0 : k0 = gen c := Subtype.ext (Units.ext hσ.symm)
  rw [hk0] at hT
  refine ⟨Units.mk0 α hα, Units.mk0 β hβ0, MulEquiv.ext fun g => ?_⟩
  have hTk : ∀ k, ψ (T _ _ k) = T _ _ k := by
    intro k
    obtain ⟨n, hn'⟩ : ∃ n : ℕ, gen c ^ n = k := by
      have h1 : (k : Fˣ) ∈ Submonoid.powers c := (mem_powers_iff_mem_zpowers).mpr k.2
      obtain ⟨n, h2⟩ := h1
      exact ⟨n, Subtype.ext (by simpa [gen] using h2)⟩
    rw [← hn', ← T_pow, map_pow, hT]
  obtain ⟨t, ht⟩ := hsurj g.z
  have hα'2 : α' = algebraMap (ZMod p) F β * α⁻¹ := by
    rw [← hβ]
    field_simp
  conv_lhs => rw [decomp g, ← ht]
  rw [map_mul, map_mul, map_mul, hX, hY, hW, hTk, diag_apply]
  have h5 : pr p c (α * α' * (1 : F ≃ₐ[ZMod p] F) t) = β • g.z := by
    rw [hβ, ← ht]
    change trPair p (c : F) (algebraMap (ZMod p) F β * t) = β • trPair p (c : F) t
    rw [← Algebra.smul_def, map_smul]
  rw [h5]
  ext1
  · simp
  · simp [hα'2, mul_assoc]
  · simp
  · simp

/-- An automorphism that maps the generator of the last coordinate into the last coordinate is
diagonal, or diagonal after the swap. -/
theorem normal_form (ψ : MulAut (BG p c)) {k0 : Subgroup.zpowers c}
    (hT : ψ (T _ _ (gen c)) = T _ _ k0) :
    ∃ (a : Fˣ) (β : (ZMod p)ˣ), ψ = diag c a β ∨ ψ = diag c a β * swap _ _ := by
  have hodd : Module.finrank (ZMod p) F ≠ 2 := by
    have : 2 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left (Fact.out : p.Prime).two_le 4
    omega
  have hκ : ((k0 : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have hc0 : (c : F) ≠ 0 := Units.ne_zero _
  -- the first eigenspace
  have relX : ∀ x, T _ _ k0 * ψ (X _ _ x) = ψ (X _ _ (c * x)) * T _ _ k0 := by
    intro x
    rw [← hT, ← map_mul, ← map_mul, T_X]
    rfl
  have kX : ∀ x, (ψ (X _ _ x)).k = 1 := fun x => map_k ψ rfl
  have kY : ∀ x, (ψ (Y _ _ x)).k = 1 := fun x => map_k ψ rfl
  have HX := eigen hn hbig hc (fun x => ψ (X _ _ x)) (d := ((k0 : Fˣ) : F))
    (fun x y => by rw [← map_mul, X_mul]) kX
    (fun x h => by
      have h1 : ψ (X _ _ x) = ψ 1 := by rw [map_one]; exact h
      exact congrArg Blk.x (ψ.injective h1))
    (fun x => by simpa using (congrArg Blk.x (relX x)).symm)
    (fun x => by simpa using (congrArg Blk.y (relX x)).symm)
    (fun x => by simpa using (congrArg Blk.z (relX x)).symm)
  -- the second eigenspace
  have relY : ∀ x, T _ _ k0 * ψ (Y _ _ (c * x)) = ψ (Y _ _ x) * T _ _ k0 := by
    intro x
    rw [← hT, ← map_mul, ← map_mul, T_Y]
    congr 4
    change (c : F)⁻¹ * (c * x) = x
    field_simp
  have HY := eigen hn hbig hc (fun x => ψ (Y _ _ x)) (d := ((k0 : Fˣ) : F)⁻¹)
    (fun x y => by rw [← map_mul, Y_mul]) kY
    (fun x h => by
      have h1 : ψ (Y _ _ x) = ψ 1 := by rw [map_one]; exact h
      exact congrArg Blk.y (ψ.injective h1))
    (fun x => by
      have := congrArg Blk.x (relY x)
      simp only [mul_x, T_x, T_u, zero_add, mul_zero, add_zero] at this
      rw [← this]; field_simp)
    (fun x => by
      have := congrArg Blk.y (relY x)
      simp only [mul_y, T_y, T_u, zero_add, mul_zero, add_zero] at this
      rw [← this]; field_simp)
    (fun x => by simpa using congrArg Blk.z (relY x))
  rcases HX with ⟨α, hα, σ, hσ, h1⟩ | ⟨α, hα, σ, hσ, h1⟩
  · rcases HY with ⟨α', hα', σ', hσ', h2⟩ | ⟨α', hα', σ', hσ', h2⟩
    · exfalso
      apply no_inverse hn hodd hc σ σ'
      rw [hσ, hσ', mul_inv_cancel₀ hκ]
    · rw [inv_inv] at hσ'
      obtain ⟨a, β, h⟩ := diag_case hn hbig hc ψ hT hα hα' hσ hσ' h1 h2
      exact ⟨a, β, Or.inl h⟩
  · rcases HY with ⟨α', hα', σ', hσ', h2⟩ | ⟨α', hα', σ', hσ', h2⟩
    · have hinv : (((k0⁻¹ : Subgroup.zpowers c) : Fˣ) : F) = ((k0 : Fˣ) : F)⁻¹ := by simp
      obtain ⟨a, β, h⟩ := diag_case hn hbig hc (ψ * swap _ _) (k0 := k0⁻¹)
        (α := α') (α' := α) (σ := σ') (σ' := σ)
        (by
          change ψ (swap _ _ (T _ _ (gen c))) = _
          rw [swap_T]
          have : T (pr p c) (Subgroup.zpowers c) (gen c)⁻¹ = (T _ _ (gen c))⁻¹ := by
            rw [eq_inv_iff_mul_eq_one, T_mul, inv_mul_cancel, T_one]
          rw [this, map_inv, hT, inv_eq_iff_mul_eq_one, T_mul, mul_inv_cancel, T_one])
        hα' hα (hσ'.trans hinv.symm) (hσ.trans hinv.symm)
        (fun x => by
          change ψ (swap _ _ (X _ _ x)) = _
          rw [swap_X]; exact h2 x)
        (fun x => by
          change ψ (swap _ _ (Y _ _ x)) = _
          rw [swap_Y]; exact h1 x)
      refine ⟨a, β, Or.inr ?_⟩
      rw [← h]
      ext1 g
      change ψ g = ψ (swap _ _ (swap _ _ g))
      rw [swap_swap]
    · exfalso
      apply no_inverse hn hodd hc σ' σ
      rw [hσ, hσ', inv_inv, mul_inv_cancel₀ hκ]

omit hn hbig in
/-- After an inner automorphism, the generator of the last coordinate is mapped into the last
coordinate. -/
theorem conj_form (φ : MulAut (BG p c)) :
    ∃ (a b : F) (k0 : Subgroup.zpowers c),
      φ (T _ _ (gen c)) = (⟨a, b, 0, 1⟩ : BG p c) * T _ _ k0 * (⟨a, b, 0, 1⟩ : BG p c)⁻¹ := by
  set g := φ (T _ _ (gen c)) with hg
  have hk : g.k ≠ 1 := by
    intro h
    have h1 := map_k φ.symm h
    rw [hg, MulEquiv.symm_apply_apply] at h1
    have h2 : c = 1 := congrArg Subtype.val h1
    exact hc ⟨1, by rw [h2, map_one]; rfl⟩
  have hu : (1 : F) - g.u ≠ 0 := by
    intro h
    exact hk (Subtype.ext (Units.ext (sub_eq_zero.mp h).symm))
  have hu0 := g.u_ne_zero
  have hu' : (1 : F) - g.u⁻¹ ≠ 0 := by
    intro h
    apply hu
    rw [sub_eq_zero] at h ⊢
    rw [← inv_inj, inv_one]
    exact h
  let v : BG p c := ⟨g.x * (1 - g.u)⁻¹, g.y * (1 - g.u⁻¹)⁻¹, 0, 1⟩
  let z1 := (g * v).z - (v * T _ _ g.k).z
  have h1 : g * v = v * (W _ _ z1 * T _ _ g.k) := by
    have hv : v.u = 1 := by simp [v]
    ext1
    · change g.x + g.u * (g.x * (1 - g.u)⁻¹) = (v * (W _ _ z1 * T _ _ g.k)).x
      simp only [mul_x, W_x, T_x, hv, mul_zero, add_zero]
      change _ = g.x * (1 - g.u)⁻¹
      field_simp
      ring
    · change g.y + g.u⁻¹ * (g.y * (1 - g.u⁻¹)⁻¹) = (v * (W _ _ z1 * T _ _ g.k)).y
      simp only [mul_y, W_y, T_y, mul_zero, add_zero]
      change _ = g.y * (1 - g.u⁻¹)⁻¹
      have : g.y = g.y * ((1 - g.u⁻¹) * (1 - g.u⁻¹)⁻¹) := by rw [mul_inv_cancel₀ hu', mul_one]
      nth_rewrite 1 [this]
      ring
    · have h2 : (v * (W _ _ z1 * T _ _ g.k)).z = (v * T _ _ g.k).z + z1 := by
        simp only [mul_z, mul_y, W_z, T_z, W_x, W_y, T_y, mul_zero, zero_mul, map_zero, add_zero]
      rw [h2]
      simp only [z1]
      abel
    · simp [v]
  have h2 : W _ _ z1 * T _ _ g.k = v⁻¹ * g * v := by rw [mul_assoc, h1, inv_mul_cancel_left]
  have hcomm : Commute (W (pr p c) (Subgroup.zpowers c) z1) (T _ _ g.k) := by
    change _ * _ = _ * _
    ext <;> simp
  -- the order of `g` divides that of `c`
  have hm : g ^ (Nat.card Fˣ) = 1 := by
    rw [hg, ← map_pow, T_pow]
    have : gen c ^ (Nat.card Fˣ) = 1 := Subtype.ext (by
      change c ^ (Nat.card Fˣ) = 1
      exact pow_card_eq_one')
    rw [this, T_one, map_one]
  have h3 : (W (pr p c) (Subgroup.zpowers c) z1 * T _ _ g.k) ^ (Nat.card Fˣ) = 1 := by
    have : v⁻¹ * g * v = v⁻¹ * g * v⁻¹⁻¹ := by rw [inv_inv]
    rw [h2, this, conj_pow, hm]
    simp
  have h4 : (Nat.card Fˣ) • z1 = 0 := by
    rw [hcomm.mul_pow, W_pow, T_pow] at h3
    simpa using congrArg Blk.z h3
  have h5 : z1 = 0 := by
    have h6 := addOrderOf_dvd_of_nsmul_eq_zero h4
    have h7 := addOrderOf_dvd_of_nsmul_eq_zero (p_smul z1)
    have h8 := Nat.dvd_gcd h7 h6
    rw [(coprime_card (p := p) (F := F)).gcd_eq_one, Nat.dvd_one,
      AddMonoid.addOrderOf_eq_one_iff] at h8
    exact h8
  refine ⟨g.x * (1 - g.u)⁻¹, g.y * (1 - g.u⁻¹)⁻¹, g.k, ?_⟩
  change g = v * T _ _ g.k * v⁻¹
  rw [h5, W_zero, one_mul] at h1
  rw [← h1, mul_inv_cancel_right]

/-- the swap or nothing -/
noncomputable def sw (c : Fˣ) : Bool → MulAut (BG p c)
  | false => 1
  | true => swap _ _

/-- The parametrisation of the automorphism group. -/
noncomputable def param (c : Fˣ) (q : F × F × Fˣ × (ZMod p)ˣ × Bool) : MulAut (BG p c) :=
  MulAut.conj (⟨q.1, q.2.1, 0, 1⟩ : BG p c) * (diag c q.2.2.1 q.2.2.2.1 * sw c q.2.2.2.2)

theorem param_surjective : Function.Surjective (param (p := p) c) := by
  intro φ
  obtain ⟨a, b, k0, h⟩ := conj_form hc φ
  let v : BG p c := ⟨a, b, 0, 1⟩
  have h1 : ((MulAut.conj v)⁻¹ * φ) (T _ _ (gen c)) = T _ _ k0 := by
    change (MulAut.conj v)⁻¹ (φ _) = _
    rw [h, MulAut.conj_inv_apply]
    change v⁻¹ * (v * T _ _ k0 * v⁻¹) * v = _
    group
  obtain ⟨α, β, h2 | h2⟩ := normal_form hn hbig hc _ h1
  · refine ⟨(a, b, α, β, false), ?_⟩
    change MulAut.conj v * (diag c α β * 1) = φ
    rw [mul_one, ← h2, mul_inv_cancel_left]
  · refine ⟨(a, b, α, β, true), ?_⟩
    change MulAut.conj v * (diag c α β * swap _ _) = φ
    rw [← h2, mul_inv_cancel_left]

omit hn hbig in
theorem param_injective : Function.Injective (param (p := p) c) := by
  have hc1 : (1 : F) - c ≠ 0 := by
    intro h
    exact hc ⟨1, by rw [map_one]; exact (sub_eq_zero.mp h)⟩
  have hc0 : (c : F) ≠ 0 := Units.ne_zero _
  have hc2 : (1 : F) - (c : F)⁻¹ ≠ 0 := by
    intro h
    apply hc1
    rw [sub_eq_zero] at h ⊢
    rw [← inv_inj, inv_one]
    exact h
  have hcc : gen c ≠ (gen c)⁻¹ := by
    intro h
    have h1 : c = c⁻¹ := congrArg Subtype.val h
    have h2 : (c : F) * c = 1 := by
      have : c * c = 1 := by nth_rewrite 2 [h1]; exact mul_inv_cancel c
      rw [← Units.val_mul, this, Units.val_one]
    rcases mul_self_eq_one_iff.mp h2 with h3 | h3
    · exact hc ⟨1, by rw [map_one, h3]⟩
    · exact hc ⟨-1, by rw [map_neg, map_one, h3]⟩
  let kk : Bool → Subgroup.zpowers c := fun e => match e with
    | false => gen c
    | true => (gen c)⁻¹
  have hval : ∀ q, param (p := p) c q (T _ _ (gen c)) =
      (⟨q.1, q.2.1, 0, 1⟩ : BG p c) * T _ _ (kk q.2.2.2.2) * (⟨q.1, q.2.1, 0, 1⟩ : BG p c)⁻¹ := by
    rintro ⟨a, b, α, β, e⟩
    have hd : ∀ k, diag (p := p) c α β (T _ _ k) = T _ _ k := by
      intro k
      rw [diag_apply]
      ext1 <;> simp
    cases e
    · change _ * diag c α β (T _ _ (gen c)) * _ = _
      rw [hd]
    · change _ * diag c α β (swap _ _ (T _ _ (gen c))) * _ = _
      rw [swap_T, hd]
  rintro ⟨a, b, α, β, e⟩ ⟨a', b', α', β', e'⟩ h
  have h0 : param (p := p) c (a, b, α, β, e) (T _ _ (gen c)) =
      param (p := p) c (a', b', α', β', e') (T _ _ (gen c)) := by rw [h]
  rw [hval, hval] at h0
  simp only at h0
  have hee : e = e' := by
    have h1 := congrArg Blk.k h0
    simp only [mul_k, T_k, one_mul, Blk.inv_k, inv_one, mul_one] at h1
    cases e <;> cases e'
    · rfl
    · exact absurd h1 hcc
    · exact absurd h1.symm hcc
    · rfl
  subst hee
  have hx := congrArg Blk.x h0
  have hy := congrArg Blk.y h0
  simp only [mul_x, mul_y, T_x, T_y, mul_zero, add_zero, Blk.inv_x, Blk.inv_y, mul_u, mk_u, T_u,
    OneMemClass.coe_one, Units.val_one, one_mul, inv_one] at hx hy
  have hab : a = a' ∧ b = b' := by
    cases e
    · change a + c * -a = a' + c * -a' at hx
      change b + (c : F)⁻¹ * -b = b' + (c : F)⁻¹ * -b' at hy
      exact ⟨mul_right_cancel₀ hc1 (by linear_combination hx),
        mul_right_cancel₀ hc2 (by linear_combination hy)⟩
    · have h3 : (((kk true : Subgroup.zpowers c) : Fˣ) : F) = (c : F)⁻¹ := by simp [kk, gen]
      rw [h3] at hx hy
      rw [inv_inv] at hy
      exact ⟨mul_right_cancel₀ hc2 (by linear_combination hx),
        mul_right_cancel₀ hc1 (by linear_combination hy)⟩
  obtain ⟨rfl, rfl⟩ := hab
  have h1 : diag (p := p) c α β = diag c α' β' := by
    have h2 : MulAut.conj (⟨a, b, 0, 1⟩ : BG p c) * (diag c α β * sw c e) =
      MulAut.conj (⟨a, b, 0, 1⟩ : BG p c) * (diag c α' β' * sw c e) := h
    exact mul_right_cancel (mul_left_cancel h2)
  have h2 : ∀ g, diag (p := p) c α β g = diag c α' β' g := fun g => by rw [h1]
  have h3 : α = α' := by
    have := congrArg Blk.x (h2 (X _ _ 1))
    rw [diag_apply, diag_apply] at this
    exact Units.ext (by simpa using this)
  have h4 : β = β' := by
    have := congrArg (fun g => (Blk.z g).1) (h2 (W _ _ (1, 0)))
    simp only [diag_apply] at this
    exact Units.ext (by simpa using this)
  rw [h3, h4]

/-- The order of the automorphism group of the block group. -/
theorem card_mulAut_block :
    Nat.card (MulAut (BG p c)) =
      Nat.card F * (Nat.card F * ((Nat.card F - 1) * ((p - 1) * 2))) := by
  have := Fintype.ofFinite F
  rw [← Nat.card_congr (Equiv.ofBijective _ ⟨param_injective hc, param_surjective hn hbig hc⟩),
    Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_units,
    Nat.card_eq_fintype_card (α := (ZMod p)ˣ), ZMod.card_units_eq_totient,
    Nat.totient_prime (Fact.out : p.Prime), Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

end Classify

end Kourovka2197
