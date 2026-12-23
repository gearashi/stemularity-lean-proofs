module

public import K1920.Sub

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Finset

namespace K1920

variable {V Z : Type} [AddCommGroup V] [Module F V] [AddCommGroup Z] [Module F Z]
variable {β : V →ₗ[F] V →ₗ[F] Z}
variable {k d : ℕ} (D : Dat β k d)

theorem card_F2 (M : Type) [AddCommGroup M] [Module F M] [Finite M] :
    Nat.card M = 2 ^ Module.finrank F M := by
  have := Module.natCard_eq_pow_finrank (K := F) (V := M)
  rw [this]; simp

theorem J_pos (e m : ℕ) : 0 < J e m m := by
  unfold J
  apply Nat.mul_pos (by positivity)
  apply Finset.prod_pos
  intro i hi
  exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by norm_num) (mem_range.mp hi))

namespace Dat

/-- Central elements of `H`. -/
def U (H : Subgroup (E β)) : Submodule F Z :=
  AddSubgroup.toZModSubmodule 2
    { carrier := {z | (⟨0, z⟩ : E β) ∈ H}
      zero_mem' := H.one_mem
      add_mem' := by
        intro p q hp hq
        change (⟨0, p + q⟩ : E β) ∈ H
        rw [show (⟨0, p + q⟩ : E β) = ⟨0, p⟩ * ⟨0, q⟩ by ext <;> simp]; exact H.mul_mem hp hq
      neg_mem' := by
        intro p hp
        change (⟨0, -p⟩ : E β) ∈ H
        rwa [ZModModule.neg_eq_self] }

theorem mem_U {H : Subgroup (E β)} {z : Z} : z ∈ U H ↔ (⟨0, z⟩ : E β) ∈ H := Iff.rfl

variable [Finite V] [Finite Z]

theorem finrank_U (H : Subgroup (E β)) (hH : D.Over H) :
    Module.finrank F (D.B H) = d + Module.finrank F (U H) := by
  let f : D.B H →ₗ[F] (Fin d → F) := (LinearMap.fst F _ _).comp (D.B H).subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 : LinearMap.range f = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    obtain ⟨h, hh, hv⟩ := (hH (D.ρ c)).mpr ⟨0, c, by simp⟩
    exact ⟨⟨(c, h.z), by
      rw [mem_B, show emb β D.ρ (c, h.z) = h by ext1; exacts [hv.symm, rfl]]; exact hh⟩, rfl⟩
  have key : ∀ z : Z, emb β D.ρ (0, z) = ⟨0, z⟩ := fun z => by ext <;> simp [emb]
  let g : LinearMap.ker f ≃ₗ[F] U H :=
    { toFun := fun q => ⟨q.1.1.2, by
        have h3 : q.1.1.1 = 0 := q.2
        have h4 : emb β D.ρ q.1.1 ∈ H := q.1.2
        rw [mem_U, ← key, ← h3]; exact h4⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun z => ⟨⟨(0, z.1), by rw [mem_B, key]; exact z.2⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨⟨c, z⟩, h⟩, h'⟩
        have h3 : c = 0 := h'
        subst h3; rfl
      right_inv := fun _ => rfl }
  rw [h2, finrank_top, g.finrank_eq] at h1
  rw [← h1]; simp

/-- Frames of `H`. -/
def Fr (H : Subgroup (E β)) (m : ℕ) (p : (Fin k → E β) × (Fin m → (Fin d → F) × Z)) : Prop :=
  (∀ i, p.1 i ∈ H ∧ (p.1 i).v = D.w i) ∧ (∀ j, p.2 j ∈ D.B H) ∧ IndMod (T0 β d D.w) p.2

theorem exists_lift (H : Subgroup (E β)) (hH : D.Over H) (i : Fin k) :
    ∃ g ∈ H, g.v = D.w i :=
  (hH (D.w i)).mpr ⟨Pi.single i 1, 0, by simp [Pi.single_apply]⟩

theorem card_Fr {m e u : ℕ} (H : Subgroup (E β)) (hH : D.Over H)
    (he : Module.finrank F (Th β D.w) = e) (hf : Module.finrank F (D.B H) = e + m)
    (hu : e + m = d + u) :
    Nat.card {p // D.Fr H m p} = (2 ^ u) ^ k * J e m m := by
  have hU : Module.finrank F (U H) = u := by
    have := D.finrank_U H hH; omega
  choose g0 hg0 hv0 using D.exists_lift H hH
  have hT := D.T0_le H g0 hg0 hv0
  let T' : Submodule F (D.B H) := (T0 β d D.w).submoduleOf (D.B H)
  have hT' : Module.finrank F T' = e := by
    rw [← he, ← finrank_T0 d D.w]
    exact (Submodule.submoduleOfEquivOfLe hT).finrank_eq
  have hiff : ∀ t : Fin m → D.B H, IndMod T' t ↔ IndMod (T0 β d D.w) (fun j => (t j).1) := by
    intro t
    apply forall_congr'
    intro μ
    have : (∑ j, μ j • t j ∈ T') ↔ ∑ j, μ j • (t j).1 ∈ T0 β d D.w := by
      change ((∑ j, μ j • t j : D.B H) : (Fin d → F) × Z) ∈ T0 β d D.w ↔ _
      simp
    rw [this]
  have h1 : Nat.card {p // D.Fr H m p} =
      Nat.card ((Fin k → U H) × {t : Fin m → D.B H // IndMod T' t}) := by
    apply Nat.card_congr
    exact
      { toFun := fun p => (fun i => ⟨((g0 i)⁻¹ * p.1.1 i).z, by
            have h3 : ((g0 i)⁻¹ * p.1.1 i).v = 0 := by
              rw [E.mul_v, E.inv_v, hv0, (p.2.1 i).2]; exact add_self' _
            rw [mem_U, show (⟨0, ((g0 i)⁻¹ * p.1.1 i).z⟩ : E β) = (g0 i)⁻¹ * p.1.1 i by
              ext1; exacts [h3.symm, rfl]]
            exact H.mul_mem (H.inv_mem (hg0 i)) (p.2.1 i).1⟩,
          ⟨fun j => ⟨p.1.2 j, p.2.2.1 j⟩, (hiff _).mpr p.2.2.2⟩)
        invFun := fun q => ⟨(fun i => g0 i * ⟨0, (q.1 i).1⟩, fun j => (q.2.1 j).1),
          ⟨fun i => ⟨H.mul_mem (hg0 i) (q.1 i).2, by simp [hv0]⟩, fun j => (q.2.1 j).2,
            (hiff _).mp q.2.2⟩⟩
        left_inv := by
          intro p
          apply Subtype.ext
          refine Prod.ext ?_ rfl
          ext1 i
          have h3 : ((g0 i)⁻¹ * p.1.1 i).v = 0 := by
            rw [E.mul_v, E.inv_v, hv0, (p.2.1 i).2]; exact add_self' _
          change g0 i * ⟨0, ((g0 i)⁻¹ * p.1.1 i).z⟩ = p.1.1 i
          rw [show (⟨0, ((g0 i)⁻¹ * p.1.1 i).z⟩ : E β) = (g0 i)⁻¹ * p.1.1 i by
            ext1; exacts [h3.symm, rfl], mul_inv_cancel_left]
        right_inv := by
          intro q
          refine Prod.ext ?_ rfl
          ext1 i
          apply Subtype.ext
          change ((g0 i)⁻¹ * (g0 i * ⟨0, (q.1 i).1⟩)).z = (q.1 i).1
          rw [inv_mul_cancel_left] }
  rw [h1, Nat.card_prod, Nat.card_fun, card_F2, hU, card_indMod T' m e m hT' hf]
  simp

/-- All frames over `W`. -/
def AF (m : ℕ) (p : (Fin k → E β) × (Fin m → (Fin d → F) × Z)) : Prop :=
  (∀ i, (p.1 i).v = D.w i) ∧ IndMod (T0 β d D.w) p.2 ∧ Span p.2

theorem card_AF (m : ℕ) :
    Nat.card {p // D.AF m p} = Nat.card Z ^ k *
      Nat.card {t : Fin m → (Fin d → F) × Z // IndMod (T0 β d D.w) t ∧ Span t} := by
  have h1 : Nat.card {p // D.AF m p} = Nat.card ((Fin k → Z) ×
      {t : Fin m → (Fin d → F) × Z // IndMod (T0 β d D.w) t ∧ Span t}) := by
    apply Nat.card_congr
    exact
      { toFun := fun p => (fun i => (p.1.1 i).z, ⟨p.1.2, p.2.2⟩)
        invFun := fun q => ⟨(fun i => ⟨D.w i, q.1 i⟩, q.2.1), fun i => rfl, q.2.2⟩
        left_inv := by
          intro p
          apply Subtype.ext
          refine Prod.ext ?_ rfl
          ext1 i
          ext1
          · exact (p.2.1 i).symm
          · rfl
        right_inv := fun _ => rfl }
  rw [h1, Nat.card_prod, Nat.card_fun]; simp

/-- Subgroups over `W` with given size. -/
def P (m : ℕ) (H : Subgroup (E β)) : Prop :=
  D.Over H ∧ Module.finrank F (D.B H) = Module.finrank F (Th β D.w) + m

theorem AF_iff (m : ℕ) (p : (Fin k → E β) × (Fin m → (Fin d → F) × Z)) (h : D.AF m p) :
    D.P m (Subgroup.closure (Set.range (D.tup p.1 p.2))) ∧
      D.Fr (Subgroup.closure (Set.range (D.tup p.1 p.2))) m p :=
  ⟨⟨D.over_closure _ _ h.1 h.2.2, D.finrank_closure _ _ h.1 h.2.1⟩,
    fun i => ⟨Subgroup.subset_closure ⟨.inl i, rfl⟩, h.1 i⟩,
    fun j => Subgroup.subset_closure ⟨.inr j, rfl⟩, h.2.1⟩

theorem sum_Fr (m : ℕ) :
    Nat.card (Σ H : {H // D.P m H}, {p // D.Fr H.1 m p}) = Nat.card {p // D.AF m p} := by
  apply Nat.card_congr
  exact
    { toFun := fun q => ⟨q.2.1, fun i => (q.2.2.1 i).2, q.2.2.2.2,
        D.span_of_frame q.1.1 q.1.2.1 q.1.2.2 _ _ (fun i => (q.2.2.1 i).1) (fun i => (q.2.2.1 i).2)
          q.2.2.2.1 q.2.2.2.2⟩
      invFun := fun p => ⟨⟨_, (D.AF_iff m p.1 p.2).1⟩, ⟨p.1, (D.AF_iff m p.1 p.2).2⟩⟩
      left_inv := by
        rintro ⟨⟨H, hH⟩, ⟨p, hp⟩⟩
        have := D.closure_eq H hH.1 hH.2 p.1 p.2 (fun i => (hp.1 i).1) (fun i => (hp.1 i).2)
          hp.2.1 hp.2.2
        subst this
        rfl
      right_inv := fun _ => rfl }

theorem card_P {e m ζ : ℕ} (he : Module.finrank F (Th β D.w) = e)
    (hζ : Module.finrank F Z = ζ) :
    Nat.card {H // D.P m H} * ((2 ^ (e + m - d)) ^ k * J e m m) = (2 ^ ζ) ^ k *
      Nat.card {t : Fin m → (Fin d → F) × Z // IndMod (T0 β d D.w) t ∧ Span t} := by
  rw [← hζ, ← card_F2, ← D.card_AF m, ← D.sum_Fr m]
  have : Fintype {H // D.P m H} := Fintype.ofFinite _
  rw [Nat.card_sigma, Nat.card_eq_fintype_card]
  rw [sum_congr rfl fun H _ => D.card_Fr (u := e + m - d) H.1 H.2.1 he (by rw [H.2.2, he]) (by
    have := D.finrank_U H.1 H.2.1
    have := H.2.2
    omega)]
  simp

end Dat

/-- The number of `t` as above that also span the first factor. -/
def Jsp (e n d m : ℕ) : ℕ := if d = 0 then J e n m else J e (n + 1) m - J e n m

theorem card_span [Finite Z] {e n ζ m : ℕ} (hd : d ≤ 1)
    (w : Fin k → V) (he : Module.finrank F (Th β w) = e) (hζ : Module.finrank F Z = ζ)
    (hn : ζ = e + n) :
    Nat.card {t : Fin m → (Fin d → F) × Z // IndMod (T0 β d w) t ∧ Dat.Span t} = Jsp e n d m := by
  classical
  have hfr := finrank_RZ (Z := Z) d ζ hζ
  have hT := finrank_T0 (β := β) d w
  obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
  · rw [Jsp, if_pos rfl, ← card_indMod (T0 β 0 w) m e n (by rw [hT, he]) (by omega)]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro t
    refine and_iff_left ?_
    intro c
    exact ⟨0, Subsingleton.elim _ _⟩
  · rw [Jsp, if_neg one_ne_zero, ← card_indMod (T0 β 1 w) m e (n + 1) (by rw [hT, he]) (by omega)]
    have h0 : J e n m = Nat.card {t : Fin m → (Fin 1 → F) × Z // IndMod (T0 β 1 w) t ∧
        ∀ j, (t j).1 = 0} := by
      have hT0 := finrank_T0 (β := β) 0 w
      have hfr0 := finrank_RZ (Z := Z) 0 ζ hζ
      rw [← card_indMod (T0 β 0 w) m e n (by rw [hT0, he]) (by omega)]
      apply Nat.card_congr
      have key : ∀ (s : Fin m → Z), IndMod (T0 β 0 w) (fun j => ((0 : Fin 0 → F), s j)) ↔
          IndMod (T0 β 1 w) (fun j => ((0 : Fin 1 → F), s j)) := by
        intro s
        apply forall_congr'
        intro μ
        rw [mem_T0, mem_T0]
        simp [Prod.fst_sum, Prod.snd_sum]
      exact
        { toFun := fun t => ⟨fun j => (0, (t.1 j).2), (key _).mp (by
            have : (fun j => ((0 : Fin 0 → F), (t.1 j).2)) = t.1 := by
              ext1 j; exact Prod.ext (Subsingleton.elim _ _) rfl
            rw [this]; exact t.2), fun j => rfl⟩
          invFun := fun t => ⟨fun j => (0, (t.1 j).2), (key _).mpr (by
            have : (fun j => ((0 : Fin 1 → F), (t.1 j).2)) = t.1 := by
              ext1 j; exact Prod.ext (t.2.2 j).symm rfl
            rw [this]; exact t.2.1)⟩
          left_inv := by
            intro t; apply Subtype.ext; ext1 j; exact Prod.ext (Subsingleton.elim _ _) rfl
          right_inv := by
            intro t; apply Subtype.ext; ext1 j; exact Prod.ext (t.2.2 j).symm rfl }
    have h1 : ∀ t : Fin m → (Fin 1 → F) × Z, Dat.Span t ↔ ¬ ∀ j, (t j).1 = 0 := by
      intro t
      constructor
      · intro h h'
        obtain ⟨μ, hμ⟩ := h (fun _ => 1)
        rw [Prod.fst_sum] at hμ
        have := congrFun hμ 0
        simp [h'] at this
      · intro h c
        push Not at h
        obtain ⟨j, hj⟩ := h
        have hj1 : (t j).1 = fun _ => 1 := by
          ext i
          rcases f2 ((t j).1 i) with h | h
          · exfalso; apply hj; ext i'; rw [Subsingleton.elim i' i]; exact h
          · exact h
        refine ⟨Pi.single j (c 0), ?_⟩
        rw [Prod.fst_sum, sum_eq_single j]
        · ext i
          rw [Pi.single_eq_same, Prod.smul_fst, hj1, Subsingleton.elim i 0]
          simp
        · intro b _ hb; simp [hb]
        · simp
    rw [h0]
    have : Fintype (Fin m → (Fin 1 → F) × Z) := Fintype.ofFinite _
    simp only [h1, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← filter_filter, ← filter_filter]
    have := card_filter_add_card_filter_not (s := univ.filter fun t : Fin m → (Fin 1 → F) × Z =>
      IndMod (T0 β 1 w) t) (fun t => ∀ j, (t j).1 = 0)
    apply Nat.eq_sub_of_add_eq
    rw [add_comm]
    convert this

/-! ### The sum over all subgroups over `W` -/

/-- Contribution of the subgroups over `W` to the number of partial isomorphisms. -/
def perW (ζ e k d c0 c1 : ℕ) : ℕ :=
  ∑ m ∈ range (d + ζ - e + 1), ((2 ^ ζ) ^ k * Jsp e (ζ - e) d m / ((2 ^ (e + m - d)) ^ k * J e m m)) *
    ((2 ^ ζ) ^ k * (c0 * J e (ζ - e) m + c1 * (J e (ζ - e + 1) m - J e (ζ - e) m)))

open Classical in
theorem sum_over [Fintype V] [Finite Z] [Fintype (Subgroup (E β))] {e ζ : ℕ} (hd : d ≤ 1) (A B : V)
    (hs : ∀ v, β v v = 0 ↔ v = 0 ∨ v = A ∨ v = B) (hAB : β A B + β B A ≠ 0)
    (hline : ∀ u v : V, β u u = 0 → β v v = 0 → β u v + β v u = 0 → u = 0 ∨ v = 0 ∨ u = v)
    (he : Module.finrank F (Th β D.w) = e) (hζ : Module.finrank F Z = ζ) :
    ∑ H : Subgroup (E β) with D.Over H, Nat.card {f : H →* E β // Function.Injective f} =
      perW ζ e k d (nSame β D.w 0) (nSame β D.w A + nSame β D.w B) := by
  have heζ : e ≤ ζ := by rw [← he, ← hζ]; exact Submodule.finrank_le _
  set G : ℕ → ℕ := fun m => (2 ^ ζ) ^ k * (nSame β D.w 0 * J e (ζ - e) m +
    (nSame β D.w A + nSame β D.w B) * (J e (ζ - e + 1) m - J e (ζ - e) m)) with hG
  have hle : ∀ H : Subgroup (E β), D.Over H → e ≤ Module.finrank F (D.B H) := by
    intro H hH
    choose g0 hg0 hv0 using D.exists_lift H hH
    rw [← he, ← finrank_T0 d D.w]
    exact Submodule.finrank_mono (D.T0_le H g0 hg0 hv0)
  have h1 : ∀ H : Subgroup (E β), D.Over H →
      Nat.card {f : H →* E β // Function.Injective f} = G (Module.finrank F (D.B H) - e) := by
    intro H hH
    set m := Module.finrank F (D.B H) - e with hm
    have hf : Module.finrank F (D.B H) = e + m := by have := hle H hH; omega
    have hc := D.card_Fr (u := e + m - d) H hH he hf (by have := D.finrank_U H hH; omega)
    have hpos : 0 < Nat.card {p // D.Fr H m p} := by
      rw [hc]; exact Nat.mul_pos (by positivity) (J_pos e m)
    obtain ⟨⟨p, hp⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    have hcl := D.closure_eq H hH (by rw [hf, he]) p.1 p.2 (fun i => (hp.1 i).1)
      (fun i => (hp.1 i).2) hp.2.1 hp.2.2
    have hw : (fun i => (p.1 i).v) = D.w := funext fun i => (hp.1 i).2
    have h2 := card_inj (D.tup p.1 p.2)
    rw [hcl] at h2
    rw [h2, Dat.tup, card_same A B hs hAB hline p.1 _ (by rw [hw]; exact D.noRad)
      (by rw [hw]; exact D.adm p.2 hp.2.2) (by rw [hw]; exact he) hζ
      (show ζ = e + (ζ - e) by omega), hw, card_F2, hζ, Fintype.card_fin]
  rw [sum_congr rfl fun H hH => h1 H (mem_filter.mp hH).2]
  rw [← sum_fiberwise_of_maps_to (t := range (d + ζ - e + 1))
    (g := fun H : Subgroup (E β) => Module.finrank F (D.B H) - e)]
  · unfold perW
    apply sum_congr rfl
    intro m _
    rw [sum_congr rfl fun H hH => by rw [(mem_filter.mp hH).2]]
    rw [sum_const, smul_eq_mul]
    congr 1
    have h3 := D.card_P (m := m) he hζ
    rw [card_span hd D.w he hζ (show ζ = e + (ζ - e) by omega)] at h3
    rw [← h3, Nat.mul_div_cancel _ (Nat.mul_pos (by positivity) (J_pos e m)),
      Nat.card_eq_fintype_card, Fintype.card_subtype, filter_filter]
    congr 1
    ext H
    simp only [mem_filter, mem_univ, true_and, Dat.P, he]
    constructor
    · rintro ⟨h4, h5⟩; have := hle H h4; exact ⟨h4, by omega⟩
    · rintro ⟨h4, h5⟩; exact ⟨h4, by omega⟩
  · intro H _
    rw [mem_range]
    have h4 : Module.finrank F (D.B H) ≤ Module.finrank F ((Fin d → F) × Z) :=
      Submodule.finrank_le _
    rw [finrank_RZ d ζ hζ] at h4
    omega

end K1920
