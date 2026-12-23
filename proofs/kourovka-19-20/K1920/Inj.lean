module

public import K1920.Count

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset

namespace K1920

variable {V Z : Type} [AddCommGroup V] [Module F V] [AddCommGroup Z] [Module F Z]
variable {β : V →ₗ[F] V →ₗ[F] Z}
variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The submodule `0 × Th w` of `F^d × Z`. -/
def T0 (β : V →ₗ[F] V →ₗ[F] Z) (d : ℕ) (w : κ → V) : Submodule F ((Fin d → F) × Z) :=
  (Th β w).map (LinearMap.inr F (Fin d → F) Z)

theorem mem_T0 {d : ℕ} {w : κ → V} {p : (Fin d → F) × Z} :
    p ∈ T0 β d w ↔ p.1 = 0 ∧ p.2 ∈ Th β w := by
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨rfl, hz⟩
  · rintro ⟨h1, h2⟩; exact ⟨p.2, h2, by ext1; exacts [h1.symm, rfl]⟩

theorem finrank_T0 [Finite Z] (d : ℕ) (w : κ → V) :
    Module.finrank F (T0 β d w) = Module.finrank F (Th β w) :=
  (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
    LinearMap.inr_injective (Th β w))).symm

/-- `(c, z) ↦ (ρ c, z)`. -/
def emb (β : V →ₗ[F] V →ₗ[F] Z) {d : ℕ} (ρ : (Fin d → F) →ₗ[F] V) (p : (Fin d → F) × Z) : E β :=
  ⟨ρ p.1, p.2⟩

theorem ind_emb {d m : ℕ} (ρ : (Fin d → F) →ₗ[F] V) (hρ : Function.Injective ρ) (w : κ → V)
    (u : Fin m → (Fin d → F) × Z) :
    Ind w (fun j => emb β ρ (u j)) ↔ IndMod (T0 β d w) u := by
  apply forall_congr'
  intro μ
  rw [mem_T0]
  have h1 : ∑ j, μ j • (emb β ρ (u j)).v = ρ (∑ j, μ j • u j).1 := by
    rw [Prod.fst_sum, map_sum]
    simp [emb]
  have h2 : ∑ j, μ j • (emb β ρ (u j)).z = (∑ j, μ j • u j).2 := by
    rw [Prod.snd_sum]
    simp [emb]
  rw [h1, h2, map_eq_zero_iff ρ hρ]
  tauto

theorem finrank_RZ [Finite Z] (d ζ : ℕ) (hζ : Module.finrank F Z = ζ) :
    Module.finrank F ((Fin d → F) × Z) = d + ζ := by
  rw [Module.finrank_prod, hζ]; simp

theorem card_range [Finite Z] {d m e n ζ : ℕ} (ρ : (Fin d → F) →ₗ[F] V) (hρ : Function.Injective ρ)
    (w : κ → V) (he : Module.finrank F (Th β w) = e) (hζ : Module.finrank F Z = ζ)
    (hn : d + ζ = e + n) :
    Nat.card {s : Fin m → E β // (∀ j, ∃ c, (s j).v = ρ c) ∧ Ind w s} = J e n m := by
  rw [← card_indMod (T0 β d w) m e n (by rw [finrank_T0, he]) (by rw [finrank_RZ d ζ hζ, hn])]
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective (fun u => ⟨fun j => emb β ρ (u.1 j), fun j => ⟨_, rfl⟩,
    (ind_emb ρ hρ w u.1).mpr u.2⟩) ⟨?_, ?_⟩
  · intro u u' h
    apply Subtype.ext
    ext1 j
    have := congrFun (congrArg Subtype.val h) j
    have h1 : ρ (u.1 j).1 = ρ (u'.1 j).1 := congrArg E.v this
    have h2 : (u.1 j).2 = (u'.1 j).2 := congrArg E.z this
    exact Prod.ext (hρ h1) h2
  · rintro ⟨s, h1, h2⟩
    have h1' := h1
    choose c hc using h1'
    have hs : (fun j => emb β ρ (c j, (s j).z)) = s := by
      ext1 j; ext1
      · exact (hc j).symm
      · rfl
    exact ⟨⟨fun j => (c j, (s j).z), (ind_emb ρ hρ w _).mp (by rw [hs]; exact h2)⟩, Subtype.ext hs⟩

/-- `c ↦ c 0 • r`. -/
def lin1 (r : V) : (Fin 1 → F) →ₗ[F] V := (LinearMap.toSpanSingleton F V r).comp (LinearMap.proj 0)

theorem lin1_apply (r : V) (c : Fin 1 → F) : lin1 r c = c 0 • r := rfl

theorem lin1_inj {r : V} (hr : r ≠ 0) : Function.Injective (lin1 r) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  rw [lin1_apply] at hc
  ext i
  rcases f2 (c 0) with h | h
  · rw [Subsingleton.elim i 0]; exact h
  · rw [h, one_smul] at hc; exact absurd hc hr

theorem line_iff {m : ℕ} (r : V) (s : Fin m → E β) :
    Line r s ↔ ∀ j, ∃ c, (s j).v = lin1 r c := by
  apply forall_congr'
  intro j
  constructor
  · rintro (h | h)
    · exact ⟨0, by rw [h, map_zero]⟩
    · exact ⟨fun _ => 1, by rw [h, lin1_apply, one_smul]⟩
  · rintro ⟨c, hc⟩
    rw [lin1_apply] at hc
    rcases f2 (c 0) with h | h
    · left; rw [hc, h, zero_smul]
    · right; rw [hc, h, one_smul]

theorem card_line [Finite Z] {m e n ζ : ℕ} {r : V} (hr : r ≠ 0)
    (w : κ → V) (he : Module.finrank F (Th β w) = e) (hζ : Module.finrank F Z = ζ)
    (hn : ζ = e + n) :
    Nat.card {s : Fin m → E β // Line r s ∧ Ind w s} = J e (n + 1) m := by
  simp_rw [line_iff]
  exact card_range (lin1 r) (lin1_inj hr) w he hζ (by omega)

theorem card_line0 [Finite Z] {m e n ζ : ℕ}
    (w : κ → V) (he : Module.finrank F (Th β w) = e) (hζ : Module.finrank F Z = ζ)
    (hn : ζ = e + n) :
    Nat.card {s : Fin m → E β // Line (0 : V) s ∧ Ind w s} = J e n m := by
  rw [← card_range (d := 0) (0 : (Fin 0 → F) →ₗ[F] V) (fun _ _ _ => Subsingleton.elim _ _) w he hζ
    (by omega)]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro s
  simp [Line]

/-- `r` is orthogonal to the tuple `a`. -/
def Perp (β : V →ₗ[F] V →ₗ[F] Z) (r : V) (a : κ → V) : Prop := ∀ i, β r (a i) + β (a i) r = 0

theorem J_mono (e n m : ℕ) : J e n m ≤ J e (n + 1) m := by
  unfold J
  apply Nat.mul_le_mul_left
  apply prod_le_prod 
  intro i _
  apply Nat.sub_le_sub_right
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

open Classical in
theorem card_adm [Finite V] [Finite Z] {m e n ζ : ℕ} (A B : V)
    (hs : ∀ v, β v v = 0 ↔ v = 0 ∨ v = A ∨ v = B) (hAB : β A B + β B A ≠ 0)
    (w : κ → V) (he : Module.finrank F (Th β w) = e) (hζ : Module.finrank F Z = ζ)
    (hn : ζ = e + n) :
    Nat.card {s : Fin m → E β // Adm w s} = J e n m +
      ((if Perp β A w then J e (n + 1) m - J e n m else 0) +
       (if Perp β B w then J e (n + 1) m - J e n m else 0)) := by
  have hA : A ≠ 0 := by rintro rfl; simp at hAB
  have hB : B ≠ 0 := by rintro rfl; simp at hAB
  have hne : A ≠ B := by rintro rfl; exact hAB (add_self' _)
  have : Fintype (Fin m → E β) := Fintype.ofFinite _
  let L : V → Finset (Fin m → E β) := fun r => univ.filter fun s => Line r s ∧ Ind w s
  have hL : ∀ r s, s ∈ L r ↔ Line r s ∧ Ind w s := fun r s => by simp [L]
  have c0 : #(L 0) = J e n m := by
    rw [← card_line0 (m := m) w he hζ hn, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have cr : ∀ r : V, r ≠ 0 → #(L r) = J e (n + 1) m := fun r hr => by
    rw [← card_line (m := m) hr w he hζ hn, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h0 : ∀ r, L 0 ⊆ L r := by
    intro r s h
    rw [hL] at h ⊢
    exact ⟨fun j => Or.inl ((h.1 j).elim id id), h.2⟩
  have hI : L A ∩ L B = L 0 := by
    apply Subset.antisymm
    · intro s h
      rw [mem_inter, hL, hL] at h
      rw [hL]
      refine ⟨fun j => Or.inl ?_, h.1.2⟩
      rcases h.1.1 j with h1 | h1
      · exact h1
      · rcases h.2.1 j with h2 | h2
        · exact h2
        · exact absurd (h1.symm.trans h2) hne
    · exact subset_inter (h0 A) (h0 B)
  have hset : (univ.filter fun s : Fin m → E β => Adm w s) =
      (if Perp β A w then L A else L 0) ∪ (if Perp β B w then L B else L 0) := by
    ext s
    rw [mem_filter, mem_union]
    constructor
    · rintro ⟨-, ⟨r, h1, h2, h3⟩, h4⟩
      have h5 : s ∈ L r := (hL r s).mpr ⟨h3, h4⟩
      rcases (hs r).mp h1 with rfl | rfl | rfl
      · left
        split_ifs
        · exact h0 _ h5
        · exact h5
      · left; rw [if_pos (show Perp β _ w from h2)]; exact h5
      · right; rw [if_pos (show Perp β _ w from h2)]; exact h5
    · intro h
      refine ⟨mem_univ _, ?_⟩
      have h00 : s ∈ L 0 → Adm w s := fun h => by
        rw [hL] at h
        exact ⟨⟨0, by simp, by simp, h.1⟩, h.2⟩
      rcases h with h | h
      · split_ifs at h with hp
        · rw [hL] at h
          exact ⟨⟨A, (hs A).mpr (by simp), hp, h.1⟩, h.2⟩
        · exact h00 h
      · split_ifs at h with hp
        · rw [hL] at h
          exact ⟨⟨B, (hs B).mpr (by simp), hp, h.1⟩, h.2⟩
        · exact h00 h
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hset]
  have hJ := J_mono e n m
  have hu := card_union_add_card_inter (L A) (L B)
  rw [hI, c0, cr A hA, cr B hB] at hu
  split_ifs
  · omega
  · rw [union_eq_left.mpr (h0 A), cr A hA]; omega
  · rw [union_eq_right.mpr (h0 B), cr B hB]; omega
  · rw [union_self, c0]; omega

/-- Splitting a tuple in `E β` into `V`- and `Z`-parts. -/
def splitE (β : V →ₗ[F] V →ₗ[F] Z) (κ : Type) (m : ℕ) :
    (κ ⊕ Fin m → E β) ≃ (κ → Z) × (κ → V) × (Fin m → E β) where
  toFun Y := (fun i => (Y (.inl i)).z, fun i => (Y (.inl i)).v, fun j => Y (.inr j))
  invFun p := Sum.elim (fun i => ⟨p.2.1 i, p.1 i⟩) p.2.2
  left_inv Y := by ext i <;> cases i <;> rfl
  right_inv p := rfl

open Classical in
theorem card_split [Fintype V] [Finite Z] {m : ℕ} (Q : (κ ⊕ Fin m → E β) → Prop)
    (P : (κ → V) → Prop) (R : (κ → V) → (Fin m → E β) → Prop)
    (h : ∀ (y : κ → E β) s, Q (Sum.elim y s) ↔ P (fun i => (y i).v) ∧ R (fun i => (y i).v) s) :
    Nat.card {Y // Q Y} = Nat.card Z ^ Fintype.card κ *
      ∑ a ∈ univ.filter P, Nat.card {s // R a s} := by
  have h1 : Nat.card {Y // Q Y} =
      Nat.card ((κ → Z) × (Σ a : {a // P a}, {s : Fin m → E β // R a.1 s})) := by
    apply Nat.card_congr
    exact
      { toFun := fun Y => (fun i => (Y.1 (.inl i)).z,
          ⟨⟨fun i => (Y.1 (.inl i)).v,
            ((h (fun i => Y.1 (.inl i)) (fun j => Y.1 (.inr j))).mp (by
              rw [show (Sum.elim (fun i => Y.1 (.inl i)) (fun j => Y.1 (.inr j))) = Y.1 by
                ext i <;> cases i <;> rfl]; exact Y.2)).1⟩,
           ⟨fun j => Y.1 (.inr j),
            ((h (fun i => Y.1 (.inl i)) (fun j => Y.1 (.inr j))).mp (by
              rw [show (Sum.elim (fun i => Y.1 (.inl i)) (fun j => Y.1 (.inr j))) = Y.1 by
                ext i <;> cases i <;> rfl]; exact Y.2)).2⟩⟩)
        invFun := fun p => ⟨Sum.elim (fun i => ⟨p.2.1.1 i, p.1 i⟩) p.2.2.1,
          (h _ _).mpr ⟨p.2.1.2, p.2.2.2⟩⟩
        left_inv := by
          intro Y; apply Subtype.ext; ext i <;> cases i <;> rfl
        right_inv := by rintro ⟨c, ⟨a, ha⟩, ⟨s, hs⟩⟩; rfl }
  rw [h1, Nat.card_prod, Nat.card_sigma, Nat.card_fun, Nat.card_eq_fintype_card (α := κ)]
  congr 1
  rw [← Finset.sum_subtype_eq_sum_filter]
  simp

/-- The two values used below: `V`-tuples with the same relations as `w`, all of them or only
those orthogonal to a given vector. -/
noncomputable def nSame [Fintype V] (β : V →ₗ[F] V →ₗ[F] Z) (w : κ → V) (r : V) : ℕ :=
  Nat.card {a : κ → V // SameK β w a ∧ Perp β r a}

open Classical in
theorem card_same [Fintype V] [Finite Z] {m e n ζ : ℕ} (A B : V)
    (hs : ∀ v, β v v = 0 ↔ v = 0 ∨ v = A ∨ v = B) (hAB : β A B + β B A ≠ 0)
    (hline : ∀ u v : V, β u u = 0 → β v v = 0 → β u v + β v u = 0 → u = 0 ∨ v = 0 ∨ u = v)
    (x : κ → E β) (t : Fin m → E β) (hx : NoRad β (fun i => (x i).v))
    (ht : Adm (fun i => (x i).v) t)
    (he : Module.finrank F (Th β (fun i => (x i).v)) = e) (hζ : Module.finrank F Z = ζ)
    (hn : ζ = e + n) :
    Nat.card {Y : κ ⊕ Fin m → E β //
      ∀ n ∈ S (κ ⊕ Fin m), ev (Sum.elim x t) n = 1 ↔ ev Y n = 1} =
    Nat.card Z ^ Fintype.card κ * (nSame β (fun i => (x i).v) 0 * J e n m +
      (nSame β (fun i => (x i).v) A + nSame β (fun i => (x i).v) B) *
        (J e (n + 1) m - J e n m)) := by
  rw [card_split _ _ _ (same_iff hline x t hx ht)]
  congr 1
  rw [sum_congr rfl fun a ha => card_adm A B hs hAB a
    (((mem_filter.mp ha).2.finrank).trans he) hζ hn]
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, filter_filter, filter_filter]
  simp only [sum_const, smul_eq_mul]
  have h0 : nSame β (fun i => (x i).v) 0 = #{a | SameK β (fun i => (x i).v) a} := by
    rw [nSame, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext a; simp [Perp]
  have hr : ∀ r, nSame β (fun i => (x i).v) r = #{a | SameK β (fun i => (x i).v) a ∧ Perp β r a} := by
    intro r
    rw [nSame, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [h0, hr, hr]
  ring

/-! ### All homomorphisms -/

/-- `a` satisfies the relations of `w`. -/
def LeK (β : V →ₗ[F] V →ₗ[F] Z) (w a : κ → V) : Prop :=
  ∀ M, IsSym M → theta β w M = 0 → theta β a M = 0

noncomputable def nLe [Fintype V] (β : V →ₗ[F] V →ₗ[F] Z) (w : κ → V) (r : V) : ℕ :=
  Nat.card {a : κ → V // LeK β w a ∧ Perp β r a}

theorem le_iff (x : κ → E β) (t : Fin 1 → E β) (hx : NoRad β (fun i => (x i).v))
    (ht : Adm (fun i => (x i).v) t) (y : κ → E β) (s : Fin 1 → E β) :
    (∀ n ∈ S (κ ⊕ Fin 1), ev (Sum.elim x t) n = 1 → ev (Sum.elim y s) n = 1) ↔
      LeK β (fun i => (x i).v) (fun i => (y i).v) ∧
        (β (s 0).v (s 0).v = 0 ∧ Perp β (s 0).v (fun i => (y i).v)) := by
  constructor
  · intro h
    have key : ∀ n ∈ S (κ ⊕ Fin 1), (n.v = 0 ∧
        theta β (fun i => (x i).v) (fun i i' => n.z (.inl i) (.inl i')) = 0) →
        ev (Sum.elim y s) n = 1 := fun n hn h' => h n hn ((ev_eq_one_iff x t hx ht n hn).mpr h')
    have hsym : ∀ i j : κ ⊕ Fin 1, (∀ a b, symM i j (.inl a) (.inl b) = 0) →
        theta β (fun i => (Sum.elim y s i).v) (symM i j) = 0 := by
      intro i j hij
      have h1 := key ⟨0, symM i j⟩ (mem_of_sym (symM_isSym i j))
        ⟨rfl, by simp only [hij]; exact map_zero (theta β _)⟩
      have h2 := ((E.eq_one_iff _).mp h1).2
      rw [ev_z] at h2
      simpa using h2
    have hss : β (s 0).v (s 0).v = 0 := by
      have := hsym (.inr 0) (.inr 0) (by simp [symM])
      rwa [theta_symM_self] at this
    have hsy : ∀ i, β (s 0).v (y i).v + β (y i).v (s 0).v = 0 := by
      intro i
      have := hsym (.inr 0) (.inl i) (by simp [symM])
      rwa [theta_symM_ne _ _ (by simp)] at this
    refine ⟨?_, hss, hsy⟩
    intro M hM h0
    have hb : IsSym (blk (m := 1) M) := by
      intro a b
      cases a <;> cases b <;> simp [blk]
      exact hM _ _
    have h1 := key ⟨0, blk M⟩ (mem_of_sym hb) ⟨rfl, h0⟩
    rw [E.eq_one_iff, ev_sum_z y s (s 0).v hss hsy
      (fun j => Or.inr (by rw [Subsingleton.elim j 0])) _ (mem_of_sym hb) (fun _ => rfl)] at h1
    simpa [ev_v, blk] using h1.2
  · rintro ⟨h1, h2, h3⟩ n hn h4
    obtain ⟨h5, h6⟩ := (ev_eq_one_iff x t hx ht n hn).mp h4
    rw [E.eq_one_iff, ev_sum_z y s (s 0).v h2 h3
      (fun j => Or.inr (by rw [Subsingleton.elim j 0])) n hn (fun i => congrFun h5 _),
      h1 _ (sym11 hn fun i => congrFun h5 _) h6, ev_v, h5]
    simp

open Classical in
theorem card_le [Fintype V] [Finite Z] (A B : V)
    (hs : ∀ v, β v v = 0 ↔ v = 0 ∨ v = A ∨ v = B) (hAB : β A B + β B A ≠ 0)
    (x : κ → E β) (t : Fin 1 → E β) (hx : NoRad β (fun i => (x i).v))
    (ht : Adm (fun i => (x i).v) t) :
    Nat.card {Y : κ ⊕ Fin 1 → E β //
      ∀ n ∈ S (κ ⊕ Fin 1), ev (Sum.elim x t) n = 1 → ev Y n = 1} =
    Nat.card Z ^ Fintype.card κ * (Nat.card Z * (nLe β (fun i => (x i).v) 0 +
      nLe β (fun i => (x i).v) A + nLe β (fun i => (x i).v) B)) := by
  have hA : A ≠ 0 := by rintro rfl; simp at hAB
  have hB : B ≠ 0 := by rintro rfl; simp at hAB
  have hne : A ≠ B := by rintro rfl; exact hAB (add_self' _)
  rw [card_split _ _ (fun a s => β (s 0).v (s 0).v = 0 ∧ Perp β (s 0).v a) (le_iff x t hx ht)]
  congr 1
  have h1 : ∀ a : κ → V, Nat.card {s : Fin 1 → E β // β (s 0).v (s 0).v = 0 ∧ Perp β (s 0).v a} =
      Nat.card Z * (1 + (if Perp β A a then 1 else 0) + (if Perp β B a then 1 else 0)) := by
    intro a
    have : Nat.card {s : Fin 1 → E β // β (s 0).v (s 0).v = 0 ∧ Perp β (s 0).v a} =
        Nat.card (Z × {v : V // β v v = 0 ∧ Perp β v a}) := by
      apply Nat.card_congr
      exact
        { toFun := fun s => ((s.1 0).z, ⟨(s.1 0).v, s.2⟩)
          invFun := fun p => ⟨fun _ => ⟨p.2.1, p.1⟩, p.2.2⟩
          left_inv := by
            intro s; apply Subtype.ext; ext1 j; rw [Subsingleton.elim j 0]
          right_inv := fun p => rfl }
    rw [this, Nat.card_prod]
    congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hP0 : Perp β 0 a := by intro i; simp
    have : (univ.filter fun v : V => β v v = 0 ∧ Perp β v a) =
        ({0} ∪ (if Perp β A a then {A} else ∅)) ∪ (if Perp β B a then {B} else ∅) := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton]
      rw [hs]
      constructor
      · rintro ⟨rfl | rfl | rfl, h⟩
        · simp
        · simp [h]
        · simp [h]
      · rintro ((rfl | h) | h)
        · exact ⟨Or.inl rfl, hP0⟩
        · split_ifs at h with hp
          · rw [mem_singleton] at h; subst h; exact ⟨by simp, hp⟩
          · simp at h
        · split_ifs at h with hp
          · rw [mem_singleton] at h; subst h; exact ⟨by simp, hp⟩
          · simp at h
    rw [this]
    split_ifs
    · rw [card_union_of_disjoint, card_union_of_disjoint] <;> simp [hA, hB, hA.symm, hB.symm, hne, hne.symm]
    · rw [union_empty, card_union_of_disjoint] <;> simp [hA, hA.symm]
    · rw [union_empty, card_union_of_disjoint] <;> simp [hB, hB.symm]
    · simp
  rw [sum_congr rfl fun a _ => h1 a, ← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_filter,
    ← sum_filter, filter_filter, filter_filter]
  simp only [sum_const, smul_eq_mul, mul_one]
  have h0 : nLe β (fun i => (x i).v) 0 = #{a | LeK β (fun i => (x i).v) a} := by
    rw [nLe, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext a; simp [Perp]
  have hr : ∀ r, nLe β (fun i => (x i).v) r = #{a | LeK β (fun i => (x i).v) a ∧ Perp β r a} := by
    intro r
    rw [nLe, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [h0, hr, hr]

end K1920
