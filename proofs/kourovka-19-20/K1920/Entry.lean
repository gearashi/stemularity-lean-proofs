module

public import K1920.Sound

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Finset

namespace K1920

theorem lift_list : ∀ ws : List ℕ, (∀ w ∈ ws, w < 32) → ∃ l : List (X 5), l.map X.val = ws
  | [], _ => ⟨[], rfl⟩
  | w :: ws, h => by
    obtain ⟨l, rfl⟩ := lift_list ws fun v hv => h v (List.mem_cons_of_mem _ hv)
    exact ⟨⟨w, h w List.mem_cons_self⟩ :: l, rfl⟩

theorem finrank_Z : Module.finrank F (X 3 × F) = 4 := by
  rw [Module.finrank_prod, X.finrank, Module.finrank_self]

theorem lift_sing (v : X 5) : lift2 bl v v = 0 ↔ v = 0 ∨ v = eA ∨ v = eB := by
  rw [← bl_sing]; simp [lift2_apply, Prod.ext_iff]

theorem lift_AB : lift2 bl eA eB + lift2 bl eB eA ≠ 0 := by
  rw [Ne, lift2_sum_zero]; exact bl_AB

theorem lift_line (u v : X 5) (hu : lift2 bl u u = 0) (hv : lift2 bl v v = 0)
    (h : lift2 bl u v + lift2 bl v u = 0) : u = 0 ∨ v = 0 ∨ u = v := by
  rw [lift2_sum_zero] at h
  rw [lift_sing, ← bl_sing] at hu hv
  exact bl_line u v hu hv h

/-- What the check proves about a list of vectors. -/
structure Good (l : List (X 5)) (r e mask n0 n1 : ℕ) : Prop where
  noRad : NoRad bl l.get
  fr : Module.finrank F (Th bl l.get) = e
  s0 : nSame bl l.get 0 = n0
  s1 : nSame bl l.get eA + nSame bl l.get eB = n1
  rr : (r = 0 ∧ Rep mask (Submodule.span F (Set.range l.get))) ∨
    (r ≠ 0 ∧ ∃ r' : X 5, bl r' r' = 0 ∧ r' ≠ 0 ∧ Perp bl r' l.get ∧
      Rep mask (Submodule.span F (Set.range l.get) ⊔ Submodule.span F {r'}))

theorem chk_good (l : List (X 5)) (r e mask n0 n1 : ℕ)
    (h : chk (l.map X.val) r e mask n0 n1 = true) : Good l r e mask n0 n1 := by
  unfold chk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hs⟩, ht⟩, hc⟩, hr⟩, hA⟩, hB⟩, he⟩, ha⟩, h0⟩, h1⟩ := h
  have hs := Nat.blt_eq.mp hs
  have ht := Nat.blt_eq.mp ht
  have hc := Nat.eq_of_beq_eq_true hc
  have he := Nat.eq_of_beq_eq_true he
  have ha := Nat.blt_eq.mp ha
  have h0 := Nat.eq_of_beq_eq_true h0
  have h1 := Nat.eq_of_beq_eq_true h1
  have rs : Rep (spanMask (l.map X.val)) (Submodule.span F (Set.range l.get)) := by
    rw [set_range_get]; exact rep_span (by norm_num) l
  have rt : Rep (spanMask (gensN (l.map X.val))) (Th bl l.get) := by
    rw [gensN_eq, Th_eq]; exact rep_span (by norm_num) (gens l)
  have hfr : Module.finrank F (Submodule.span F (Set.range l.get)) = l.length := by
    have h2 := rs.card hs
    rw [show 2 ^ 5 = 32 from rfl, hc, List.length_map] at h2
    exact (Nat.pow_right_injective le_rfl h2).symm
  have hli : LinearIndependent F l.get := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
    exact hfr.symm
  have hfe : Module.finrank F (Th bl l.get) = e := by
    have h2 := rt.card ht
    rw [show 2 ^ 3 = 8 from rfl, he] at h2
    exact (Nat.pow_right_injective le_rfl h2).symm
  have hann := ann_spec l rt
  have hwit : ∀ s : X 5, (!(Nat.testBit (spanMask (l.map X.val)) s.1) ||
      (l.map X.val).any (fun w => !(Nat.beq (bb s.1 w) 0))) = true →
      s ∈ Submodule.span F (Set.range l.get) → ∃ w ∈ l, bl s w + bl w s ≠ 0 := by
    intro s h2 h3
    rw [(rs s).mpr h3] at h2
    simp only [Bool.not_true, Bool.false_or, List.any_map, List.any_eq_true] at h2
    obtain ⟨w, hw, h4⟩ := h2
    refine ⟨w, hw, fun h5 => ?_⟩
    have : bb s.1 w.1 = 0 := (X_eq_zero _).mp h5
    simp [this] at h4
  refine ⟨noRad_of l hli ?_, hfe, ?_, ?_, ?_⟩
  · intro s hs'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl
    · exact hwit eA hA
    · exact hwit eB hB
  · have h2 := same_spec l rt 0
    rw [← hann] at h0 ha
    exact Nat.eq_of_mul_eq_mul_left ha (h2.symm.trans h0.symm)
  · have h2 := same_spec2 l rt
    rw [← hann] at h1 ha
    exact Nat.eq_of_mul_eq_mul_left ha (h2.symm.trans h1.symm)
  · rw [Bool.or_eq_true] at hr
    rcases hr with hr | hr
    · rw [Bool.and_eq_true] at hr
      refine Or.inl ⟨Nat.eq_of_beq_eq_true hr.1, ?_⟩
      rw [← Nat.eq_of_beq_eq_true hr.2]; exact rs
    · simp only [Bool.and_eq_true, Bool.or_eq_true] at hr
      obtain ⟨⟨⟨hr12, hm⟩, hn⟩, hp⟩ := hr
      have hr12 : r = 1 ∨ r = 2 := hr12.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
      have hr32 : r < 2 ^ 5 := by rcases hr12 with rfl | rfl <;> norm_num
      have hr0 : r ≠ 0 := by rcases hr12 with rfl | rfl <;> norm_num
      refine Or.inr ⟨hr0, ⟨r, hr32⟩, ?_, fun h => hr0 ((X_eq_zero _).mp h), ?_, ?_⟩
      · rw [bl_sing]
        rcases hr12 with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · intro i
        rw [List.all_map, List.all_eq_true] at hp
        exact (X_eq_zero _).mpr (Nat.eq_of_beq_eq_true (hp _ (List.get_mem l i)))
      · rw [← Nat.eq_of_beq_eq_true hm]
        exact rs.step le_rfl ⟨r, hr32⟩

/-- The group of the example. -/
abbrev Gr : Type := E (lift2 bl)

noncomputable instance : Fintype (Subgroup Gr) := Fintype.ofFinite _

open Classical in
/-- Injective homomorphisms from the subgroups over the subspace with the given marks. -/
noncomputable def part (mask : ℕ) : ℕ :=
  ∑ H : Subgroup Gr with Rep mask (proj H), Nat.card {f : H →* Gr // Function.Injective f}

theorem chk_part (ws : List ℕ) (r e mask n0 n1 : ℕ) (h : chk ws r e mask n0 n1 = true) :
    part mask = perW 4 e ws.length (if r = 0 then 0 else 1) n0 n1 := by
  classical
  have h32 : ∀ w ∈ ws, w < 32 := by
    unfold chk at h
    simp only [Bool.and_eq_true] at h
    intro w hw
    have := h.1.1.1.1.1.1.1.1.1.1
    rw [List.all_eq_true] at this
    exact Nat.blt_eq.mp (this w hw)
  obtain ⟨l, rfl⟩ := lift_list ws h32
  have g := chk_good l r e mask n0 n1 h
  rw [List.length_map]
  rcases g.rr with ⟨h0, hrep⟩ | ⟨h0, r', h1, h2, h3, hrep⟩
  · rw [if_pos h0]
    let D := dat0 l g.noRad
    have h4 := sum_over D (by norm_num) eA eB lift_sing lift_AB lift_line
      ((finrank_lift2 bl l.get).trans g.fr) finrank_Z
    simp only [nSame_lift2] at h4
    rw [show nSame bl D.w 0 = n0 from g.s0, show nSame bl D.w eA + nSame bl D.w eB = n1 from g.s1] at h4
    rw [← h4]
    apply sum_congr _ fun _ _ => rfl
    ext H
    simp only [mem_filter, mem_univ, true_and]
    refine (over_iff D ?_ H).symm
    have : LinearMap.range D.ρ = ⊥ := LinearMap.range_zero
    rw [this, sup_bot_eq]
    exact hrep
  · rw [if_neg h0]
    let D := dat1 l g.noRad r' h1 h2 h3
    have h4 := sum_over D le_rfl eA eB lift_sing lift_AB lift_line
      ((finrank_lift2 bl l.get).trans g.fr) finrank_Z
    simp only [nSame_lift2] at h4
    rw [show nSame bl D.w 0 = n0 from g.s0, show nSame bl D.w eA + nSame bl D.w eB = n1 from g.s1] at h4
    rw [← h4]
    apply sum_congr _ fun _ _ => rfl
    ext H
    simp only [mem_filter, mem_univ, true_and]
    refine (over_iff D ?_ H).symm
    rw [show LinearMap.range D.ρ = Submodule.span F {r'} from range_dat1 l g.noRad r' h1 h2 h3]
    exact hrep

/-! ### All subspaces -/

/-- One line of the table: marks, basis, `r`, dimension of `Th`, and the two counts. -/
abbrev Ent : Type := ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ

def Ent.ok (x : Ent) : Bool := chk x.2.1 x.2.2.1 x.2.2.2.1 x.1 x.2.2.2.2.1 x.2.2.2.2.2

def Ent.val (x : Ent) : ℕ :=
  perW 4 x.2.2.2.1 x.2.1.length (if x.2.2.1 = 0 then 0 else 1) x.2.2.2.2.1 x.2.2.2.2.2

theorem sum_part (L : List Ent) (h : L.all Ent.ok = true) :
    (L.map fun x => part x.1).sum = (L.map Ent.val).sum := by
  congr 1
  apply List.map_congr_left
  intro x hx
  exact chk_part _ _ _ _ _ _ (List.all_eq_true.mp h x hx)

open Classical in
theorem sum_parts (L : List ℕ) (hL : L.Nodup) (hlt : ∀ m ∈ L, m < 2 ^ 2 ^ 5)
    (hall : ∀ W : Submodule F (X 5), ∃ m ∈ L, Rep m W) :
    ∑ H : Subgroup Gr, Nat.card {f : H →* Gr // Function.Injective f} = (L.map part).sum := by
  rw [← List.sum_toFinset part hL]
  unfold part
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro H _
  obtain ⟨m, hm, hr⟩ := hall (proj H)
  rw [sum_eq_single m, if_pos hr]
  · intro m' hm' hne
    rw [if_neg]
    intro hr'
    exact hne (hr'.eq hr (hlt _ (List.mem_toFinset.mp hm')) (hlt _ hm))
  · intro h; exact absurd (List.mem_toFinset.mpr hm) h

theorem complete (L : List ℕ) (h1 : 1 ∈ L) (hst : ∀ m ∈ L, ∀ v < 32, step m v ∈ L)
    (W : Submodule F (X 5)) : ∃ m ∈ L, Rep m W := by
  classical
  have key : ∀ l : List (X 5), ∃ m ∈ L, Rep m (Submodule.span F {z | z ∈ l}) := by
    intro l
    induction l with
    | nil =>
      refine ⟨1, h1, ?_⟩
      have : {z : X 5 | z ∈ ([] : List (X 5))} = ∅ := by ext; simp
      rw [this, Submodule.span_empty]; exact rep_bot
    | cons g l ih =>
      obtain ⟨m, hm, hr⟩ := ih
      refine ⟨step m g.1, hst m hm g.1 g.2, ?_⟩
      have e : {z : X 5 | z ∈ g :: l} = {z | z ∈ l} ∪ {g} := by ext z; simp [or_comm]
      rw [e, Submodule.span_union]
      exact hr.step le_rfl g
  obtain ⟨m, hm, hr⟩ := key (univ.filter (· ∈ W)).toList
  refine ⟨m, hm, ?_⟩
  have : {z : X 5 | z ∈ (univ.filter (· ∈ W)).toList} = W := by ext z; simp
  rwa [this, Submodule.span_eq] at hr

end K1920
