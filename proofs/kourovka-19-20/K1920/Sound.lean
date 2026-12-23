module

public import K1920.Check

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Finset

namespace K1920

/-! ### What the check of one subspace proves -/

theorem foldr_spec (t : ℕ) (g : ℕ → ℕ) (zs : List ℕ) (c : ℕ) (hc : c < 512) :
    ((zs.foldr (fun z m => cond (Nat.testBit t z) (Nat.land m (g z)) m) (2 ^ 512 - 1)).testBit c = true
      ↔ ∀ z ∈ zs, t.testBit z = true → (g z).testBit c = true) := by
  induction zs with
  | nil =>
    simp only [List.foldr_nil, Nat.testBit_two_pow_sub_one]
    simp [hc]
  | cons z zs ih =>
    rw [List.foldr_cons]
    simp only [List.mem_cons, forall_eq_or_imp]
    cases h : t.testBit z
    · simp only [cond_false, ih]; simp
    · simp only [cond_true]
      rw [show ∀ a b : ℕ, Nat.land a b = a &&& b from fun _ _ => rfl, Nat.testBit_and,
        Bool.and_eq_true, ih]
      tauto

theorem foldr_lt (t : ℕ) (g : ℕ → ℕ) (zs : List ℕ) :
    zs.foldr (fun z m => cond (Nat.testBit t z) (Nat.land m (g z)) m) (2 ^ 512 - 1) < 2 ^ 512 := by
  induction zs with
  | nil => exact Nat.sub_lt (Nat.two_pow_pos _) one_pos
  | cons z zs ih =>
    rw [List.foldr_cons]
    cases t.testBit z
    · exact ih
    · exact lt_of_le_of_lt Nat.and_le_left ih

theorem X3_cases {P : X 3 → Prop} (h0 : P 0) (h : ∀ z ∈ [1, 2, 3, 4, 5, 6, 7], ∀ hz : z < 2 ^ 3, P ⟨z, hz⟩) :
    ∀ z, P z := by
  rintro ⟨z, hz⟩
  have : z = 0 ∨ z ∈ [1, 2, 3, 4, 5, 6, 7] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  rcases this with rfl | h'
  · exact h0
  · exact h z h' hz

theorem nz {z : ℕ} (h : z ∈ [1, 2, 3, 4, 5, 6, 7]) : z < 8 ∧ z ≠ 0 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega

theorem X_eq_zero {n : ℕ} (x : X n) : x = 0 ↔ x.1 = 0 := ⟨fun h => h ▸ rfl, fun h => X.ext h⟩

theorem am_spec {t : ℕ} {T : Submodule F (X 3)} (h : Rep t T) (c : Fin 512) :
    (am t).testBit c.1 = true ↔ ∀ z ∈ T, lin c z = 0 := by
  unfold am
  rw [foldr_spec _ _ _ _ c.2]
  constructor
  · intro h1
    refine X3_cases (fun _ => map_zero _) fun z hz hz8 hzT => ?_
    rw [X_eq_zero]
    exact (testBit_km z (nz hz).1 c.1 c.2).mp (h1 z hz ((h ⟨z, hz8⟩).mpr hzT))
  · intro h1 z hz ht
    have := h1 ⟨z, (nz hz).1⟩ ((h ⟨z, (nz hz).1⟩).mp ht)
    exact (testBit_km z (nz hz).1 c.1 c.2).mpr ((X_eq_zero _).mp this)

theorem im_spec {t : ℕ} {T : Submodule F (X 3)} (h : Rep t T) (c : Fin 512) :
    (im t).testBit c.1 = true ↔ ∀ z ∈ T, lin c z = 0 → z = 0 := by
  unfold im
  rw [foldr_spec _ _ _ _ c.2]
  have e : ∀ z, (Nat.xor (2 ^ 512 - 1) (km z)).testBit c.1 = !(km z).testBit c.1 := by
    intro z
    rw [show ∀ a b : ℕ, Nat.xor a b = a ^^^ b from fun _ _ => rfl, Nat.testBit_xor,
      Nat.testBit_two_pow_sub_one]
    simp [c.2]
  simp only [e]
  constructor
  · intro h1
    refine X3_cases (fun _ _ => rfl) fun z hz hz8 hzT h0 => ?_
    have h2 := h1 z hz ((h ⟨z, hz8⟩).mpr hzT)
    rw [(testBit_km z (nz hz).1 c.1 c.2).mpr ((X_eq_zero _).mp h0)] at h2
    cases h2
  · intro h1 z hz ht
    cases h2 : (km z).testBit c.1
    · rfl
    · have h3 := h1 ⟨z, (nz hz).1⟩ ((h ⟨z, (nz hz).1⟩).mp ht)
        ((X_eq_zero _).mpr ((testBit_km z (nz hz).1 c.1 c.2).mp h2))
      exact absurd ((X_eq_zero _).mp h3) (nz hz).2

theorem gensN_eq (l : List (X 5)) : gensN (l.map X.val) = (gens l).map X.val := by
  induction l with
  | nil => rfl
  | cons w t ih =>
    rw [gens_cons, List.map_append, List.map_cons, ← ih, List.map_cons]
    change bt w.1 w.1 :: ((t.map X.val).map fun v => bb w.1 v) ++ gensN (t.map X.val) = _
    rw [List.map_map, List.map_map]
    rfl

theorem set_range_get {α : Type} (l : List α) : Set.range l.get = {z | z ∈ l} := by
  ext z
  rw [Set.mem_range, Set.mem_setOf_eq, List.mem_iff_get]

theorem cn_spec (l : List (X 5)) (r : X 5) (c : Fin 512) :
    cn (l.map X.val) r.1 c.1 = Nat.card {a // Mon bl (lin c) l.get a ∧ Perp bl r a} := by
  have h1 := cnt_spec (ln c.1) (ln_lt c.1 c.2) l
    (fun i => qm (ln c.1 (bt (l.get i).1 (l.get i).1)) &&& bm r.1 0) (fun i =>
      lt_of_le_of_lt Nat.and_le_left (lt_of_le_of_lt Nat.and_le_right (by norm_num)))
  have h2 : (List.ofFn fun i => qm (ln c.1 (bt (l.get i).1 (l.get i).1)) &&& bm r.1 0) =
      (l.map X.val).map fun w => Nat.land (qm (ln c.1 (bt w w))) (bm r.1 0) := by
    apply List.ext_get
    · simp
    · intro i h h'; simp
  rw [h2] at h1
  unfold cn
  rw [h1]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro a
  have e : ∀ x y : X 3, x = y ↔ x.1 = y.1 := fun x y => ⟨fun h => h ▸ rfl, X.ext⟩
  simp only [Nat.testBit_and, Bool.and_eq_true, Mon, Perp, e]
  have k1 : ∀ i, ((qm (ln c.1 (bt (l.get i).1 (l.get i).1))).testBit (a i).1 = true ↔
      (bl (a i) (a i)).1 = (lin c (bl (l.get i) (l.get i))).1) := fun i =>
    testBit_qm _ (ln_lt c.1 c.2 _ (bt_lt _ _)) _ (a i).2
  have k2 : ∀ i, ((bm r.1 0).testBit (a i).1 = true ↔ (bl r (a i) + bl (a i) r).1 = (0 : X 3).1) :=
    fun i => testBit_bm _ r.2 _ (by norm_num) _ (a i).2
  simp only [k1, k2]
  constructor
  · rintro ⟨h, h'⟩; exact ⟨⟨fun i => (h i).1, h'⟩, fun i => (h i).2⟩
  · rintro ⟨⟨h, h'⟩, h''⟩; exact ⟨fun i => ⟨h i, h'' i⟩, h'⟩

theorem ann_spec (l : List (X 5)) {t : ℕ} (h : Rep t (Th bl l.get)) :
    ann bl l.get = sumBits 512 (am t) fun _ => 1 := by
  classical
  rw [← sum_lin_bits (am t) (foldr_lt _ _ _) (fun C => ∀ z ∈ Th bl l.get, C z = 0)
    (am_spec h) (fun _ => 1) _ fun _ _ => rfl, ann, Nat.card_eq_fintype_card, Fintype.card_subtype,
    card_eq_sum_ones]

theorem same_spec (l : List (X 5)) {t : ℕ} (h : Rep t (Th bl l.get)) (r : X 5) :
    sumBits 512 (im t) (cn (l.map X.val) r.1) = ann bl l.get * nSame bl l.get r := by
  classical
  rw [← pairs_same, ← sum_lin_bits (im t) (foldr_lt _ _ _)
    (fun C => ∀ z ∈ Th bl l.get, C z = 0 → z = 0) (im_spec h)
    (fun C => Nat.card {a // Mon bl C l.get a ∧ Perp bl r a}) _ fun c _ => (cn_spec l r c).symm]
  apply sum_congr _ fun _ _ => rfl
  ext C; simp only [mem_filter]

theorem same_spec2 (l : List (X 5)) {t : ℕ} (h : Rep t (Th bl l.get)) :
    (sumBits 512 (im t) fun c => Nat.add (cn (l.map X.val) 1 c) (cn (l.map X.val) 2 c)) =
      ann bl l.get * (nSame bl l.get eA + nSame bl l.get eB) := by
  have hlt : im t < 2 ^ 512 := foldr_lt _ _ _
  rw [mul_add, ← same_spec l h, ← same_spec l h, sumBits_eq _ _ _ hlt,
    sumBits_eq _ _ _ hlt, sumBits_eq _ _ _ hlt, ← sum_add_distrib]
  rfl

/-- The image of `H` in `V`. -/
def proj (H : Subgroup (E (lift2 bl))) : Submodule F (X 5) :=
  AddSubgroup.toZModSubmodule 2
    { carrier := {v | ∃ h ∈ H, h.v = v}
      zero_mem' := ⟨1, H.one_mem, rfl⟩
      add_mem' := by
        rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩; exact ⟨g * h, H.mul_mem hg hh, rfl⟩
      neg_mem' := by
        rintro _ ⟨g, hg, rfl⟩
        exact ⟨g, hg, (ZModModule.neg_eq_self _).symm⟩ }

theorem mem_proj {H : Subgroup (E (lift2 bl))} {v : X 5} : v ∈ proj H ↔ ∃ h ∈ H, h.v = v := Iff.rfl

theorem over_iff {k d : ℕ} (D : Dat (lift2 bl) k d) {mask : ℕ}
    (h : Rep mask (Submodule.span F (Set.range D.w) ⊔ LinearMap.range D.ρ)) (H : Subgroup (E (lift2 bl))) :
    D.Over H ↔ Rep mask (proj H) := by
  have h1 : ∀ v, v ∈ Submodule.span F (Set.range D.w) ⊔ LinearMap.range D.ρ ↔
      ∃ (N : Fin k → F) (c : Fin d → F), v = ∑ i, N i • D.w i + D.ρ c := by
    intro v
    rw [Submodule.mem_sup]
    constructor
    · rintro ⟨y, hy, _, ⟨c, rfl⟩, rfl⟩
      obtain ⟨N, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hy
      exact ⟨N, c, rfl⟩
    · rintro ⟨N, c, rfl⟩
      exact ⟨_, (Submodule.mem_span_range_iff_exists_fun F).mpr ⟨N, rfl⟩, _, ⟨c, rfl⟩, rfl⟩
  unfold Dat.Over Rep
  simp only [← h1, mem_proj, ← h _]
  exact forall_congr' fun v => ⟨Iff.symm, Iff.symm⟩

theorem noRad_of (l : List (X 5)) (hli : LinearIndependent F l.get)
    (hr : ∀ s ∈ [eA, eB], s ∈ Submodule.span F (Set.range l.get) → ∃ w ∈ l, bl s w + bl w s ≠ 0) :
    NoRad bl l.get := by
  intro N h1 h2
  have hu : ∑ i, N i • l.get i ∈ Submodule.span F (Set.range l.get) :=
    (Submodule.mem_span_range_iff_exists_fun F).mpr ⟨N, rfl⟩
  have key : ∀ s ∈ [eA, eB], ∑ i, N i • l.get i ≠ s := by
    intro s hs e
    rw [e] at hu h2
    obtain ⟨w, hw, hne⟩ := hr s hs hu
    obtain ⟨i, rfl⟩ := List.get_of_mem hw
    exact hne (h2 i)
  rcases (bl_sing _).mp h1 with h | h | h
  · funext i; exact Fintype.linearIndependent_iff.mp hli N h i
  · exact absurd h (key _ (by simp))
  · exact absurd h (key _ (by simp))

/-- The data of an entry with `d = 0`. -/
def dat0 (l : List (X 5)) (h : NoRad bl l.get) : Dat (lift2 bl) l.length 0 where
  w := l.get
  ρ := 0
  r := 0
  noRad := (noRad_lift2 bl l.get).mpr h
  inj := fun _ _ _ => Subsingleton.elim _ _
  sing := by simp
  perp := by intro i; simp
  line := fun _ => Or.inl rfl

/-- The data of an entry with `d = 1`. -/
def dat1 (l : List (X 5)) (h : NoRad bl l.get) (r : X 5) (hr : bl r r = 0) (h0 : r ≠ 0)
    (hp : Perp bl r l.get) : Dat (lift2 bl) l.length 1 where
  w := l.get
  ρ := (LinearMap.proj 0 : (Fin 1 → F) →ₗ[F] F).smulRight r
  r := r
  noRad := (noRad_lift2 bl l.get).mpr h
  inj := by
    intro c c' h
    simp only [LinearMap.smulRight_apply, LinearMap.proj_apply] at h
    funext i
    rw [Subsingleton.elim i 0]
    exact smul_left_injective F h0 h
  sing := by rw [lift2_apply, hr]; rfl
  perp := (perp_lift2 bl r l.get).mpr hp
  line := by
    intro c
    simp only [LinearMap.smulRight_apply, LinearMap.proj_apply]
    rcases f2 (c 0) with h | h <;> simp [h]

theorem range_dat1 (l : List (X 5)) (h : NoRad bl l.get) (r : X 5) (hr : bl r r = 0) (h0 : r ≠ 0)
    (hp : Perp bl r l.get) : LinearMap.range (dat1 l h r hr h0 hp).ρ = Submodule.span F {r} := by
  ext v
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨c 0, rfl⟩
  · rintro ⟨a, rfl⟩; exact ⟨fun _ => a, rfl⟩

end K1920
