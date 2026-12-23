module

public import Mathlib

@[expose] public section

/-!
# Kourovka Notebook, Problem 11.9 (I. I. Pyatetskii-Shapiro, communicated by Ya. G. Berkovich)

"Does there exist a finite non-soluble group G such that the set of characters induced by the
trivial characters of representatives of all conjugacy classes of subgroups of G is linearly
independent?"

Answer: no.  For a finite group G the characters are linearly independent if and only if G is
cyclic.  This is proved here for both readings of the question:

* as a *family* indexed by the chosen representatives, and
* as a *set* of functions (two non-conjugate subgroups can induce the same character, and then the
  set has fewer members than the family, so "independent set" is the weaker condition).

The induced character is defined by the usual formula
`(1_H)^G (g) = |H|⁻¹ * #{x ∈ G | x⁻¹ g x ∈ H}`, and is shown to be the number of cosets of `H`
fixed by `g` and the trace of `g` on the permutation module `ℂ[G ⧸ H]`.

The counting idea is that of M. Brescia, E. Ingrosso and M. Trombetti, arXiv:2608.16957v1.
The set version is not stated there.
-/

open scoped Classical in
/-- The character of `G` induced by the trivial character of `H`, by the standard formula. -/
noncomputable def indTriv {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (g : G) : ℂ :=
  (Nat.card H : ℂ)⁻¹ * ∑ x : G, if x⁻¹ * g * x ∈ H then (1 : ℂ) else 0

/-- `H` and `K` are conjugate subgroups. -/
def SubConj {G : Type*} [Group G] (H K : Subgroup G) : Prop :=
  ∃ a : G, H.map (MulAut.conj a).toMonoidHom = K

/-- `R` contains exactly one member of each conjugacy class of subgroups of `G`. -/
def IsRepSet {G : Type*} [Group G] (R : Set (Subgroup G)) : Prop :=
  ∀ H : Subgroup G, ∃! K, K ∈ R ∧ SubConj H K

namespace Kourovka119

variable {G : Type*} [Group G]

theorem mem_conj_iff (H : Subgroup G) (a y : G) :
    y ∈ H.map (MulAut.conj a).toMonoidHom ↔ a⁻¹ * y * a ∈ H := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    have : a⁻¹ * (a * h * a⁻¹) * a = h := by group
    simpa [this] using hh
  · intro h
    exact ⟨a⁻¹ * y * a, h, by simp [MulAut.conj_apply]; group⟩

theorem card_conj (H : Subgroup G) (a : G) :
    Nat.card (H.map (MulAut.conj a).toMonoidHom) = Nat.card H :=
  Subgroup.card_map_of_injective (MulAut.conj a).injective

section fin
variable [Fintype G]

/-- The induced character is unchanged when the subgroup is replaced by a conjugate. -/
theorem indTriv_conj {H K : Subgroup G} (h : SubConj H K) : indTriv H = indTriv K := by
  classical
  obtain ⟨a, rfl⟩ := h
  funext g
  unfold indTriv
  rw [card_conj]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight a⁻¹) _ _ fun x => ?_
  have : a⁻¹ * ((x * a⁻¹)⁻¹ * g * (x * a⁻¹)) * a = x⁻¹ * g * x := by group
  simp only [Equiv.coe_mulRight, mem_conj_iff, this]

theorem indTriv_ne_zero_iff (H : Subgroup G) (g : G) :
    indTriv H g ≠ 0 ↔ ∃ x : G, x⁻¹ * g * x ∈ H := by
  classical
  have hc : (Nat.card H : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  unfold indTriv
  rw [mul_ne_zero_iff, Finset.sum_boole, Nat.cast_ne_zero, Finset.card_ne_zero]
  simp [Finset.Nonempty]

theorem indTriv_one (H : Subgroup G) : indTriv H 1 = (Nat.card G : ℂ) / Nat.card H := by
  classical
  simp [indTriv, H.one_mem, div_eq_inv_mul]

/-- `g` and `h` generate conjugate cyclic subgroups. -/
def cycSetoid (G : Type*) [Group G] : Setoid G where
  r g h := SubConj (Subgroup.zpowers g) (Subgroup.zpowers h)
  iseqv := by
    refine ⟨fun g => ⟨1, ?_⟩, ?_, ?_⟩
    · ext y; rw [mem_conj_iff]; simp
    · rintro g h ⟨a, ha⟩
      refine ⟨a⁻¹, ?_⟩
      ext y
      rw [mem_conj_iff, ← ha, mem_conj_iff]
      have : a⁻¹ * (a⁻¹⁻¹ * y * a⁻¹) * a = y := by group
      rw [this]
    · rintro g h k ⟨a, ha⟩ ⟨b, hb⟩
      refine ⟨b * a, ?_⟩
      ext y
      rw [mem_conj_iff, ← hb, mem_conj_iff, ← ha, mem_conj_iff]
      have : (b * a)⁻¹ * y * (b * a) = a⁻¹ * (b⁻¹ * y * b) * a := by group
      rw [this]

/-- The value at `g` depends only on the conjugacy class of the cyclic subgroup `⟨g⟩`. -/
theorem indTriv_eq_of_rel (H : Subgroup G) {g h : G} (r : (cycSetoid G).r g h) :
    indTriv H g = indTriv H h := by
  classical
  obtain ⟨a, ha⟩ := r
  unfold indTriv
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun x => ?_
  have key : x⁻¹ * g * x ∈ H ↔ (a * x)⁻¹ * h * (a * x) ∈ H := by
    rw [← mem_conj_iff, ← mem_conj_iff, ← Subgroup.zpowers_le, ← Subgroup.zpowers_le, ← ha]
    constructor
    · rintro hle _ ⟨z, hz, rfl⟩
      have := hle hz
      rw [mem_conj_iff] at this ⊢
      have e : (a * x)⁻¹ * (MulAut.conj a).toMonoidHom z * (a * x) = x⁻¹ * z * x := by
        change (a * x)⁻¹ * (a * z * a⁻¹) * (a * x) = x⁻¹ * z * x
        group
      rwa [e]
    · intro hle z hz
      have := hle ⟨z, hz, rfl⟩
      rw [mem_conj_iff] at this ⊢
      have e : (a * x)⁻¹ * (MulAut.conj a).toMonoidHom z * (a * x) = x⁻¹ * z * x := by
        change (a * x)⁻¹ * (a * z * a⁻¹) * (a * x) = x⁻¹ * z * x
        group
      rw [e] at this
      exact this
  simp only [Equiv.coe_mulLeft]
  exact if_congr key rfl rfl

/-- Cyclic subgroups with the same induced character are conjugate. -/
theorem rel_of_indTriv_eq {g h : G}
    (e : indTriv (Subgroup.zpowers g) = indTriv (Subgroup.zpowers h)) : (cycSetoid G).r g h := by
  have step : ∀ {u v : G}, indTriv (Subgroup.zpowers u) = indTriv (Subgroup.zpowers v) →
      ∃ x : G, (Subgroup.zpowers u).map (MulAut.conj x).toMonoidHom ≤ Subgroup.zpowers v := by
    intro u v e
    have h0 : indTriv (Subgroup.zpowers u) u ≠ 0 :=
      (indTriv_ne_zero_iff _ _).mpr ⟨1, by simp⟩
    rw [e, indTriv_ne_zero_iff] at h0
    obtain ⟨x, hx⟩ := h0
    refine ⟨x⁻¹, ?_⟩
    rw [MonoidHom.map_zpowers, Subgroup.zpowers_le]
    simpa [MulAut.conj_apply] using hx
  obtain ⟨x, hx⟩ := step e
  obtain ⟨y, hy⟩ := step e.symm
  refine ⟨x, Subgroup.eq_of_le_of_card_ge hx ?_⟩
  have := Subgroup.card_le_of_le hy
  rw [card_conj] at this ⊢
  exact this

/-- If the *set* of all induced characters is linearly independent, then `G` is cyclic. -/
theorem isCyclic_of_linearIndepOn
    (hS : LinearIndepOn ℂ id (Set.range (indTriv (G := G)))) : IsCyclic G := by
  classical
  by_contra hnc
  let CL := Quotient (cycSetoid G)
  let S := Set.range (indTriv (G := G))
  have : Finite S := Set.finite_range _
  have := Fintype.ofFinite S
  have := Fintype.ofFinite CL
  -- upper bound: every member of `S` factors through `CL`
  have hle : Fintype.card S ≤ Fintype.card CL := by
    have h1 : LinearIndependent ℂ (fun s : S => fun q : CL => (s : G → ℂ) q.out) := by
      apply LinearIndependent.of_comp (LinearMap.funLeft ℂ ℂ (Quotient.mk (cycSetoid G)))
      have e : (LinearMap.funLeft ℂ ℂ (Quotient.mk (cycSetoid G)) ∘
          fun s : S => fun q : CL => (s : G → ℂ) q.out) = fun s : S => id (s : G → ℂ) := by
        funext s g
        obtain ⟨_, H, rfl⟩ := s
        exact indTriv_eq_of_rel H (Quotient.mk_out (s := cycSetoid G) g)
      rw [e]
      exact hS
    simpa [Module.finrank_fintype_fun_eq_card] using h1.fintype_card_le_finrank
  -- lower bound: cyclic subgroups give `|CL|` members of `S`, and `G` itself gives one more
  let f : Option CL → S := fun o =>
    match o with
    | none => ⟨indTriv ⊤, ⊤, rfl⟩
    | some q => ⟨indTriv (Subgroup.zpowers q.out), _, rfl⟩
  have hne : ∀ g : G, indTriv (⊤ : Subgroup G) ≠ indTriv (Subgroup.zpowers g) := by
    intro g e
    have h1 := congrFun e 1
    rw [indTriv_one, indTriv_one] at h1
    have hG : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hC : (Nat.card (Subgroup.zpowers g) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [Subgroup.card_top, div_self hG, eq_div_iff hC, one_mul] at h1
    have h2 : Nat.card (Subgroup.zpowers g) = Nat.card G := by exact_mod_cast h1
    exact hnc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, Subgroup.eq_top_of_card_eq _ h2⟩)
  have hf : Function.Injective f := by
    rintro (_ | p) (_ | q) h
    · rfl
    · exact absurd (congrArg Subtype.val h) (hne _)
    · exact absurd (congrArg Subtype.val h).symm (hne _)
    · have := rel_of_indTriv_eq (congrArg Subtype.val h)
      exact congrArg some (Quotient.out_equiv_out.mp this)
  have := Fintype.card_le_of_injective f hf
  rw [Fintype.card_option] at this
  omega

/-- For cyclic `G` the characters of all subgroups are linearly independent. -/
theorem linearIndependent_of_isCyclic [IsCyclic G] :
    LinearIndependent ℂ (indTriv (G := G)) := by
  classical
  have hcomm : ∀ x g : G, x⁻¹ * g * x = g := fun x g => by
    let := IsCyclic.commGroup (α := G)
    rw [mul_comm x⁻¹ g, inv_mul_cancel_right]
  rw [linearIndependent_iff']
  intro s c hsum
  by_contra hcon
  push Not at hcon
  obtain ⟨K₀, hK₀, hcK₀⟩ := hcon
  obtain ⟨H, hH⟩ := (s.filter fun K => c K ≠ 0).exists_maximal ⟨K₀, by simp [hK₀, hcK₀]⟩
  have hHs : H ∈ s ∧ c H ≠ 0 := by simpa using hH.prop
  obtain ⟨h, hh⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq H).mp inferInstance
  have hval := congrFun hsum h
  rw [Finset.sum_apply, Finset.sum_eq_single H] at hval
  · have : indTriv H h ≠ 0 := (indTriv_ne_zero_iff _ _).mpr ⟨1, by simp [← hh]⟩
    simp [hHs.2, this] at hval
  · intro K hKs hKH
    by_contra hne
    simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero, not_or] at hne
    obtain ⟨x, hx⟩ := (indTriv_ne_zero_iff _ _).mp hne.2
    rw [hcomm] at hx
    have hle : H ≤ K := by rw [← hh, Subgroup.zpowers_le]; exact hx
    exact hKH (le_antisymm (hH.le_of_ge (by simp [hKs, hne.1]) hle) hle)
  · exact fun h => absurd hHs.1 h

/-- Representatives of all classes give all the characters. -/
theorem image_eq_range {R : Set (Subgroup G)} (hR : IsRepSet R) :
    indTriv '' R = Set.range (indTriv (G := G)) := by
  refine Set.Subset.antisymm (Set.image_subset_range _ _) ?_
  rintro _ ⟨H, rfl⟩
  obtain ⟨K, ⟨hK, hc⟩, -⟩ := hR H
  exact ⟨K, hK, (indTriv_conj hc).symm⟩

/-- **Set version.** The set of characters induced by the trivial characters of representatives of
all conjugacy classes of subgroups is linearly independent iff `G` is cyclic. -/
theorem set_iff_isCyclic {R : Set (Subgroup G)} (hR : IsRepSet R) :
    LinearIndepOn ℂ id (indTriv '' R) ↔ IsCyclic G := by
  rw [image_eq_range hR]
  exact ⟨isCyclic_of_linearIndepOn, fun _ => linearIndependent_of_isCyclic.linearIndepOn_id⟩

/-- **Family version** (the Main Theorem of arXiv:2608.16957v1). -/
theorem family_iff_isCyclic {R : Set (Subgroup G)} (hR : IsRepSet R) :
    LinearIndependent ℂ (fun H : R => indTriv (H : Subgroup G)) ↔ IsCyclic G := by
  constructor
  · intro h
    refine (set_iff_isCyclic hR).mp ?_
    have := h.linearIndepOn_id
    rw [← Set.image_eq_range] at this
    exact this
  · intro _
    exact linearIndependent_of_isCyclic.comp _ Subtype.val_injective

end fin

/-- A set of representatives exists, so the statements above are not empty. -/
theorem exists_isRepSet (G : Type*) [Group G] : ∃ R : Set (Subgroup G), IsRepSet R := by
  classical
  have hsymm : ∀ {H K : Subgroup G}, SubConj H K → SubConj K H := by
    rintro H K ⟨a, rfl⟩
    refine ⟨a⁻¹, ?_⟩
    ext y
    rw [mem_conj_iff, mem_conj_iff]
    have : a⁻¹ * (a⁻¹⁻¹ * y * a⁻¹) * a = y := by group
    rw [this]
  have htrans : ∀ {H K L : Subgroup G}, SubConj H K → SubConj K L → SubConj H L := by
    rintro H K L ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨b * a, ?_⟩
    ext y
    rw [mem_conj_iff, mem_conj_iff, mem_conj_iff]
    have : (b * a)⁻¹ * y * (b * a) = a⁻¹ * (b⁻¹ * y * b) * a := by group
    rw [this]
  let s : Setoid (Subgroup G) :=
    ⟨SubConj, fun H => ⟨1, by ext y; rw [mem_conj_iff]; simp⟩, hsymm, htrans⟩
  refine ⟨Set.range (Quotient.out : Quotient s → Subgroup G), fun H => ?_⟩
  refine ⟨(Quotient.mk s H).out, ⟨⟨_, rfl⟩, hsymm (Quotient.mk_out (s := s) H)⟩, ?_⟩
  rintro _ ⟨⟨q, rfl⟩, hq⟩
  have : Quotient.mk s H = q := by
    rw [← Quotient.out_eq q]; exact Quotient.sound (s := s) hq
  rw [this]

/-- **Kourovka 11.9, answer no, set version**: there is no finite non-soluble group for which the
set of characters induced by the trivial characters of representatives of all conjugacy classes of
subgroups is linearly independent. -/
theorem kourovka_11_9 :
    ¬ ∃ (G : Type) (_ : Group G) (_ : Fintype G), ¬ Group.IsSolvable G ∧
      ∃ R : Set (Subgroup G), IsRepSet R ∧ LinearIndepOn ℂ id (indTriv '' R) := by
  rintro ⟨G, _, _, hns, R, hR, hli⟩
  have := (set_iff_isCyclic hR).mp hli
  exact hns inferInstance

/-- **Kourovka 11.9, answer no, family version.** -/
theorem kourovka_11_9_family :
    ¬ ∃ (G : Type) (_ : Group G) (_ : Fintype G), ¬ Group.IsSolvable G ∧
      ∃ R : Set (Subgroup G), IsRepSet R ∧
        LinearIndependent ℂ (fun H : R => indTriv (H : Subgroup G)) := by
  rintro ⟨G, _, _, hns, R, hR, hli⟩
  have := (family_iff_isCyclic hR).mp hli
  exact hns inferInstance

/-! ### The formula is the permutation character on cosets -/

/-- `indTriv H g` is the number of left cosets of `H` fixed by `g`. -/
theorem indTriv_eq_card_fixed [Fintype G] (H : Subgroup G) (g : G) :
    indTriv H g = Nat.card {c : G ⧸ H // g • c = c} := by
  classical
  have := Fintype.ofFinite H
  have := Fintype.ofFinite (G ⧸ H)
  have hmem : ∀ x : G, x⁻¹ * g * x ∈ H ↔ g • (x : G ⧸ H) = x := by
    intro x
    rw [eq_comm, MulAction.Quotient.smul_coe, QuotientGroup.eq, smul_eq_mul, mul_assoc]
  have hcard : Nat.card {x : G // x⁻¹ * g * x ∈ H}
      = Nat.card {c : G ⧸ H // g • c = c} * Nat.card H := by
    rw [← Nat.card_prod]
    refine Nat.card_congr ?_
    let e := Subgroup.groupEquivQuotientProdSubgroup (s := H)
    have he : ∀ x : G, (e x).1 = (x : G ⧸ H) := fun x => rfl
    refine (e.subtypeEquiv (q := fun p => g • p.1 = p.1) fun x => ?_).trans ?_
    · rw [he]; exact hmem x
    · exact
        { toFun := fun p => (⟨p.1.1, p.2⟩, p.1.2)
          invFun := fun p => ⟨(p.1.1, p.2), p.1.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
  have hH : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  unfold indTriv
  rw [Finset.sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hcard]
  push_cast
  field_simp

end Kourovka119

#print axioms Kourovka119.kourovka_11_9
#print axioms Kourovka119.kourovka_11_9_family
#print axioms Kourovka119.set_iff_isCyclic
#print axioms Kourovka119.family_iff_isCyclic
#print axioms Kourovka119.exists_isRepSet
#print axioms Kourovka119.indTriv_eq_card_fixed
