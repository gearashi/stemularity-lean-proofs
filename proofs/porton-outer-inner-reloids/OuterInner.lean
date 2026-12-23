module

public import Mathlib

@[expose] public section

/-!
# Which outer reloids are equal to inner ones? (V. Porton)

Source of the question: Open Problem Garden, "Which outer reloids are equal to inner ones"
(V. Porton, 1 December 2016): characterize the funcoids `f` with `(RLD)_in f = (RLD)_out f`.

The definitions are the ones in V. Porton, *Algebraic General Topology, Volume 1*, draft of
6 June 2015 (page numbers are those of the 260-page PDF).

* Definition 6.1, p. 96: a funcoid from `A` to `B` is a pair of maps between the sets of filters
  with `Y ⊓ ⟨f⟩X ≠ ⊥ ↔ X ⊓ ⟨f⁻¹⟩Y ≠ ⊥` (`Funcoid`). Filters may be improper.
* Definition 6.8, p. 96: `X [f] Y ↔ Y ⊓ ⟨f⟩X ≠ ⊥` (`Funcoid.Rel`).
* Definition 6.33, p. 100: `f ⊑ g ↔ [f] ⊆ [g]` (the order on `Funcoid`).
* Definition 6.29, p. 100: the principal funcoid of a binary relation (`Funcoid.ofRel`).
* Definition 6.71, p. 107: the funcoidal product `a ×FCD b` (`Funcoid.prod`).
* A reloid from `A` to `B` is a filter on `A × B`, ordered as in Mathlib. The reloidal product
  `a ×RLD b` is Mathlib's product filter `a ×ˢ b`.
* Section 8.1, p. 131: `(FCD) g` (`Funcoid.fcd`; `fcd_rel_iff_forall` is the book's definition).
* Section 8.2, p. 134: `(RLD)_out f` (`Funcoid.rldOut`) and `(RLD)_in f` (`Funcoid.rldIn`).
* Definition 8.42, p. 137: funcoidal reloids (`Funcoid.IsFuncoidal`).
* Definitions 7.44 and 7.45, p. 127: complete and co-complete reloids
  (`Funcoid.IsComplete`, `Funcoid.IsCoComplete`).

Main results, all in the namespace `Porton.Funcoid`.

* `rldIn_eq_rldOut_iff_rect`: `(RLD)_in f = (RLD)_out f` iff every binary relation above `f`
  contains a finite union of rectangles above `f`.
* `rldIn_eq_rldOut_iff_complete_sup`: if no weakly inaccessible cardinal is at most `#A` or `#B`,
  then `(RLD)_in f = (RLD)_out f` iff `(RLD)_in f` is the join of a complete and a co-complete
  reloid. `rldIn_eq_rldOut_iff_of_countable` is the case of countable sets.
* `rldIn_eq_rldOut_iff_pointwise`: the same condition in terms of the values of `f` at points.
* `rldIn_eq_rldOut_of_complete_sup`, `rldIn_eq_rldOut_of_rigid`: sufficient conditions for all sets.
* `not_complete_sup_of_measurable`: a nonprincipal countably complete ultrafilter gives an `f` with
  `(RLD)_in f = (RLD)_out f` that is not such a join, so the hypothesis on cardinals can't be
  dropped.
* `rldIn_eq_rldOut_iff_two_part`: `(RLD)_in f = (RLD)_out f` iff `(FCD)(RLD)_out f = f` and
  `(RLD)_out f` is funcoidal. `recovery_not_sufficient` and `funcoidal_not_sufficient` show that
  neither half is enough.
* `rldIn_eq_rldOut_ofRel_iff`: for a principal funcoid, equality holds iff the relation is a finite
  union of rectangles.
-/

open Filter Set Cardinal

namespace Porton

universe u v

variable {A : Type u} {B : Type v}

/-! ## Contacts

A funcoid is determined by the relation `X [f] Y` between sets (Theorem 6.28 (2), p. 99). Such a
relation is called a contact here. -/

/-- A relation between subsets of `A` and subsets of `B` with the properties (6.3) of the book. -/
structure Contact (A : Type u) (B : Type v) where
  con : Set A → Set B → Prop
  empty_left : ∀ Y, ¬ con ∅ Y
  empty_right : ∀ X, ¬ con X ∅
  union_left : ∀ X X' Y, con (X ∪ X') Y ↔ con X Y ∨ con X' Y
  union_right : ∀ X Y Y', con X (Y ∪ Y') ↔ con X Y ∨ con X Y'

namespace Contact

/-- The reverse contact. -/
def swap (c : Contact A B) : Contact B A where
  con Y X := c.con X Y
  empty_left := c.empty_right
  empty_right := c.empty_left
  union_left Y Y' X := c.union_right X Y Y'
  union_right Y X X' := c.union_left X X' Y

theorem mono (c : Contact A B) {X X' : Set A} {Y Y' : Set B} (hX : X ⊆ X') (hY : Y ⊆ Y')
    (h : c.con X Y) : c.con X' Y' := by
  have h1 : c.con X' Y := by
    have := (c.union_left X X' Y).2 (Or.inl h)
    rwa [union_eq_right.2 hX] at this
  have := (c.union_right X' Y Y').2 (Or.inl h1)
  rwa [union_eq_right.2 hY] at this

theorem nonempty_left (c : Contact A B) {X : Set A} {Y : Set B} (h : c.con X Y) : X.Nonempty := by
  rw [nonempty_iff_ne_empty]; rintro rfl; exact c.empty_left _ h

theorem nonempty_right (c : Contact A B) {X : Set A} {Y : Set B} (h : c.con X Y) : Y.Nonempty :=
  c.swap.nonempty_left h

theorem not_con_biUnion (c : Contact A B) {ι : Type*} {s : Set ι} (hs : s.Finite) (X : Set A)
    (N : ι → Set B) (h : ∀ i ∈ s, ¬ c.con X (N i)) : ¬ c.con X (⋃ i ∈ s, N i) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa using c.empty_right X
  | @insert i s _ _ ih =>
    rw [biUnion_insert, c.union_right]
    rintro (h' | h')
    · exact h i (mem_insert _ _) h'
    · exact ih (fun j hj => h j (mem_insert_of_mem _ hj)) h'

/-- The extension of a contact to filters, formula (6.4) of the book. -/
def Linked (c : Contact A B) (a : Filter A) (b : Filter B) : Prop :=
  ∀ X ∈ a, ∀ Y ∈ b, c.con X Y

theorem Linked.swap {c : Contact A B} {a : Filter A} {b : Filter B} (h : c.Linked a b) :
    c.swap.Linked b a := fun Y hY X hX => h X hX Y hY

/-- If `a` and `b` are in contact, then `a` is in contact with some ultrafilter below `b`. -/
theorem Linked.exists_right {c : Contact A B} {a : Filter A} {b : Filter B} (h : c.Linked a b) :
    ∃ v : Ultrafilter B, ↑v ≤ b ∧ c.Linked a v := by
  let I := {p : Set A × Set B // p.1 ∈ a ∧ ¬ c.con p.1 p.2}
  let F : Filter B := ⨅ i : I, 𝓟 (i.1.2)ᶜ
  have hb := hasBasis_iInf_principal_finite (fun i : I => (i.1.2)ᶜ)
  have hne : (b ⊓ F).NeBot := by
    rw [inf_neBot_iff]
    intro Y hY Z hZ
    obtain ⟨t, ht, htZ⟩ := hb.mem_iff.1 hZ
    let X : Set A := ⋂ i ∈ t, i.1.1
    have hX : X ∈ a := (biInter_mem ht).2 fun i _ => i.2.1
    have hc := h X hX Y hY
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    refine c.not_con_biUnion ht X (fun i => i.1.2) (fun i hi hcon => i.2.2 (c.mono
      (iInter₂_subset i hi) Subset.rfl hcon)) (c.mono Subset.rfl ?_ hc)
    intro y hy
    by_contra hy'
    have : y ∈ Y ∩ Z := ⟨hy, htZ (by simpa using hy')⟩
    rw [hemp] at this
    exact this
  obtain ⟨v, hv⟩ := Ultrafilter.exists_le (b ⊓ F)
  refine ⟨v, hv.trans inf_le_left, fun X hX Y hY => ?_⟩
  by_contra hcon
  have h1 : Yᶜ ∈ F := mem_iInf_of_mem (⟨(X, Y), hX, hcon⟩ : I) (mem_principal_self _)
  exact Ultrafilter.compl_mem_iff_notMem.1 (hv (mem_inf_of_right h1)) hY

/-- Theorem 6.65 (2), p. 104: filters in contact lie above ultrafilters in contact. -/
theorem Linked.exists_ultrafilter {c : Contact A B} {a : Filter A} {b : Filter B}
    (h : c.Linked a b) :
    ∃ (u : Ultrafilter A) (v : Ultrafilter B), ↑u ≤ a ∧ ↑v ≤ b ∧ c.Linked u v := by
  obtain ⟨v, hv, h1⟩ := h.exists_right
  obtain ⟨u, hu, h2⟩ := h1.swap.exists_right
  exact ⟨u, v, hu, hv, h2.swap⟩

theorem linked_principal (c : Contact A B) {X : Set A} {Y : Set B} (h : c.con X Y) :
    c.Linked (𝓟 X) (𝓟 Y) := fun _ hX _ hY => c.mono hX hY h

/-- The join of the products of all pairs of ultrafilters in contact. -/
def inner (c : Contact A B) : Filter (A × B) :=
  ⨆ (p : Ultrafilter A × Ultrafilter B) (_ : c.Linked p.1 p.2),
    (p.1 : Filter A) ×ˢ (p.2 : Filter B)

theorem mem_inner {c : Contact A B} {R : Set (A × B)} :
    R ∈ c.inner ↔ ∀ (u : Ultrafilter A) (v : Ultrafilter B), c.Linked u v →
      R ∈ (u : Filter A) ×ˢ (v : Filter B) := by
  simp [inner, mem_iSup]

/-- The binary relation `R` lies above the contact. -/
def Majorizes (c : Contact A B) (R : Set (A × B)) : Prop :=
  ∀ X Y, c.con X Y → ∃ x ∈ X, ∃ y ∈ Y, (x, y) ∈ R

/-- The meet of all binary relations above the contact. -/
def outer (c : Contact A B) : Filter (A × B) := ⨅ (R : Set (A × B)) (_ : c.Majorizes R), 𝓟 R

/-- `G` is a finite union of rectangles. -/
def IsRectUnion (G : Set (A × B)) : Prop :=
  ∃ s : Set (Set A × Set B), s.Finite ∧ G = ⋃ i ∈ s, i.1 ×ˢ i.2

/-- Every member of the inner filter contains a finite union of rectangles above the contact. -/
theorem exists_rectUnion {c : Contact A B} {R : Set (A × B)} (hR : R ∈ c.inner) :
    ∃ G, IsRectUnion G ∧ G ⊆ R ∧ c.Majorizes G := by
  let I := {p : Set A × Set B // ¬ c.con p.1 p.2 ∨ p.1 ×ˢ p.2 ⊆ R}
  let F : Filter (A × B) := ⨅ i : I, 𝓟 (i.1.1 ×ˢ i.1.2)ᶜ
  have hb := hasBasis_iInf_principal_finite (fun i : I => (i.1.1 ×ˢ i.1.2)ᶜ)
  have hbot : F = ⊥ := by
    by_contra hne
    have : F.NeBot := ⟨hne⟩
    obtain ⟨w, hw⟩ := Ultrafilter.exists_le F
    have key : ∀ i : I, i.1.1 ∈ w.map Prod.fst → i.1.2 ∈ w.map Prod.snd → False := by
      intro i h1 h2
      have h3 : (i.1.1 ×ˢ i.1.2)ᶜ ∈ w := hw (mem_iInf_of_mem i (mem_principal_self _))
      exact Ultrafilter.compl_mem_iff_notMem.1 h3
        (inter_mem (f := (w : Filter (A × B))) (Ultrafilter.mem_map.1 h1) (Ultrafilter.mem_map.1 h2))
    have hl : c.Linked (w.map Prod.fst : Ultrafilter A) (w.map Prod.snd : Ultrafilter B) :=
      fun X hX Y hY => by
        by_contra hcon
        exact key ⟨(X, Y), Or.inl hcon⟩ hX hY
    obtain ⟨X, hX, Y, hY, hXY⟩ := mem_prod_iff.1 (mem_inner.1 hR _ _ hl)
    exact key ⟨(X, Y), Or.inr hXY⟩ hX hY
  have h0 : (∅ : Set (A × B)) ∈ F := by rw [hbot]; exact mem_bot
  obtain ⟨t, ht, htE⟩ := hb.mem_iff.1 h0
  refine ⟨⋃ i ∈ {p | p ∈ Subtype.val '' t ∧ p.1 ×ˢ p.2 ⊆ R}, i.1 ×ˢ i.2,
    ⟨_, (ht.image Subtype.val).subset (Set.sep_subset _ _), rfl⟩, ?_, ?_⟩
  · exact iUnion₂_subset fun i hi => hi.2
  · intro X Y hXY
    by_contra hno
    push Not at hno
    obtain ⟨u, v, hu, hv, huv⟩ := (c.linked_principal hXY).exists_ultrafilter
    have hne : ((u : Filter A) ×ˢ (v : Filter B)).NeBot := inferInstance
    obtain ⟨w, hw⟩ := Ultrafilter.exists_le ((u : Filter A) ×ˢ (v : Filter B))
    have hXw : X ×ˢ Y ∈ w := hw (prod_mem_prod (le_principal_iff.1 hu) (le_principal_iff.1 hv))
    have hcov : (⋃ i ∈ t, (i : I).1.1 ×ˢ i.1.2) ∈ w := by
      refine mem_of_superset univ_mem fun p _ => ?_
      by_contra hp
      exact htE (mem_iInter₂.2 fun i hi hi' => hp (mem_iUnion₂.2 ⟨i, hi, hi'⟩))
    obtain ⟨i, hi, hiw⟩ := (Ultrafilter.finite_biUnion_mem_iff ht).1 hcov
    have h1 : i.1.1 ∈ u := by
      by_contra h
      have := hw (prod_mem_prod (Ultrafilter.compl_mem_iff_notMem.2 h) univ_mem)
      obtain ⟨p, hp1, hp2⟩ := w.nonempty_of_mem (inter_mem this hiw)
      exact hp1.1 hp2.1
    have h2 : i.1.2 ∈ v := by
      by_contra h
      have := hw (prod_mem_prod univ_mem (Ultrafilter.compl_mem_iff_notMem.2 h))
      obtain ⟨p, hp1, hp2⟩ := w.nonempty_of_mem (inter_mem this hiw)
      exact hp1.2 hp2.2
    rcases i.2 with h3 | h3
    · exact h3 (huv _ h1 _ h2)
    · obtain ⟨p, hp1, hp2⟩ := w.nonempty_of_mem (inter_mem hXw hiw)
      refine hno p.1 hp1.1 p.2 hp1.2 (mem_iUnion₂.2 ⟨i.1, ⟨⟨i, hi, rfl⟩, h3⟩, hp2⟩)

/-- The outer filter is below the inner one (Theorem 8.19, p. 134). -/
theorem outer_le_inner (c : Contact A B) : c.outer ≤ c.inner := by
  intro R hR
  obtain ⟨G, _, hG, hm⟩ := exists_rectUnion hR
  exact mem_of_superset (mem_iInf_of_mem G (mem_iInf_of_mem hm (mem_principal_self _))) hG

/-- A finite union of rectangles above the contact belongs to the inner filter. -/
theorem rectUnion_mem_inner {c : Contact A B} {G : Set (A × B)} (hG : IsRectUnion G)
    (hm : c.Majorizes G) : G ∈ c.inner := by
  rw [mem_inner]
  intro u v huv
  by_contra hno
  obtain ⟨s, hs, rfl⟩ := hG
  have h1 : ∀ i ∈ s, ¬ (i.1 ∈ u ∧ i.2 ∈ v) := fun i hi h =>
    hno (mem_of_superset (prod_mem_prod h.1 h.2)
      (subset_biUnion_of_mem (u := fun i : Set A × Set B => i.1 ×ˢ i.2) hi))
  have h2 : (⋂ i ∈ s, (i.1 ×ˢ i.2)ᶜ) ∈ (u : Filter A) ×ˢ (v : Filter B) := by
    refine (biInter_mem hs).2 fun i hi => ?_
    by_cases h : i.1 ∈ u
    · have h' : i.2 ∉ v := fun h' => h1 i hi ⟨h, h'⟩
      exact mem_of_superset (prod_mem_prod univ_mem (Ultrafilter.compl_mem_iff_notMem.2 h'))
        fun p hp hp' => hp.2 hp'.2
    · exact mem_of_superset (prod_mem_prod (Ultrafilter.compl_mem_iff_notMem.2 h) univ_mem)
        fun p hp hp' => hp.1 hp'.1
  obtain ⟨X, hX, Y, hY, hXY⟩ := mem_prod_iff.1 h2
  obtain ⟨x, hx, y, hy, hxy⟩ := hm X Y (huv X hX Y hY)
  obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.1 hxy
  exact mem_iInter₂.1 (hXY (mk_mem_prod hx hy)) i hi hi'

theorem inner_eq_outer_iff_majorizes (c : Contact A B) :
    c.inner = c.outer ↔ ∀ R, c.Majorizes R → R ∈ c.inner := by
  constructor
  · intro h R hR
    rw [h]
    exact mem_iInf_of_mem R (mem_iInf_of_mem hR (mem_principal_self _))
  · intro h
    exact le_antisymm (le_iInf₂ fun R hR => le_principal_iff.2 (h R hR)) c.outer_le_inner

/-- The criterion with finite unions of rectangles, for contacts. -/
theorem inner_eq_outer_iff_rect (c : Contact A B) :
    c.inner = c.outer ↔
      ∀ R, c.Majorizes R → ∃ G, IsRectUnion G ∧ G ⊆ R ∧ c.Majorizes G := by
  rw [inner_eq_outer_iff_majorizes]
  constructor
  · exact fun h R hR => exists_rectUnion (h R hR)
  · intro h R hR
    obtain ⟨G, h1, h2, h3⟩ := h R hR
    exact mem_of_superset (rectUnion_mem_inner h1 h3) h2

/-- Every relation that meets the inner filter contains a rectangle `X × Y` with `X`, `Y` in
contact. -/
def Dense (c : Contact A B) : Prop :=
  ∀ S : Set (A × B), Sᶜ ∉ c.inner → ∃ X Y, X ×ˢ Y ⊆ S ∧ c.con X Y

theorem inner_eq_outer_iff_dense (c : Contact A B) : c.inner = c.outer ↔ c.Dense := by
  rw [inner_eq_outer_iff_majorizes]
  constructor
  · intro h S hS
    by_contra hno
    push Not at hno
    refine hS (h _ fun X Y hXY => ?_)
    by_contra hno'
    push Not at hno'
    exact hno X Y (fun p hp => by simpa using hno' p.1 hp.1 p.2 hp.2) hXY
  · intro h R hR
    by_contra hno
    obtain ⟨X, Y, hXY, hc⟩ := h Rᶜ (by rwa [compl_compl])
    obtain ⟨x, hx, y, hy, hxy⟩ := hR X Y hc
    exact hXY (mk_mem_prod hx hy) hxy

theorem Dense.swap {c : Contact A B} (h : c.Dense) : c.swap.Dense := by
  intro S hS
  rw [mem_inner] at hS
  push Not at hS
  obtain ⟨v, u, hvu, hS⟩ := hS
  obtain ⟨X, Y, hXY, hc⟩ := h (Prod.swap ⁻¹' S) (by
    rw [mem_inner]
    push Not
    refine ⟨u, v, hvu.swap, fun hmem => hS ?_⟩
    rw [prod_comm]
    exact hmem)
  exact ⟨Y, X, fun p hp => hXY (mk_mem_prod hp.2 hp.1), hc⟩


/-! ### From rectangles to points -/

/-- The ladder lemma. Let `h` and `g` take values in the same linear order. If all final segments of
`h` are in contact with `Y`, and no initial segment of `g` is in contact with `X`, then the relation
`g y ≤ h x` meets the inner filter but contains no rectangle in contact. -/
theorem Dense.no_ladder {c : Contact A B} (hD : c.Dense) {θ : Type*} [LinearOrder θ] [Nonempty θ]
    {X : Set A} {Y : Set B} (h : A → θ) (g : B → θ) (hX : ∀ i, c.con (X ∩ h ⁻¹' Ici i) Y)
    (hY : ∀ i, ¬ c.con X (Y ∩ g ⁻¹' Iic i)) : False := by
  have hdir : Directed (· ≥ ·) fun i => X ∩ h ⁻¹' Ici i := by
    intro i j
    exact ⟨max i j, inter_subset_inter_right _ (preimage_mono (Ici_subset_Ici.2 (le_max_left _ _))),
      inter_subset_inter_right _ (preimage_mono (Ici_subset_Ici.2 (le_max_right _ _)))⟩
  have hb := hasBasis_iInf_principal hdir
  have hl : c.Linked (⨅ i, 𝓟 (X ∩ h ⁻¹' Ici i)) (𝓟 Y) := by
    intro X' hX' Y' hY'
    obtain ⟨i, _, hi⟩ := hb.mem_iff.1 hX'
    exact c.mono hi hY' (hX i)
  obtain ⟨u, v, hu, hv, huv⟩ := hl.exists_ultrafilter
  obtain ⟨X', Y', hsub, hc⟩ := hD {p | p.1 ∈ X ∧ p.2 ∈ Y ∧ g p.2 ≤ h p.1} (by
    intro hmem
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 (mem_inner.1 hmem u v huv)
    obtain ⟨y, hyV, hyY⟩ := v.nonempty_of_mem (inter_mem hV (le_principal_iff.1 hv))
    have h1 : X ∩ h ⁻¹' Ici (g y) ∈ u := hu (mem_iInf_of_mem (g y) (mem_principal_self _))
    obtain ⟨x, hxU, hxX, hx⟩ := u.nonempty_of_mem (inter_mem hU h1)
    exact hUV (mk_mem_prod hxU hyV) ⟨hxX, hyY, hx⟩)
  obtain ⟨x, hx⟩ := c.nonempty_left hc
  obtain ⟨y, hy⟩ := c.nonempty_right hc
  exact hY (h x) (c.mono (fun x' hx' => (hsub (mk_mem_prod hx' hy)).1)
    (fun y' hy' => ⟨(hsub (mk_mem_prod hx hy')).2.1, (hsub (mk_mem_prod hx hy')).2.2⟩) hc)

end Contact

namespace Contact

variable {A B : Type u} {c : Contact A B} {X X' : Set A} {Y Y' : Set B} {κ : Cardinal.{u}}

/-- `Y` is covered by `κ` many sets that are not in contact with `X`. -/
def Covers (c : Contact A B) (X : Set A) (Y : Set B) (κ : Cardinal.{u}) : Prop :=
  ∃ (ι : Type u) (N : ι → Set B), #ι = κ ∧ Y ⊆ ⋃ i, N i ∧ ∀ i, ¬ c.con X (N i)

/-- `κ` is the least covering number of `(X, Y)`, and no smaller rectangle in contact has a smaller
one. -/
structure Good (c : Contact A B) (X : Set A) (Y : Set B) (κ : Cardinal.{u}) : Prop where
  covers : c.Covers X Y κ
  min : ∀ X' ⊆ X, ∀ Y' ⊆ Y, c.con X' Y' → ∀ κ' < κ, ¬ c.Covers X' Y' κ'

theorem Covers.mono (h : c.Covers X Y κ) (hX : X' ⊆ X) (hY : Y' ⊆ Y) : c.Covers X' Y' κ := by
  obtain ⟨ι, N, h1, h2, h3⟩ := h
  exact ⟨ι, N, h1, hY.trans h2, fun i hi => h3 i (c.mono hX Subset.rfl hi)⟩

theorem Good.mono (h : c.Good X Y κ) (hX : X' ⊆ X) (hY : Y' ⊆ Y) : c.Good X' Y' κ :=
  ⟨h.covers.mono hX hY, fun X'' h1 Y'' h2 => h.min X'' (h1.trans hX) Y'' (h2.trans hY)⟩

/-- Some rectangle in contact has a hereditarily least covering number. -/
theorem exists_good (h : c.con X Y) (hs : ∀ y ∈ Y, ¬ c.con X {y}) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, ∃ κ ≤ #B, c.con X' Y' ∧ c.Good X' Y' κ := by
  let K : Set Cardinal.{u} := {κ | ∃ X' ⊆ X, ∃ Y' ⊆ Y, c.con X' Y' ∧ c.Covers X' Y' κ}
  have hK : #Y ∈ K := ⟨X, Subset.rfl, Y, Subset.rfl, h, Y, fun y => {y.1}, rfl,
    fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, rfl⟩, fun y => hs y.1 y.2⟩
  obtain ⟨X', hX, Y', hY, hc, hcov⟩ := csInf_mem ⟨_, hK⟩
  refine ⟨X', hX, Y', hY, sInf K, (csInf_le' hK).trans (mk_set_le Y), hc, hcov, ?_⟩
  intro X'' h1 Y'' h2 hc' κ' hκ' hcov'
  exact notMem_of_lt_csInf' hκ' ⟨X'', h1.trans hX, Y'', h2.trans hY, hc', hcov'⟩

/-- `Y` is a union of an increasing `κ`-sequence of sets that are not in contact with `X`. -/
theorem Good.exists_fun (h : c.Good X Y κ) (hc : c.con X Y) :
    ∃ g : B → κ.ord.ToType, ∀ i, ¬ c.con X (Y ∩ g ⁻¹' Iic i) := by
  classical
  obtain ⟨ι, N, h1, h2, h3⟩ := h.covers
  obtain ⟨y₀, hy₀⟩ := c.nonempty_right hc
  obtain ⟨i₀, _⟩ := mem_iUnion.1 (h2 hy₀)
  obtain ⟨e⟩ : Nonempty (ι ≃ κ.ord.ToType) := Cardinal.eq.1 (by rw [h1, mk_ord_toType])
  have h2' : ∀ y, ∃ i, y ∈ Y → y ∈ N i := fun y => by
    by_cases hy : y ∈ Y
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (h2 hy)
      exact ⟨i, fun _ => hi⟩
    · exact ⟨i₀, fun h => absurd h hy⟩
  choose f hf using h2'
  have hfib : ∀ i, ¬ c.con X (Y ∩ (fun y => e (f y)) ⁻¹' {i}) := fun i hi =>
    h3 (e.symm i) (c.mono Subset.rfl (by
      rintro y ⟨hy, hy'⟩
      have : f y = e.symm i := by rw [← (show e (f y) = i from hy'), e.symm_apply_apply]
      exact this ▸ hf y hy) hi)
  refine ⟨fun y => e (f y), fun i hi => ?_⟩
  have hsplit : Y ∩ (fun y => e (f y)) ⁻¹' Iic i =
      (Y ∩ (fun y => e (f y)) ⁻¹' Iio i) ∪ (Y ∩ (fun y => e (f y)) ⁻¹' {i}) := by
    rw [← inter_union_distrib_left, ← preimage_union, Iio_union_right]
  rw [hsplit, c.union_right] at hi
  refine hi.elim (fun hlt => ?_) (hfib i)
  refine h.min X Subset.rfl _ inter_subset_left hlt (#(Iio i)) (by simpa using mk_Iio_lt i)
    ⟨Iio i, fun j => Y ∩ (fun y => e (f y)) ⁻¹' {j.1}, rfl, ?_, fun j => hfib j.1⟩
  rintro y ⟨hy, hy'⟩
  exact mem_iUnion.2 ⟨⟨_, hy'⟩, hy, rfl⟩

theorem Good.aleph0_le (h : c.Good X Y κ) (hc : c.con X Y) : ℵ₀ ≤ κ := by
  by_contra hlt
  obtain ⟨ι, N, h1, h2, h3⟩ := h.covers
  have : Finite ι := by rw [← lt_aleph0_iff_finite, h1]; exact not_le.1 hlt
  refine c.not_con_biUnion (finite_univ (α := ι)) X N (fun i _ => h3 i) (c.mono Subset.rfl ?_ hc)
  simpa using h2

theorem con_Ioi {θ : Type*} [LinearOrder θ] {g : B → θ} (hc : c.con X Y)
    (hg : ∀ i, ¬ c.con X (Y ∩ g ⁻¹' Iic i)) (i : θ) : c.con X (Y ∩ g ⁻¹' Ioi i) := by
  have : Y = (Y ∩ g ⁻¹' Iic i) ∪ (Y ∩ g ⁻¹' Ioi i) := by
    rw [← inter_union_distrib_left, ← preimage_union, Iic_union_Ioi, preimage_univ, inter_univ]
  rw [this, c.union_right] at hc
  exact hc.resolve_left (hg i)

theorem Good.isRegular (h : c.Good X Y κ) (hc : c.con X Y) : κ.IsRegular := by
  refine ⟨h.aleph0_le hc, ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨g, hg⟩ := h.exists_fun hc
  obtain ⟨s, hs, hs'⟩ := Order.exists_cof_eq κ.ord.ToType
  have hcof : κ.ord.cof = Order.cof κ.ord.ToType := by
    conv_lhs => rw [← Ordinal.type_toType κ.ord, Ordinal.cof_type]
  refine h.min X Subset.rfl Y Subset.rfl hc _ hlt ⟨s, fun i => Y ∩ g ⁻¹' Iic i.1, ?_, ?_, ?_⟩
  · rw [hs', hcof]
  · intro y hy
    obtain ⟨j, hj, hle⟩ := hs (g y)
    exact mem_iUnion.2 ⟨⟨j, hj⟩, hy, hle⟩
  · exact fun i => hg i.1

/-- The two covering numbers can't be `κA < κB` with `κB` a successor. An Ulam matrix gives `κA` many
disjoint parts of `Y` in contact with `X`, and the ladder lemma applies. -/
theorem Dense.false_of_lt (hD : c.Dense) (hc : c.con X Y) {κA κB : Cardinal.{u}}
    (gA : c.swap.Good Y X κA) (gB : c.Good X Y κB) (hlt : κA < κB)
    (hs : ∃ μ, κB = Order.succ μ) : False := by
  classical
  obtain ⟨μ, rfl⟩ := hs
  obtain ⟨h, hh⟩ := gA.exists_fun hc
  obtain ⟨g, hg⟩ := gB.exists_fun hc
  have hA : ℵ₀ ≤ κA := gA.aleph0_le hc
  have hμ : ℵ₀ ≤ μ := hA.trans (Order.lt_succ_iff.1 hlt)
  have e : ∀ j : (Order.succ μ).ord.ToType, Nonempty (Iio j ↪ μ.out) := fun j => by
    have h1 : #(Iio j) < Order.succ μ := by simpa using mk_Iio_lt j
    rw [← Cardinal.le_def, mk_out]
    exact Order.lt_succ_iff.1 h1
  let e' := fun j => (e j).some
  let U : μ.out → (Order.succ μ).ord.ToType → Set B :=
    fun ζ i => {y | y ∈ Y ∧ ∃ hi : i < g y, e' (g y) ⟨i, hi⟩ = ζ}
  have hU : ∀ i, ∃ ζ, c.con X (U ζ i) := by
    intro i
    by_contra hno
    push Not at hno
    refine gB.min X Subset.rfl _ inter_subset_left (con_Ioi hc hg i) μ (Order.lt_succ μ)
      ⟨μ.out, fun ζ => U ζ i, mk_out μ, ?_, hno⟩
    rintro y ⟨hy, hy'⟩
    exact mem_iUnion.2 ⟨_, hy, hy', rfl⟩
  choose z hz using hU
  obtain ⟨ζ, hζ⟩ := infinite_pigeonhole_card z (Order.succ μ) (by rw [mk_ord_toType])
    (hμ.trans (Order.le_succ μ))
    (by rw [(isRegular_succ hμ).cof_ord, mk_out]; exact Order.lt_succ μ)
  have : Nonempty (κA.ord.ToType ↪ z ⁻¹' {ζ}) := by
    rw [← Cardinal.le_def, mk_ord_toType]
    exact hlt.le.trans hζ
  obtain ⟨k⟩ := this
  obtain ⟨x₀, _⟩ := c.nonempty_left hc
  let g' : B → κA.ord.ToType := fun y => if H : ∃ i, y ∈ U ζ (k i).1 then H.choose else h x₀
  have hg' : ∀ i, ∀ y ∈ U ζ (k i).1, g' y = i := by
    intro i y hy
    have H : ∃ i, y ∈ U ζ (k i).1 := ⟨i, hy⟩
    have h1 : g' y = H.choose := dif_pos H
    obtain ⟨_, h2, h3⟩ := H.choose_spec
    obtain ⟨_, h4, h5⟩ := hy
    have h6 := (e' (g y)).injective (h3.trans h5.symm)
    rw [h1]
    exact k.injective (Subtype.ext (Subtype.mk.inj h6))
  have : Nonempty κA.ord.ToType := ⟨h x₀⟩
  refine hD.swap.no_ladder (X := Y) (Y := X) g' h (fun i => ?_) hh
  refine c.mono Subset.rfl ?_ (hz (k i).1)
  rw [show z (k i).1 = ζ from (k i).2]
  exact fun y hy => ⟨hy.1, (hg' i y hy).ge⟩

/-- No weakly inaccessible cardinal is at most `m`: every uncountable regular cardinal up to `m` is a
successor. -/
def NoWeaklyInaccessible (m : Cardinal.{u}) : Prop :=
  ∀ κ ≤ m, ℵ₀ < κ → κ.IsRegular → ∃ μ, κ = Order.succ μ

theorem NoWeaklyInaccessible.mono {m m' : Cardinal.{u}} (h : NoWeaklyInaccessible m) (hm : m' ≤ m) :
    NoWeaklyInaccessible m' := fun κ hκ => h κ (hκ.trans hm)

/-- If every relation that meets the inner filter contains a rectangle in contact, then every
rectangle in contact has a side point that is in contact with the other side. -/
theorem Dense.exists_point (hD : c.Dense) (hA : NoWeaklyInaccessible #A)
    (hB : NoWeaklyInaccessible #B) (hc : c.con X Y) :
    (∃ x ∈ X, c.con {x} Y) ∨ ∃ y ∈ Y, c.con X {y} := by
  by_contra hno
  push Not at hno
  obtain ⟨X₁, hX₁, Y₁, hY₁, κB, hκB, hc₁, gB⟩ := exists_good hc hno.2
  obtain ⟨Y₂, hY₂, X₂, hX₂, κA, hκA, hc₂, gA⟩ := exists_good (c := c.swap) (X := Y₁) (Y := X₁) hc₁
    (fun x hx h => hno.1 x (hX₁ hx) (c.mono Subset.rfl hY₁ h))
  have gB' := gB.mono hX₂ hY₂
  rcases lt_trichotomy κA κB with hlt | heq | hlt
  · exact hD.false_of_lt hc₂ gA gB' hlt
      (hB κB hκB ((gA.aleph0_le hc₂).trans_lt hlt) (gB'.isRegular hc₂))
  · subst heq
    obtain ⟨h, hh⟩ := gA.exists_fun hc₂
    obtain ⟨g, hg⟩ := gB'.exists_fun hc₂
    obtain ⟨x₀, _⟩ := c.nonempty_left hc₂
    have : Nonempty κA.ord.ToType := ⟨h x₀⟩
    exact hD.no_ladder h g (fun i => c.mono (inter_subset_inter_right _ (preimage_mono
      Ioi_subset_Ici_self)) Subset.rfl (con_Ioi (c := c.swap) hc₂ hh i)) hg
  · exact hD.swap.false_of_lt hc₂ gB' gA hlt
      (hA κA hκA ((gB'.aleph0_le hc₂).trans_lt hlt) (gA.isRegular hc₂))

end Contact


/-! ## Funcoids and reloids as in the book -/

/-- A funcoid from `A` to `B` (Definition 6.1): `fwd` is `⟨f⟩` and `bwd` is `⟨f⁻¹⟩`. -/
structure Funcoid (A : Type u) (B : Type v) where
  fwd : Filter A → Filter B
  bwd : Filter B → Filter A
  adj : ∀ X Y, Y ⊓ fwd X ≠ ⊥ ↔ X ⊓ bwd Y ≠ ⊥

theorem inf_ne_bot_iff_forall {α : Type*} {F G : Filter α} :
    F ⊓ G ≠ ⊥ ↔ ∀ T ∈ F, 𝓟 T ⊓ G ≠ ⊥ := by
  constructor
  · intro h T hT h'
    exact h (le_bot_iff.1 (h' ▸ inf_le_inf_right G (le_principal_iff.2 hT)))
  · intro h h'
    obtain ⟨T, hT, V, hV, hTV⟩ := inf_eq_bot_iff.1 h'
    exact h T hT (inf_eq_bot_iff.2 ⟨T, mem_principal_self T, V, hV, hTV⟩)

theorem mem_biSup {α ι : Type*} {s : Set ι} {F : ι → Filter α} {R : Set α} :
    R ∈ ⨆ p ∈ s, F p ↔ ∀ p ∈ s, R ∈ F p := by
  simp only [mem_iSup]

theorem compl_mem_iff_inf_principal {α : Type*} {F : Filter α} {T : Set α} :
    Tᶜ ∈ F ↔ 𝓟 T ⊓ F = ⊥ := by
  rw [inf_comm, inf_principal_eq_bot]

theorem eq_of_inf_ne_bot_iff {α : Type*} {F G : Filter α}
    (h : ∀ Y : Filter α, Y ⊓ F ≠ ⊥ ↔ Y ⊓ G ≠ ⊥) : F = G := by
  ext V
  rw [← compl_compl V, compl_mem_iff_inf_principal, compl_mem_iff_inf_principal]
  exact not_iff_not.1 (h _)

namespace Funcoid

/-- The relation `X [f] Y` between filters (Definition 6.8). -/
def Rel (f : Funcoid A B) (X : Filter A) (Y : Filter B) : Prop := Y ⊓ f.fwd X ≠ ⊥

/-- `[f]` is determined by its values on sets (Theorem 6.25 (2)). -/
theorem rel_iff (f : Funcoid A B) {X : Filter A} {Y : Filter B} :
    f.Rel X Y ↔ ∀ S ∈ X, ∀ T ∈ Y, f.Rel (𝓟 S) (𝓟 T) := by
  have h1 : f.Rel X Y ↔ ∀ T ∈ Y, f.Rel X (𝓟 T) := inf_ne_bot_iff_forall
  have h2 : ∀ Y', f.Rel X Y' ↔ ∀ S ∈ X, f.Rel (𝓟 S) Y' := fun Y' => by
    unfold Rel
    rw [f.adj, inf_ne_bot_iff_forall]
    exact forall₂_congr fun S _ => (f.adj _ _).symm
  rw [h1]
  constructor
  · exact fun h S hS T hT => (h2 _).1 (h T hT) S hS
  · exact fun h T hT => (h2 _).2 fun S hS => h S hS T hT

theorem ext_rel {f g : Funcoid A B} (h : ∀ X Y, f.Rel X Y ↔ g.Rel X Y) : f = g := by
  have h1 : f.fwd = g.fwd := funext fun X => eq_of_inf_ne_bot_iff fun Y => h X Y
  have h2 : f.bwd = g.bwd := funext fun Y => eq_of_inf_ne_bot_iff fun X =>
    (f.adj X Y).symm.trans ((h X Y).trans (g.adj X Y))
  cases f; cases g; simp_all

/-- The order on funcoids (Definition 6.33). -/
instance : PartialOrder (Funcoid A B) where
  le f g := ∀ X Y, f.Rel X Y → g.Rel X Y
  le_refl _ _ _ h := h
  le_trans _ _ _ h1 h2 X Y h := h2 X Y (h1 X Y h)
  le_antisymm _ _ h1 h2 := ext_rel fun X Y => ⟨h1 X Y, h2 X Y⟩

theorem le_def {f g : Funcoid A B} : f ≤ g ↔ ∀ X Y, f.Rel X Y → g.Rel X Y := Iff.rfl

theorem le_iff {f g : Funcoid A B} :
    f ≤ g ↔ ∀ S T, f.Rel (𝓟 S) (𝓟 T) → g.Rel (𝓟 S) (𝓟 T) :=
  ⟨fun h _ _ => h _ _, fun h _ _ hXY => g.rel_iff.2 fun S hS T hT =>
    h S T (f.rel_iff.1 hXY S hS T hT)⟩

theorem inf_iInf_image_ne_bot {α β : Type*} (F : α → β → Prop) (X : Filter α) (Y : Filter β) :
    Y ⊓ (⨅ S ∈ X, 𝓟 {y | ∃ x ∈ S, F x y}) ≠ ⊥ ↔ ∀ S ∈ X, ∀ T ∈ Y, ∃ x ∈ S, ∃ y ∈ T, F x y := by
  have hm : Monotone fun S : Set α => {y | ∃ x ∈ S, F x y} :=
    fun S S' h y ⟨x, hx, hxy⟩ => ⟨x, h hx, hxy⟩
  have hmem : ∀ V, V ∈ (⨅ S ∈ X, 𝓟 {y | ∃ x ∈ S, F x y}) ↔ ∃ S ∈ X, {y | ∃ x ∈ S, F x y} ⊆ V :=
    fun V => mem_lift'_sets hm
  constructor
  · intro h S hS T hT
    by_contra hno
    push Not at hno
    refine h (inf_eq_bot_iff.2 ⟨T, hT, _, (hmem _).2 ⟨S, hS, Subset.rfl⟩, ?_⟩)
    rw [eq_empty_iff_forall_notMem]
    rintro y ⟨hy, x, hx, hxy⟩
    exact hno x hx y hy hxy
  · intro h h'
    obtain ⟨T, hT, V, hV, hTV⟩ := inf_eq_bot_iff.1 h'
    obtain ⟨S, hS, hSV⟩ := (hmem V).1 hV
    obtain ⟨x, hx, y, hy, hxy⟩ := h S hS T hT
    exact (hTV ▸ (⟨hy, hSV ⟨x, hx, hxy⟩⟩ : y ∈ T ∩ V) : y ∈ (∅ : Set β))

/-- The principal funcoid of a binary relation (Definition 6.29). -/
def ofRel (F : Set (A × B)) : Funcoid A B where
  fwd X := ⨅ S ∈ X, 𝓟 {y | ∃ x ∈ S, (x, y) ∈ F}
  bwd Y := ⨅ T ∈ Y, 𝓟 {x | ∃ y ∈ T, (x, y) ∈ F}
  adj X Y := by
    rw [inf_iInf_image_ne_bot (fun x y => (x, y) ∈ F),
      inf_iInf_image_ne_bot (fun y x => (x, y) ∈ F)]
    constructor
    · intro h T hT S hS
      obtain ⟨x, hx, y, hy, hxy⟩ := h S hS T hT
      exact ⟨y, hy, x, hx, hxy⟩
    · intro h S hS T hT
      obtain ⟨y, hy, x, hx, hxy⟩ := h T hT S hS
      exact ⟨x, hx, y, hy, hxy⟩

theorem ofRel_rel {F : Set (A × B)} {X : Filter A} {Y : Filter B} :
    (ofRel F).Rel X Y ↔ ∀ S ∈ X, ∀ T ∈ Y, ∃ x ∈ S, ∃ y ∈ T, (x, y) ∈ F :=
  inf_iInf_image_ne_bot (fun x y => (x, y) ∈ F) X Y

theorem ofRel_rel_principal {F : Set (A × B)} {S : Set A} {T : Set B} :
    (ofRel F).Rel (𝓟 S) (𝓟 T) ↔ ∃ x ∈ S, ∃ y ∈ T, (x, y) ∈ F := by
  rw [ofRel_rel]
  constructor
  · exact fun h => h S (mem_principal_self S) T (mem_principal_self T)
  · rintro ⟨x, hx, y, hy, hxy⟩ S' hS T' hT
    exact ⟨x, hS hx, y, hT hy, hxy⟩

open Classical in
/-- The funcoidal product `a ×FCD b` (Definition 6.71 and Proposition 6.72). -/
noncomputable def prod (a : Filter A) (b : Filter B) : Funcoid A B where
  fwd X := if X ⊓ a = ⊥ then ⊥ else b
  bwd Y := if Y ⊓ b = ⊥ then ⊥ else a
  adj X Y := by
    by_cases h1 : X ⊓ a = ⊥ <;> by_cases h2 : Y ⊓ b = ⊥ <;> simp [h1, h2]

theorem prod_rel {a : Filter A} {b : Filter B} {X : Filter A} {Y : Filter B} :
    (prod a b).Rel X Y ↔ X ⊓ a ≠ ⊥ ∧ Y ⊓ b ≠ ⊥ := by
  unfold Rel prod
  by_cases h1 : X ⊓ a = ⊥ <;> simp [h1]

/-- The outward reloid `(RLD)_out f`: the meet of all binary relations above `f` (Section 8.2). -/
def rldOut (f : Funcoid A B) : Filter (A × B) := ⨅ (F : Set (A × B)) (_ : f ≤ ofRel F), 𝓟 F

theorem rldOut_le {f : Funcoid A B} {F : Set (A × B)} (h : f ≤ ofRel F) : f.rldOut ≤ 𝓟 F :=
  fun _ hR => mem_iInf_of_mem F (mem_iInf_of_mem h hR)

/-- The inward reloid `(RLD)_in f`: the join of all `a ×RLD b` with `a ×FCD b ⊑ f` (Section 8.2). -/
def rldIn (f : Funcoid A B) : Filter (A × B) :=
  ⨆ (a : Filter A) (b : Filter B) (_ : prod a b ≤ f), a ×ˢ b

/-- The funcoid `(FCD) g` of a reloid, by the formula of Proposition 8.13. -/
def fcd (g : Filter (A × B)) : Funcoid A B where
  fwd X := map Prod.snd (comap Prod.fst X ⊓ g)
  bwd Y := map Prod.fst (comap Prod.snd Y ⊓ g)
  adj X Y := by
    have h1 : Y ⊓ map Prod.snd (comap Prod.fst X ⊓ g) =
        map Prod.snd (comap Prod.snd Y ⊓ (comap Prod.fst X ⊓ g)) := by
      rw [inf_comm, ← Filter.push_pull, inf_comm]
    have h2 : X ⊓ map Prod.fst (comap Prod.snd Y ⊓ g) =
        map Prod.fst (comap Prod.fst X ⊓ (comap Prod.snd Y ⊓ g)) := by
      rw [inf_comm, ← Filter.push_pull, inf_comm]
    rw [h1, h2, Ne, Ne, map_eq_bot_iff, map_eq_bot_iff, inf_left_comm]

/-- Theorem 8.2, p. 131. -/
theorem fcd_rel {g : Filter (A × B)} {X : Filter A} {Y : Filter B} :
    (fcd g).Rel X Y ↔ (X ×ˢ Y) ⊓ g ≠ ⊥ := by
  have h1 : Y ⊓ map Prod.snd (comap Prod.fst X ⊓ g) =
      map Prod.snd (comap Prod.snd Y ⊓ (comap Prod.fst X ⊓ g)) := by
    rw [inf_comm, ← Filter.push_pull, inf_comm]
  unfold Rel fcd
  rw [h1, Ne, Ne, map_eq_bot_iff, ← inf_assoc, inf_comm (comap Prod.snd Y), prod_eq_inf]

/-- The book's definition of `(FCD) g`, p. 131. -/
theorem fcd_rel_iff_forall {g : Filter (A × B)} {X : Filter A} {Y : Filter B} :
    (fcd g).Rel X Y ↔ ∀ F ∈ g, (ofRel F).Rel X Y := by
  rw [fcd_rel, inf_comm, inf_ne_bot_iff_forall]
  refine forall₂_congr fun F _ => ?_
  rw [ofRel_rel, inf_comm, inf_ne_bot_iff_forall]
  constructor
  · intro h S hS T hT
    have := h _ (prod_mem_prod hS hT)
    rw [Ne, inf_principal, principal_eq_bot_iff, ← Ne, ← nonempty_iff_ne_empty] at this
    obtain ⟨p, hp, hpF⟩ := this
    exact ⟨p.1, hp.1, p.2, hp.2, hpF⟩
  · intro h R hR
    obtain ⟨S, hS, T, hT, hST⟩ := mem_prod_iff.1 hR
    obtain ⟨x, hx, y, hy, hxy⟩ := h S hS T hT
    rw [Ne, inf_principal, principal_eq_bot_iff, ← Ne, ← nonempty_iff_ne_empty]
    exact ⟨_, hST (mk_mem_prod hx hy), hxy⟩

/-- `(FCD) g` is the meet of the principal funcoids of the members of `g` (Theorem 8.3). -/
theorem fcd_isGLB (g : Filter (A × B)) : IsGLB (ofRel '' {F | F ∈ g}) (fcd g) := by
  constructor
  · rintro _ ⟨F, hF, rfl⟩ X Y h
    exact fcd_rel_iff_forall.1 h F hF
  · intro h hh X Y hXY
    exact fcd_rel_iff_forall.2 fun F hF => hh ⟨F, hF, rfl⟩ X Y hXY

/-- Funcoidal reloids (Definition 8.42). -/
def IsFuncoidal (g : Filter (A × B)) : Prop :=
  ∀ (X : Filter A) (Y : Filter B), (X ×ˢ Y) ⊓ g ≠ ⊥ →
    ∃ (X' : Filter A) (Y' : Filter B), X' ≠ ⊥ ∧ Y' ≠ ⊥ ∧ X' ≤ X ∧ Y' ≤ Y ∧ X' ×ˢ Y' ≤ g

/-- Complete reloids: joins of products `{x} ×RLD b` with `b` an ultrafilter (Definition 7.44). -/
def IsComplete (g : Filter (A × B)) : Prop :=
  ∃ s : Set (A × Ultrafilter B), g = ⨆ p ∈ s, 𝓟 {p.1} ×ˢ (p.2 : Filter B)

/-- Co-complete reloids: joins of products `a ×RLD {y}` with `a` an ultrafilter (Definition 7.45). -/
def IsCoComplete (g : Filter (A × B)) : Prop :=
  ∃ s : Set (Ultrafilter A × B), g = ⨆ p ∈ s, (p.1 : Filter A) ×ˢ 𝓟 {p.2}

/-! ### The contact of a funcoid -/

/-- The contact of a funcoid. -/
def contact (f : Funcoid A B) : Contact A B where
  con S T := f.Rel (𝓟 S) (𝓟 T)
  empty_left Y := by
    unfold Rel; rw [f.adj]; simp
  empty_right X := by
    unfold Rel; simp
  union_left X X' Y := by
    unfold Rel
    rw [f.adj, f.adj, f.adj, ← sup_principal, inf_sup_right, Ne, sup_eq_bot_iff, not_and_or]
  union_right X Y Y' := by
    unfold Rel
    rw [← sup_principal, inf_sup_right, Ne, sup_eq_bot_iff, not_and_or]

theorem contact_linked {f : Funcoid A B} {X : Filter A} {Y : Filter B} :
    f.contact.Linked X Y ↔ f.Rel X Y := f.rel_iff.symm

theorem contact_majorizes {f : Funcoid A B} {F : Set (A × B)} :
    f.contact.Majorizes F ↔ f ≤ ofRel F := by
  rw [le_iff]
  exact forall₂_congr fun _ _ => by rw [ofRel_rel_principal]; rfl

theorem rldOut_eq (f : Funcoid A B) : f.rldOut = f.contact.outer := by
  simp only [rldOut, Contact.outer, contact_majorizes]

theorem prod_le_iff {f : Funcoid A B} {u : Ultrafilter A} {v : Ultrafilter B} :
    prod (u : Filter A) (v : Filter B) ≤ f ↔ f.Rel u v := by
  constructor
  · intro h
    exact h _ _ (prod_rel.2 ⟨by simp [u.neBot.ne], by simp [v.neBot.ne]⟩)
  · intro h X Y hXY
    obtain ⟨h1, h2⟩ := prod_rel.1 hXY
    have h3 : (u : Filter A) ≤ X := by
      rw [inf_comm] at h1
      exact u.inf_neBot_iff.1 ⟨h1⟩
    have h4 : (v : Filter B) ≤ Y := by
      rw [inf_comm] at h2
      exact v.inf_neBot_iff.1 ⟨h2⟩
    exact f.rel_iff.2 fun S hS T hT => f.rel_iff.1 h S (h3 hS) T (h4 hT)

/-- `(RLD)_in f` is the join over pairs of ultrafilters (Theorem 8.15, p. 134). -/
theorem rldIn_eq (f : Funcoid A B) : f.rldIn = f.contact.inner := by
  apply le_antisymm
  · refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => ?_
    intro R hR
    rw [mem_iff_ultrafilter]
    intro w hw
    have hu : (w.map Prod.fst : Filter A) ≤ a := (map_mono hw).trans tendsto_fst
    have hv : (w.map Prod.snd : Filter B) ≤ b := (map_mono hw).trans tendsto_snd
    have hrel : f.Rel (w.map Prod.fst : Ultrafilter A) (w.map Prod.snd : Ultrafilter B) :=
      hab _ _ (prod_rel.2 ⟨by rw [inf_eq_left.2 hu]; exact (w.map Prod.fst).neBot.ne,
        by rw [inf_eq_left.2 hv]; exact (w.map Prod.snd).neBot.ne⟩)
    exact (le_prod.2 ⟨tendsto_map, tendsto_map⟩ : (w : Filter (A × B)) ≤ _)
      (Contact.mem_inner.1 hR _ _ (contact_linked.2 hrel))
  · refine iSup₂_le fun p hp => ?_
    exact le_iSup_of_le (p.1 : Filter A) (le_iSup_of_le (p.2 : Filter B)
      (le_iSup_of_le (prod_le_iff.2 (contact_linked.1 hp)) le_rfl))

end Funcoid

theorem Contact.compl_rect_mem_inner {c : Contact A B} {S : Set A} {T : Set B} :
    (S ×ˢ T)ᶜ ∈ c.inner ↔ ¬ c.con S T := by
  constructor
  · intro h hc
    obtain ⟨u, v, hu, hv, huv⟩ := (c.linked_principal hc).exists_ultrafilter
    have h1 := Contact.mem_inner.1 h u v huv
    have h2 : S ×ˢ T ∈ (u : Filter A) ×ˢ (v : Filter B) :=
      prod_mem_prod (le_principal_iff.1 hu) (le_principal_iff.1 hv)
    have h3 := inter_mem h1 h2
    rw [compl_inter_self] at h3
    exact empty_notMem _ h3
  · intro hc
    rw [Contact.mem_inner]
    intro u v huv
    by_cases h : S ∈ u
    · have h' : T ∉ v := fun h' => hc (huv S h T h')
      exact mem_of_superset (prod_mem_prod univ_mem (Ultrafilter.compl_mem_iff_notMem.2 h'))
        fun p hp hp' => hp.2 hp'.2
    · exact mem_of_superset (prod_mem_prod (Ultrafilter.compl_mem_iff_notMem.2 h) univ_mem)
        fun p hp hp' => hp.1 hp'.1


namespace Funcoid

/-! ## Main results -/

theorem compl_rect_mem_rldIn {f : Funcoid A B} {S : Set A} {T : Set B} :
    (S ×ˢ T)ᶜ ∈ f.rldIn ↔ ¬ f.Rel (𝓟 S) (𝓟 T) := by
  rw [rldIn_eq]; exact Contact.compl_rect_mem_inner

/-- Theorem 8.19, p. 134. -/
theorem rldOut_le_rldIn (f : Funcoid A B) : f.rldOut ≤ f.rldIn := by
  rw [rldOut_eq, rldIn_eq]; exact f.contact.outer_le_inner

/-- Theorem 8.20, p. 134. -/
theorem fcd_rldIn (f : Funcoid A B) : fcd f.rldIn = f := by
  refine ext_rel fun X Y => ?_
  rw [(fcd f.rldIn).rel_iff, f.rel_iff]
  refine forall₂_congr fun S _ => forall₂_congr fun T _ => ?_
  rw [fcd_rel, prod_principal_principal, Ne, ← compl_mem_iff_inf_principal, compl_rect_mem_rldIn,
    not_not]

/-- One half of the Galois connection of Theorem 8.33, p. 136. -/
theorem le_rldIn_fcd (g : Filter (A × B)) : g ≤ (fcd g).rldIn := by
  intro R hR
  rw [mem_iff_ultrafilter]
  intro w hw
  have h1 : (w : Filter (A × B)) ≤
      ((w.map Prod.fst : Ultrafilter A) : Filter A) ×ˢ ((w.map Prod.snd : Ultrafilter B) : Filter B) :=
    le_prod.2 ⟨tendsto_map, tendsto_map⟩
  rw [rldIn_eq] at hR
  refine h1 (Contact.mem_inner.1 hR _ _ (contact_linked.2 (fcd_rel.2 fun h => ?_)))
  exact w.neBot.ne (le_bot_iff.1 (h ▸ le_inf h1 hw))

/-- Part of Theorem 8.47, p. 137. -/
theorem isFuncoidal_rldIn (f : Funcoid A B) : IsFuncoidal f.rldIn := by
  intro X Y hXY
  rw [← fcd_rel, fcd_rldIn] at hXY
  obtain ⟨u, v, hu, hv, huv⟩ := (contact_linked.2 hXY).exists_ultrafilter
  refine ⟨u, v, u.neBot.ne, v.neBot.ne, hu, hv, ?_⟩
  exact le_iSup_of_le (u : Filter A) (le_iSup_of_le (v : Filter B)
      (le_iSup_of_le (prod_le_iff.2 (contact_linked.1 huv)) le_rfl))

/-- The other part of Theorem 8.47, p. 137. -/
theorem rldIn_fcd_of_isFuncoidal {g : Filter (A × B)} (hg : IsFuncoidal g) :
    (fcd g).rldIn = g := by
  refine le_antisymm ?_ (le_rldIn_fcd g)
  rw [rldIn_eq]
  refine iSup₂_le fun p hp => ?_
  obtain ⟨X', Y', hX, hY, hX', hY', h⟩ := hg _ _ (fcd_rel.1 (contact_linked.1 hp))
  have h1 := p.1.unique hX' ⟨hX⟩
  have h2 := p.2.unique hY' ⟨hY⟩
  rwa [h1, h2] at h

/-- **The two-part criterion.** Equality holds iff `(FCD)` recovers `f` from `(RLD)_out f` and
`(RLD)_out f` is funcoidal. -/
theorem rldIn_eq_rldOut_iff_two_part (f : Funcoid A B) :
    f.rldIn = f.rldOut ↔ fcd f.rldOut = f ∧ IsFuncoidal f.rldOut := by
  constructor
  · intro h
    rw [← h]
    exact ⟨f.fcd_rldIn, f.isFuncoidal_rldIn⟩
  · rintro ⟨h1, h2⟩
    have := rldIn_fcd_of_isFuncoidal h2
    rwa [h1] at this

/-- **The criterion with rectangles.** Equality holds iff every binary relation above `f` contains a
finite union of rectangles above `f`. -/
theorem rldIn_eq_rldOut_iff_rect (f : Funcoid A B) :
    f.rldIn = f.rldOut ↔
      ∀ R : Set (A × B), f ≤ ofRel R →
        ∃ G, Contact.IsRectUnion G ∧ G ⊆ R ∧ f ≤ ofRel G := by
  rw [rldIn_eq, rldOut_eq, Contact.inner_eq_outer_iff_rect]
  simp only [contact_majorizes]

/-- For the principal funcoid of `F`, equality holds iff `F` is a finite union of rectangles. -/
theorem rldIn_eq_rldOut_ofRel_iff (F : Set (A × B)) :
    (ofRel F).rldIn = (ofRel F).rldOut ↔ Contact.IsRectUnion F := by
  have key : ∀ R : Set (A × B), ofRel F ≤ ofRel R ↔ F ⊆ R := by
    intro R
    rw [le_iff]
    simp only [ofRel_rel_principal]
    constructor
    · intro h p hp
      obtain ⟨x, hx, y, hy, hxy⟩ := h {p.1} {p.2} ⟨p.1, rfl, p.2, rfl, hp⟩
      rw [mem_singleton_iff] at hx hy
      subst hx; subst hy; exact hxy
    · rintro h S T ⟨x, hx, y, hy, hxy⟩
      exact ⟨x, hx, y, hy, h hxy⟩
  rw [rldIn_eq_rldOut_iff_rect]
  simp only [key]
  constructor
  · intro h
    obtain ⟨G, h1, h2, h3⟩ := h F Subset.rfl
    rwa [h2.antisymm h3] at h1
  · exact fun h R hR => ⟨F, h, hR, Subset.rfl⟩

/-- The product `u ×RLD v` is an ultrafilter. -/
def Rigid (u : Ultrafilter A) (v : Ultrafilter B) : Prop :=
  ∀ S : Set (A × B), S ∈ (u : Filter A) ×ˢ (v : Filter B) ∨ Sᶜ ∈ (u : Filter A) ×ˢ (v : Filter B)

theorem rigid_pure_left (x : A) (v : Ultrafilter B) : Rigid (pure x) v := by
  intro S
  rcases v.mem_or_compl_mem {y | (x, y) ∈ S} with h | h
  · refine Or.inl (mem_of_superset (prod_mem_prod (mem_pure.2 rfl : ({x} : Set A) ∈ _) h) ?_)
    rintro ⟨x', y⟩ ⟨h1, h2⟩
    rw [mem_singleton_iff] at h1
    subst h1; exact h2
  · refine Or.inr (mem_of_superset (prod_mem_prod (mem_pure.2 rfl : ({x} : Set A) ∈ _) h) ?_)
    rintro ⟨x', y⟩ ⟨h1, h2⟩
    rw [mem_singleton_iff] at h1
    subst h1; exact h2

theorem rigid_pure_right (u : Ultrafilter A) (y : B) : Rigid u (pure y) := by
  intro S
  rcases u.mem_or_compl_mem {x | (x, y) ∈ S} with h | h
  · refine Or.inl (mem_of_superset (prod_mem_prod h (mem_pure.2 rfl : ({y} : Set B) ∈ _)) ?_)
    rintro ⟨x, y'⟩ ⟨h1, h2⟩
    rw [mem_singleton_iff] at h2
    subst h2; exact h1
  · refine Or.inr (mem_of_superset (prod_mem_prod h (mem_pure.2 rfl : ({y} : Set B) ∈ _)) ?_)
    rintro ⟨x, y'⟩ ⟨h1, h2⟩
    rw [mem_singleton_iff] at h2
    subst h2; exact h1

/-- **A sufficient condition, for all sets.** Equality holds if `(RLD)_in f` is a join of products of
ultrafilters that are themselves ultrafilters. -/
theorem rldIn_eq_rldOut_of_rigid {f : Funcoid A B} (s : Set (Ultrafilter A × Ultrafilter B))
    (hs : ∀ p ∈ s, Rigid p.1 p.2)
    (h : f.rldIn = ⨆ p ∈ s, (p.1 : Filter A) ×ˢ (p.2 : Filter B)) : f.rldIn = f.rldOut := by
  refine le_antisymm (le_iInf₂ fun R hR => ?_) f.rldOut_le_rldIn
  rw [le_principal_iff, h, mem_biSup]
  intro p hp
  refine (hs p hp R).resolve_right fun hc => ?_
  obtain ⟨S, hS, T, hT, hST⟩ := mem_prod_iff.1 hc
  by_cases hrel : f.Rel (𝓟 S) (𝓟 T)
  · obtain ⟨x, hx, y, hy, hxy⟩ := ofRel_rel_principal.1 (hR _ _ hrel)
    exact hST (mk_mem_prod hx hy) hxy
  · have h1 := compl_rect_mem_rldIn.2 hrel
    rw [h, mem_biSup] at h1
    have h2 := inter_mem (h1 p hp) (prod_mem_prod hS hT)
    rw [compl_inter_self] at h2
    exact empty_notMem _ h2

/-- Equality holds, for all sets, if `(RLD)_in f` is the join of a complete and a co-complete
reloid. -/
theorem rldIn_eq_rldOut_of_complete_sup {f : Funcoid A B} {c d : Filter (A × B)}
    (hc : IsComplete c) (hd : IsCoComplete d) (h : f.rldIn = c ⊔ d) : f.rldIn = f.rldOut := by
  obtain ⟨s, rfl⟩ := hc
  obtain ⟨t, rfl⟩ := hd
  refine rldIn_eq_rldOut_of_rigid ({p | ∃ q ∈ s, p = (pure q.1, q.2)} ∪
    {p | ∃ q ∈ t, p = (q.1, pure q.2)}) ?_ ?_
  · rintro p (⟨q, _, rfl⟩ | ⟨q, _, rfl⟩)
    · exact rigid_pure_left _ _
    · exact rigid_pure_right _ _
  · rw [h]
    ext R
    rw [mem_sup, mem_biSup, mem_biSup, mem_biSup]
    constructor
    · rintro ⟨h1, h2⟩ p (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · simpa using h1 q hq
      · simpa using h2 q hq
    · intro h1
      exact ⟨fun q hq => by simpa using h1 (pure q.1, q.2) (Or.inl ⟨q, hq, rfl⟩),
        fun q hq => by simpa using h1 (q.1, pure q.2) (Or.inr ⟨q, hq, rfl⟩)⟩

section Intrinsic

variable {A B : Type u}

/-- **The characterization.** If no weakly inaccessible cardinal is at most `#A` or `#B`, then
equality holds iff `(RLD)_in f` is the join of a complete and a co-complete reloid. -/
theorem rldIn_eq_rldOut_iff_complete_sup (hA : Contact.NoWeaklyInaccessible #A)
    (hB : Contact.NoWeaklyInaccessible #B) (f : Funcoid A B) :
    f.rldIn = f.rldOut ↔
      ∃ c d : Filter (A × B), IsComplete c ∧ IsCoComplete d ∧ f.rldIn = c ⊔ d := by
  constructor
  swap
  · rintro ⟨c, d, hc, hd, h⟩
    exact rldIn_eq_rldOut_of_complete_sup hc hd h
  intro h
  have hD : f.contact.Dense := by
    rwa [← Contact.inner_eq_outer_iff_dense, ← rldIn_eq, ← rldOut_eq]
  let s : Set (A × Ultrafilter B) := {p | f.Rel (𝓟 {p.1}) p.2}
  let t : Set (Ultrafilter A × B) := {p | f.Rel p.1 (𝓟 {p.2})}
  refine ⟨_, _, ⟨s, rfl⟩, ⟨t, rfl⟩, le_antisymm ?_ (sup_le ?_ ?_)⟩
  · intro R hR
    by_contra hno
    rw [rldIn_eq] at hno
    obtain ⟨X, Y, hXY, hcon⟩ := hD Rᶜ (by rwa [compl_compl])
    rw [mem_sup, mem_biSup, mem_biSup] at hR
    rcases hD.exists_point hA hB hcon with ⟨x, hx, hc⟩ | ⟨y, hy, hc⟩
    · obtain ⟨v, hv, hl⟩ := (f.contact.linked_principal hc).exists_right
      have h1 := hR.1 (x, v) (contact_linked.1 hl)
      have h2 : ({x} : Set A) ×ˢ Y ∈ 𝓟 {x} ×ˢ (v : Filter B) :=
        prod_mem_prod (mem_principal_self _) (le_principal_iff.1 hv)
      have : (𝓟 ({x} : Set A) ×ˢ (v : Filter B)).NeBot := by
        rw [principal_singleton]; infer_instance
      obtain ⟨p, hp1, hp2, hp3⟩ := Filter.nonempty_of_mem (inter_mem h1 h2)
      rw [mem_singleton_iff] at hp2
      exact hXY (mk_mem_prod (hp2 ▸ hx) hp3) hp1
    · obtain ⟨u, hu, hl⟩ := (f.contact.linked_principal hc).swap.exists_right
      have h1 := hR.2 (u, y) (contact_linked.1 hl.swap)
      have h2 : X ×ˢ ({y} : Set B) ∈ (u : Filter A) ×ˢ 𝓟 {y} :=
        prod_mem_prod (le_principal_iff.1 hu) (mem_principal_self _)
      have : ((u : Filter A) ×ˢ 𝓟 ({y} : Set B)).NeBot := by
        rw [principal_singleton]; infer_instance
      obtain ⟨p, hp1, hp2, hp3⟩ := Filter.nonempty_of_mem (inter_mem h1 h2)
      rw [mem_singleton_iff] at hp3
      exact hXY (mk_mem_prod hp2 (hp3 ▸ hy)) hp1
  · refine iSup₂_le fun p hp => ?_
    have h1 : f.Rel ((pure p.1 : Ultrafilter A) : Filter A) p.2 := by
      rw [Ultrafilter.coe_pure, ← principal_singleton]; exact hp
    have h2 := prod_le_iff.2 h1
    rw [Ultrafilter.coe_pure, ← principal_singleton] at h2
    exact le_iSup_of_le _ (le_iSup_of_le _ (le_iSup_of_le h2 le_rfl))
  · refine iSup₂_le fun p hp => ?_
    have h1 : f.Rel p.1 ((pure p.2 : Ultrafilter B) : Filter B) := by
      rw [Ultrafilter.coe_pure, ← principal_singleton]; exact hp
    have h2 := prod_le_iff.2 h1
    rw [Ultrafilter.coe_pure, ← principal_singleton] at h2
    exact le_iSup_of_le _ (le_iSup_of_le _ (le_iSup_of_le h2 le_rfl))

/-- **The same characterization at points.** Equality holds iff every binary relation `R` whose rows
and columns lie above the values of `f` and `f⁻¹` at points belongs to `(RLD)_in f`. -/
theorem rldIn_eq_rldOut_iff_pointwise (hA : Contact.NoWeaklyInaccessible #A)
    (hB : Contact.NoWeaklyInaccessible #B) (f : Funcoid A B) :
    f.rldIn = f.rldOut ↔
      ∀ R : Set (A × B), (∀ x, {y | (x, y) ∈ R} ∈ f.fwd (𝓟 {x})) →
        (∀ y, {x | (x, y) ∈ R} ∈ f.bwd (𝓟 {y})) → R ∈ f.rldIn := by
  have h1 : ∀ (R : Set (A × B)) x, {y | (x, y) ∈ R} ∈ f.fwd (𝓟 {x}) ↔
      ¬ f.Rel (𝓟 {x}) (𝓟 {y | (x, y) ∈ R}ᶜ) := fun R x => by
    unfold Rel
    rw [Ne, not_not, ← compl_mem_iff_inf_principal, compl_compl]
  have h2 : ∀ (R : Set (A × B)) y, {x | (x, y) ∈ R} ∈ f.bwd (𝓟 {y}) ↔
      ¬ f.Rel (𝓟 {x | (x, y) ∈ R}ᶜ) (𝓟 {y}) := fun R y => by
    unfold Rel
    rw [f.adj, Ne, not_not, ← compl_mem_iff_inf_principal, compl_compl]
  constructor
  · intro h R hx hy
    have hD : f.contact.Dense := by
      rwa [← Contact.inner_eq_outer_iff_dense, ← rldIn_eq, ← rldOut_eq]
    by_contra hno
    rw [rldIn_eq] at hno
    obtain ⟨X, Y, hXY, hcon⟩ := hD Rᶜ (by rwa [compl_compl])
    rcases hD.exists_point hA hB hcon with ⟨x, hxX, hc⟩ | ⟨y, hyY, hc⟩
    · exact (h1 R x).1 (hx x) (f.contact.mono Subset.rfl
        (fun y hy' => hXY (mk_mem_prod hxX hy')) hc)
    · exact (h2 R y).1 (hy y) (f.contact.mono
        (fun x hx' => hXY (mk_mem_prod hx' hyY)) Subset.rfl hc)
  · intro h
    refine le_antisymm (le_iInf₂ fun R hR => le_principal_iff.2 (h R ?_ ?_)) f.rldOut_le_rldIn
    · intro x
      refine (h1 R x).2 fun hrel => ?_
      obtain ⟨x', hx, y, hy, hxy⟩ := ofRel_rel_principal.1 (hR _ _ hrel)
      rw [mem_singleton_iff] at hx
      subst hx; exact hy hxy
    · intro y
      refine (h2 R y).2 fun hrel => ?_
      obtain ⟨x, hx, y', hy, hxy⟩ := ofRel_rel_principal.1 (hR _ _ hrel)
      rw [mem_singleton_iff] at hy
      subst hy; exact hx hxy

/-- The hypothesis on cardinals holds for all sets of size less than `ℵ_ω`. -/
theorem noWeaklyInaccessible_of_lt_aleph_omega {m : Cardinal.{u}} (hm : m < ℵ_ Ordinal.omega0) :
    Contact.NoWeaklyInaccessible m := by
  intro κ hκ h0 _
  obtain ⟨o, rfl⟩ := mem_range_aleph_iff.2 h0.le
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 (aleph_lt_aleph.1 (hκ.trans_lt hm))
  cases n with
  | zero => simp at h0
  | succ n => exact ⟨ℵ_ n, by rw [succ_aleph]; simp⟩

/-- The characterization for countable sets, with no further hypothesis. -/
theorem rldIn_eq_rldOut_iff_of_countable [Countable A] [Countable B] (f : Funcoid A B) :
    f.rldIn = f.rldOut ↔
      ∃ c d : Filter (A × B), IsComplete c ∧ IsCoComplete d ∧ f.rldIn = c ⊔ d :=
  rldIn_eq_rldOut_iff_complete_sup
    (fun _ h1 h2 => absurd (h1.trans mk_le_aleph0) (not_le.2 h2))
    (fun _ h1 h2 => absurd (h1.trans mk_le_aleph0) (not_le.2 h2)) f

end Intrinsic

/-! ## Examples -/

theorem not_isRectUnion_diag : ¬ Contact.IsRectUnion {p : ℕ × ℕ | p.1 = p.2} := by
  rintro ⟨s, hs, h⟩
  have h1 : ∀ n : ℕ, ∃ i ∈ s, n ∈ i.1 ∧ n ∈ i.2 := by
    intro n
    have : (n, n) ∈ {p : ℕ × ℕ | p.1 = p.2} := rfl
    rw [h] at this
    obtain ⟨i, hi, h2⟩ := mem_iUnion₂.1 this
    exact ⟨i, hi, h2⟩
  choose i hi h2 h3 using h1
  obtain ⟨m, -, n, -, hmn, he⟩ :=
    infinite_univ.exists_ne_map_eq_of_mapsTo (f := i) (fun n _ => hi n) hs
  have : (m, n) ∈ ⋃ j ∈ s, j.1 ×ˢ j.2 := mem_iUnion₂.2 ⟨i m, hi m, h2 m, he ▸ h3 n⟩
  rw [← h] at this
  exact hmn this

theorem rldOut_ofRel (F : Set (A × B)) : (ofRel F).rldOut = 𝓟 F := by
  apply le_antisymm
  · exact rldOut_le le_rfl
  · refine le_iInf₂ fun R hR => principal_mono.2 fun p hp => ?_
    obtain ⟨x, hx, y, hy, hxy⟩ := ofRel_rel_principal.1 (hR (𝓟 {p.1}) (𝓟 {p.2})
      (ofRel_rel_principal.2 ⟨p.1, rfl, p.2, rfl, hp⟩))
    rw [mem_singleton_iff] at hx hy
    subst hx; subst hy; exact hxy

theorem fcd_principal (F : Set (A × B)) : fcd (𝓟 F) = ofRel F := by
  refine ext_rel fun X Y => ?_
  rw [fcd_rel_iff_forall]
  constructor
  · exact fun h => h F (mem_principal_self F)
  · intro h R hR
    rw [ofRel_rel] at h ⊢
    intro S hS T hT
    obtain ⟨x, hx, y, hy, hxy⟩ := h S hS T hT
    exact ⟨x, hx, y, hy, hR hxy⟩

/-- Recovery of `f` alone is not enough: take the identity relation on `ℕ`. -/
theorem recovery_not_sufficient :
    ∃ f : Funcoid ℕ ℕ, fcd f.rldOut = f ∧ f.rldIn ≠ f.rldOut :=
  ⟨ofRel {p | p.1 = p.2}, by rw [rldOut_ofRel, fcd_principal],
    fun h => not_isRectUnion_diag ((rldIn_eq_rldOut_ofRel_iff _).1 h)⟩

/-- The identity funcoid on `ℕ` restricted to the cofinite filter (Example 14.16, p. 173). -/
def idCofinite : Funcoid ℕ ℕ where
  fwd X := X ⊓ cofinite
  bwd Y := Y ⊓ cofinite
  adj X Y := by rw [inf_left_comm]

theorem rldOut_idCofinite : idCofinite.rldOut = ⊥ := by
  have hrel : ∀ S T : Set ℕ, idCofinite.Rel (𝓟 S) (𝓟 T) → (T ∩ S).Infinite := by
    intro S T h hfin
    refine h ?_
    change 𝓟 T ⊓ (𝓟 S ⊓ cofinite) = ⊥
    rw [← inf_assoc, inf_principal, inf_comm, inf_principal_eq_bot]
    exact hfin.compl_mem_cofinite
  have h1 : idCofinite ≤ ofRel {p | p.1 = p.2} := le_iff.2 fun S T h => by
    obtain ⟨x, hxT, hxS⟩ := (hrel S T h).nonempty
    exact ofRel_rel_principal.2 ⟨x, hxS, x, hxT, rfl⟩
  have h2 : idCofinite ≤ ofRel {p | p.1 ≠ p.2} := le_iff.2 fun S T h => by
    obtain ⟨x, hx, y, hy, hxy⟩ := (hrel S T h).nontrivial
    exact ofRel_rel_principal.2 ⟨x, hx.2, y, hy.1, hxy⟩
  rw [← le_bot_iff]
  have h3 : idCofinite.rldOut ≤ 𝓟 {p | p.1 = p.2} := rldOut_le h1
  have h4 : idCofinite.rldOut ≤ 𝓟 {p | p.1 ≠ p.2} := rldOut_le h2
  refine (le_inf h3 h4).trans ?_
  rw [inf_principal, le_bot_iff, principal_eq_bot_iff]
  ext p
  simp

/-- Funcoidality of `(RLD)_out f` alone is not enough: take `idCofinite`. -/
theorem funcoidal_not_sufficient :
    ∃ f : Funcoid ℕ ℕ, IsFuncoidal f.rldOut ∧ fcd f.rldOut ≠ f ∧ f.rldIn ≠ f.rldOut := by
  have h1 : fcd idCofinite.rldOut ≠ idCofinite := by
    intro h
    have h2 : ¬ (fcd idCofinite.rldOut).Rel ⊤ ⊤ := by
      rw [fcd_rel, rldOut_idCofinite]; simp
    rw [h] at h2
    refine h2 ?_
    change (⊤ : Filter ℕ) ⊓ (⊤ ⊓ cofinite) ≠ ⊥
    rw [top_inf_eq, top_inf_eq]
    exact (inferInstance : (cofinite : Filter ℕ).NeBot).ne
  refine ⟨idCofinite, ?_, h1, fun h => h1 ((rldIn_eq_rldOut_iff_two_part _).1 h).1⟩
  rw [rldOut_idCofinite]
  intro X Y h
  simp at h

/-- If `B` carries a nonprincipal countably complete ultrafilter, then some funcoid from `ℕ` to `B` has
equal inward and outward reloids that are not a join of a complete and a co-complete reloid. -/
theorem not_complete_sup_of_measurable (b : Ultrafilter B) [CountableInterFilter (b : Filter B)]
    (hb : ∀ y, {y} ∉ b) :
    ∃ f : Funcoid ℕ B, f.rldIn = f.rldOut ∧
      ¬ ∃ c d : Filter (ℕ × B), IsComplete c ∧ IsCoComplete d ∧ f.rldIn = c ⊔ d := by
  let a : Ultrafilter ℕ := hyperfilter ℕ
  have hin : (prod (a : Filter ℕ) (b : Filter B)).rldIn = (a : Filter ℕ) ×ˢ (b : Filter B) := by
    apply le_antisymm
    · rw [rldIn_eq]
      refine iSup₂_le fun p hp => ?_
      obtain ⟨h1, h2⟩ := prod_rel.1 (contact_linked.1 hp)
      exact Filter.prod_mono (p.1.inf_neBot_iff.1 ⟨h1⟩) (p.2.inf_neBot_iff.1 ⟨h2⟩)
    · exact le_iSup_of_le _ (le_iSup_of_le _ (le_iSup_of_le le_rfl le_rfl))
  refine ⟨prod a b, rldIn_eq_rldOut_of_rigid {(a, b)} ?_ (by simpa using hin), ?_⟩
  · rintro _ rfl S
    classical
    let Q : Set B := ⋂ n, if {y | (n, y) ∈ S} ∈ b then {y | (n, y) ∈ S} else {y | (n, y) ∈ S}ᶜ
    have hQ : Q ∈ (b : Filter B) := by
      refine countable_iInter_mem.2 fun n => ?_
      split_ifs with h
      · exact h
      · exact Ultrafilter.compl_mem_iff_notMem.2 h
    rcases a.mem_or_compl_mem {n | {y | (n, y) ∈ S} ∈ b} with h | h
    · refine Or.inl (mem_of_superset (prod_mem_prod h hQ) ?_)
      rintro ⟨n, y⟩ ⟨h1, h2⟩
      have := mem_iInter.1 h2 n
      simp only [mem_ofPred_eq] at h1
      simp only [if_pos h1] at this
      exact this
    · refine Or.inr (mem_of_superset (prod_mem_prod h hQ) ?_)
      rintro ⟨n, y⟩ ⟨h1, h2⟩
      have := mem_iInter.1 h2 n
      simp only [mem_compl_iff, mem_ofPred_eq] at h1
      simp only [if_neg h1] at this
      exact this
  · rintro ⟨c, d, ⟨s, rfl⟩, ⟨t, rfl⟩, h⟩
    rw [hin] at h
    have hs : ∀ p ∈ s, False := by
      intro p hp
      have h1 : 𝓟 {p.1} ×ˢ (p.2 : Filter B) ≤ (a : Filter ℕ) ×ˢ (b : Filter B) := by
        rw [h]; exact le_sup_of_le_left (le_iSup₂_of_le p hp le_rfl)
      have h2 : ({p.1}ᶜ : Set ℕ) ∈ (a : Filter ℕ) :=
        hyperfilter_le_cofinite (finite_singleton p.1).compl_mem_cofinite
      have h3 := inter_mem (h1 (prod_mem_prod h2 univ_mem))
        (prod_mem_prod (mem_principal_self {p.1}) univ_mem)
      have : (𝓟 ({p.1} : Set ℕ) ×ˢ (p.2 : Filter B)).NeBot := by
        rw [principal_singleton]; infer_instance
      obtain ⟨q, hq1, hq2⟩ := Filter.nonempty_of_mem h3
      exact hq1.1 hq2.1
    have ht : ∀ p ∈ t, False := by
      intro p hp
      have h1 : (p.1 : Filter ℕ) ×ˢ 𝓟 {p.2} ≤ (a : Filter ℕ) ×ˢ (b : Filter B) := by
        rw [h]; exact le_sup_of_le_right (le_iSup₂_of_le p hp le_rfl)
      have h3 := inter_mem (h1 (prod_mem_prod univ_mem (Ultrafilter.compl_mem_iff_notMem.2 (hb p.2))))
        (prod_mem_prod univ_mem (mem_principal_self {p.2}))
      have : ((p.1 : Filter ℕ) ×ˢ 𝓟 ({p.2} : Set B)).NeBot := by
        rw [principal_singleton]; infer_instance
      obtain ⟨q, hq1, hq2⟩ := Filter.nonempty_of_mem h3
      exact hq1.2 hq2.2
    have h4 : (∅ : Set (ℕ × B)) ∈ (a : Filter ℕ) ×ˢ (b : Filter B) := by
      rw [h, mem_sup, mem_biSup, mem_biSup]
      exact ⟨fun p hp => (hs p hp).elim, fun p hp => (ht p hp).elim⟩
    exact empty_notMem _ h4

end Funcoid

end Porton
