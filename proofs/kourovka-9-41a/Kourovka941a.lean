/-
Kourovka Notebook, Problem 9.41 a) (P. M. Neumann, 1984).

"Let Ω be a countably infinite set. For k ≥ 2, we define a k-section of Ω to be a partition of Ω
into a union of k infinite subsets. Then does there exist a transitive permutation group on Ω that
is transitive on k-sections but intransitive on ordered k-sections?"

Main results
* `kourovka_9_41_a`: yes, one group works for every finite k ≥ 2 (Neumann's group of all
  permutations whose fixed-point set lies in a given non-principal ultrafilter).
* `neumannGroup_not_transitive_on_countable_sections`: the same group is never transitive on
  partitions into countably infinitely many infinite sets, for any non-principal ultrafilter.
  So the range "2 ≤ k ≤ ℵ₀" printed in the Notebook must read "2 ≤ k < ℵ₀".
-/
module

public import Mathlib

@[expose] public section

open Set Function

namespace Kourovka941a

variable {Ω : Type*}

/-- `P` is a `k`-section of `Ω`: a partition of `Ω` into exactly `k` infinite sets.
Here `k = ⊤` means infinitely many sets; for countable `Ω` this is `k = ℵ₀`. -/
structure IsSection (k : ℕ∞) (P : Set (Set Ω)) : Prop where
  isPartition : Setoid.IsPartition P
  infinite : ∀ A ∈ P, A.Infinite
  card : P.encard = k

/-- An ordered `k`-section (`k` finite): the cells of a `k`-section listed without repetition
as `A 0, …, A (k-1)`. -/
def IsOrderedSection (k : ℕ) (A : Fin k → Set Ω) : Prop :=
  Injective A ∧ IsSection (k : ℕ∞) (range A)

/-- `G` is transitive on the `k`-sections of `Ω`. -/
def TransitiveOnSections (G : Subgroup (Equiv.Perm Ω)) (k : ℕ∞) : Prop :=
  ∀ P Q : Set (Set Ω), IsSection k P → IsSection k Q → ∃ g ∈ G, (fun A => g '' A) '' P = Q

/-- `G` is transitive on the ordered `k`-sections of `Ω`. -/
def TransitiveOnOrderedSections (G : Subgroup (Equiv.Perm Ω)) (k : ℕ) : Prop :=
  ∀ A B : Fin k → Set Ω, IsOrderedSection k A → IsOrderedSection k B →
    ∃ g ∈ G, ∀ i, g '' A i = B i

/-- Neumann's group: all permutations whose set of fixed points belongs to the ultrafilter. -/
def neumannGroup (U : Ultrafilter Ω) : Subgroup (Equiv.Perm Ω) where
  carrier := {g | {x | g x = x} ∈ U}
  one_mem' := by
    change {x : Ω | (1 : Equiv.Perm Ω) x = x} ∈ U
    simp only [Equiv.Perm.one_apply]
    exact Filter.univ_mem
  mul_mem' := by
    intro g h hg hh
    filter_upwards [hg, hh] with x hx hy
    change g (h x) = x
    rw [show h x = x from hy, show g x = x from hx]
  inv_mem' := by
    intro g hg
    filter_upwards [hg] with x hx
    change g⁻¹ x = x
    rw [Equiv.Perm.inv_eq_iff_eq, show g x = x from hx]

theorem mem_neumannGroup {U : Ultrafilter Ω} {g : Equiv.Perm Ω} :
    g ∈ neumannGroup U ↔ {x | g x = x} ∈ U := Iff.rfl

/-! ### Colourings and sections -/

/-- A colouring with infinite fibres gives a section. -/
theorem isSection_of_colouring {ι : Type*} (a : Ω → ι) (ha : ∀ i, (a ⁻¹' {i}).Infinite) :
    Injective (fun i => a ⁻¹' {i}) ∧ IsSection (ENat.card ι) (range fun i => a ⁻¹' {i}) := by
  have hinj : Injective (fun i => a ⁻¹' {i}) := by
    intro i j hij
    obtain ⟨x, hx⟩ := (ha i).nonempty
    have hx' : x ∈ a ⁻¹' {j} := by
      have : a ⁻¹' {i} = a ⁻¹' {j} := hij
      rwa [← this]
    simp only [mem_preimage, mem_singleton_iff] at hx hx'
    rw [← hx, hx']
  refine ⟨hinj, ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · rintro ⟨i, hi⟩
    have := (ha i).nonempty
    simp only at hi
    rw [hi] at this
    exact Set.not_nonempty_empty this
  · intro x
    refine ⟨a ⁻¹' {a x}, ⟨⟨a x, rfl⟩, by simp⟩, ?_⟩
    rintro _ ⟨⟨i, rfl⟩, hx⟩
    simp only [mem_preimage, mem_singleton_iff] at hx
    rw [hx]
  · rintro _ ⟨i, rfl⟩
    exact ha i
  · rw [← image_univ, hinj.encard_image, encard_univ]

/-- Every ordered section comes from a colouring. -/
theorem exists_colouring {k : ℕ} {A : Fin k → Set Ω} (hA : IsOrderedSection k A) :
    ∃ a : Ω → Fin k, ∀ i, A i = a ⁻¹' {i} := by
  obtain ⟨hinj, hP⟩ := hA
  have h1 : ∀ x, ∃ i, x ∈ A i := by
    intro x
    obtain ⟨S, ⟨⟨i, rfl⟩, hx⟩, -⟩ := hP.isPartition.2 x
    exact ⟨i, hx⟩
  choose a ha using h1
  refine ⟨a, fun i => ?_⟩
  ext x
  simp only [mem_preimage, mem_singleton_iff]
  constructor
  · intro hx
    obtain ⟨S, -, hS⟩ := hP.isPartition.2 x
    have e1 := hS (A i) ⟨⟨i, rfl⟩, hx⟩
    have e2 := hS (A (a x)) ⟨⟨a x, rfl⟩, ha x⟩
    exact hinj (e2.trans e1.symm)
  · rintro rfl
    exact ha x

/-- The cells of a `k`-section can be listed. -/
theorem exists_ordering {k : ℕ} {P : Set (Set Ω)} (hP : IsSection (k : ℕ∞) P) :
    ∃ A : Fin k → Set Ω, IsOrderedSection k A ∧ range A = P := by
  have hfin : P.Finite := finite_of_encard_eq_coe hP.card
  have hcard : Nat.card P = k := by
    have h1 : P.ncard = k := by rw [Set.ncard, hP.card, ENat.toNat_natCast]
    exact h1
  have : Finite P := hfin
  let e : Fin k ≃ P := (Finite.equivFinOfCardEq hcard).symm
  have hr : range (fun i => (e i : Set Ω)) = P := by
    ext S
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).2
    · intro hS
      exact ⟨e.symm ⟨S, hS⟩, by simp⟩
  refine ⟨fun i => (e i : Set Ω), ⟨?_, ?_⟩, hr⟩
  · intro i j hij
    exact e.injective (Subtype.ext hij)
  · rw [hr]
    exact hP

/-! ### The gluing lemma -/

/-- Two colourings that agree on `D`, and whose colour classes stay infinite after removing `D`,
are matched by a permutation that fixes `D` pointwise. -/
theorem exists_perm_matching [Countable Ω] {ι : Type*} (a b : Ω → ι) (D : Set Ω)
    (hab : ∀ x ∈ D, a x = b x)
    (ha : ∀ i, (a ⁻¹' {i} \ D).Infinite) (hb : ∀ i, (b ⁻¹' {i} \ D).Infinite) :
    ∃ g : Equiv.Perm Ω, (∀ x, b (g x) = a x) ∧ ∀ x ∈ D, g x = x := by
  classical
  let a' : Ω → ι ⊕ Ω := fun x => if x ∈ D then Sum.inr x else Sum.inl (a x)
  let b' : Ω → ι ⊕ Ω := fun x => if x ∈ D then Sum.inr x else Sum.inl (b x)
  have key : ∀ c : ι ⊕ Ω, Nonempty ({x // a' x = c} ≃ {x // b' x = c}) := by
    rintro (i | y)
    · have ea : {x | a' x = Sum.inl i} = a ⁻¹' {i} \ D := by
        ext x
        by_cases hx : x ∈ D <;> simp [a', hx]
      have eb : {x | b' x = Sum.inl i} = b ⁻¹' {i} \ D := by
        ext x
        by_cases hx : x ∈ D <;> simp [b', hx]
      have : Infinite {x // a' x = Sum.inl i} := by
        have := ha i
        rw [← ea] at this
        exact this.to_subtype
      have : Infinite {x // b' x = Sum.inl i} := by
        have := hb i
        rw [← eb] at this
        exact this.to_subtype
      exact nonempty_equiv_of_countable
    · refine ⟨Equiv.subtypeEquivRight fun x => ?_⟩
      by_cases hx : x ∈ D <;> simp [a', b', hx]
  let φ : ∀ c, {x // a' x = c} ≃ {x // b' x = c} := fun c => (key c).some
  let g : Equiv.Perm Ω :=
    (Equiv.sigmaFiberEquiv a').symm.trans
      ((Equiv.sigmaCongrRight φ).trans (Equiv.sigmaFiberEquiv b'))
  have hg : ∀ x, b' (g x) = a' x := fun x => (φ (a' x) ⟨x, rfl⟩).2
  have hD : ∀ x ∈ D, g x = x := by
    intro x hx
    have h := hg x
    by_cases hgx : g x ∈ D
    · simpa [a', b', hx, hgx] using h
    · simp [a', b', hx, hgx] at h
  refine ⟨g, fun x => ?_, hD⟩
  by_cases hx : x ∈ D
  · rw [hD x hx, hab x hx]
  · have h := hg x
    by_cases hgx : g x ∈ D
    · simp [a', b', hx, hgx] at h
    · simpa [a', b', hx, hgx] using h

/-! ### Ultrafilter facts -/

theorem infinite_of_mem {U : Ultrafilter Ω} (hU : (U : Filter Ω) ≤ Filter.cofinite) {S : Set Ω}
    (hS : S ∈ U) : S.Infinite := by
  intro hfin
  have : Sᶜ ∈ U := hU hfin.compl_mem_cofinite
  exact Ultrafilter.compl_notMem_iff.2 hS this

/-- Some half of a set of the ultrafilter lies in the ultrafilter, the other half is infinite. -/
theorem exists_half {U : Ultrafilter Ω} (hU : (U : Filter Ω) ≤ Filter.cofinite) {S : Set Ω}
    (hS : S ∈ U) : ∃ D ⊆ S, D ∈ U ∧ (S \ D).Infinite := by
  obtain ⟨s, t, hst, hd, hcard⟩ :=
    (infinite_of_mem hU hS).exists_union_disjoint_cardinal_eq_of_infinite
  have hiff : s.Infinite ↔ t.Infinite := by
    rw [← Set.infinite_coe_iff, ← Set.infinite_coe_iff, Cardinal.infinite_iff,
      Cardinal.infinite_iff, hcard]
  have hor : s.Infinite ∨ t.Infinite := by
    rw [← Set.infinite_union, hst]
    exact infinite_of_mem hU hS
  have hsi : s.Infinite := hor.elim id hiff.2
  have hti : t.Infinite := hiff.1 hsi
  have hU' : s ∪ t ∈ U := by rw [hst]; exact hS
  rcases Ultrafilter.union_mem_iff.1 hU' with h | h
  · refine ⟨s, hst ▸ subset_union_left, h, hti.mono ?_⟩
    intro x hx
    exact ⟨hst ▸ Or.inr hx, fun h' => disjoint_left.1 hd h' hx⟩
  · refine ⟨t, hst ▸ subset_union_right, h, hsi.mono ?_⟩
    intro x hx
    exact ⟨hst ▸ Or.inl hx, fun h' => disjoint_left.1 hd hx h'⟩

/-- A colouring with finitely many colours has a colour class in the ultrafilter. -/
theorem exists_colour_mem (U : Ultrafilter Ω) {ι : Type*} [Finite ι] (a : Ω → ι) :
    ∃ i, a ⁻¹' {i} ∈ U := by
  obtain ⟨i, hi⟩ := Ultrafilter.eq_pure_of_finite (U.map a)
  refine ⟨i, ?_⟩
  rw [← Ultrafilter.mem_map, hi]
  exact mem_singleton i

/-! ### Neumann's group and finite sections -/

theorem neumannGroup_isPretransitive {U : Ultrafilter Ω}
    (hU : (U : Filter Ω) ≤ Filter.cofinite) : MulAction.IsPretransitive (neumannGroup U) Ω := by
  classical
  refine ⟨fun x y => ⟨⟨Equiv.swap x y, ?_⟩, ?_⟩⟩
  · rw [mem_neumannGroup]
    have h : ({x, y} : Set Ω)ᶜ ∈ U := hU (Set.toFinite _).compl_mem_cofinite
    filter_upwards [h] with z hz
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
    exact Equiv.swap_apply_of_ne_of_ne hz.1 hz.2
  · exact Equiv.swap_apply_left x y

theorem neumannGroup_transitiveOnSections [Countable Ω] {U : Ultrafilter Ω}
    (hU : (U : Filter Ω) ≤ Filter.cofinite) (k : ℕ) :
    TransitiveOnSections (neumannGroup U) k := by
  classical
  intro P Q hP hQ
  obtain ⟨A, hA, rfl⟩ := exists_ordering hP
  obtain ⟨B, hB, rfl⟩ := exists_ordering hQ
  obtain ⟨a, ha⟩ := exists_colouring hA
  obtain ⟨b, hb⟩ := exists_colouring hB
  obtain ⟨i, hi⟩ := exists_colour_mem U a
  obtain ⟨j, hj⟩ := exists_colour_mem U b
  -- rename the colours of `b` so that the large class has colour `i` too
  let s : Equiv.Perm (Fin k) := Equiv.swap i j
  let b₂ : Ω → Fin k := fun x => s (b x)
  have hss : ∀ c, s (s c) = c := fun c => Equiv.swap_apply_self i j c
  have hb₂ : ∀ c, b₂ ⁻¹' {c} = B (s c) := by
    intro c
    rw [hb]
    ext x
    simp only [b₂, mem_preimage, mem_singleton_iff]
    constructor
    · intro h
      rw [← h, hss]
    · intro h
      rw [h, hss]
  have hj' : b₂ ⁻¹' {i} ∈ U := by
    rw [hb₂, hb]
    simpa [s] using hj
  obtain ⟨D, hDS, hDU, hDinf⟩ := exists_half hU (Filter.inter_mem hi hj')
  have hAinf : ∀ c, (a ⁻¹' {c}).Infinite := fun c => ha c ▸ hA.2.infinite _ ⟨c, rfl⟩
  have hBinf : ∀ c, (b₂ ⁻¹' {c}).Infinite := fun c => hb₂ c ▸ hB.2.infinite _ ⟨s c, rfl⟩
  obtain ⟨g, hg, hgD⟩ := exists_perm_matching a b₂ D
    (fun x hx => by
      have := hDS hx
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff] at this
      rw [this.1, this.2])
    (fun c => by
      by_cases hc : c = i
      · subst hc
        exact hDinf.mono (sdiff_subset_sdiff_left inter_subset_left)
      · refine (hAinf c).mono fun x hx => ⟨hx, fun hxD => hc ?_⟩
        have := (hDS hxD).1
        simp only [mem_preimage, mem_singleton_iff] at this hx
        rw [← hx, this])
    (fun c => by
      by_cases hc : c = i
      · subst hc
        exact hDinf.mono (sdiff_subset_sdiff_left inter_subset_right)
      · refine (hBinf c).mono fun x hx => ⟨hx, fun hxD => hc ?_⟩
        have := (hDS hxD).2
        simp only [mem_preimage, mem_singleton_iff] at this hx
        rw [← hx, this])
  have himg : ∀ c, g '' A c = B (s c) := by
    intro c
    rw [← hb₂, ha]
    ext y
    simp only [mem_image, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hg, hx]
    · intro hy
      refine ⟨g.symm y, ?_, by simp⟩
      rw [← hg, Equiv.apply_symm_apply, hy]
  refine ⟨g, Filter.mem_of_superset hDU hgD, ?_⟩
  ext S
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨s c, (himg c).symm⟩
  · rintro ⟨c, rfl⟩
    exact ⟨A (s c), ⟨s c, rfl⟩, by simp only [himg, hss]⟩

theorem neumannGroup_not_transitiveOnOrderedSections [Countable Ω] [Infinite Ω]
    (U : Ultrafilter Ω) {k : ℕ} (hk : 2 ≤ k) :
    ¬ TransitiveOnOrderedSections (neumannGroup U) k := by
  classical
  intro htr
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨e⟩ : Nonempty (Ω ≃ Fin k × ℕ) := nonempty_equiv_of_countable
  let a : Ω → Fin k := fun x => (e x).1
  have ha : ∀ i, (a ⁻¹' {i}).Infinite := by
    intro i
    refine (infinite_range_of_injective (f := fun n : ℕ => e.symm (i, n)) ?_).mono ?_
    · intro m n hmn
      simpa using hmn
    · rintro _ ⟨n, rfl⟩
      simp [a]
  obtain ⟨i, hi⟩ := exists_colour_mem U a
  obtain ⟨j, hj⟩ : ∃ j : Fin k, j ≠ i := by
    have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
    exact exists_ne i
  have h1 := isSection_of_colouring a ha
  have hcard : ENat.card (Fin k) = k := by simp
  rw [hcard] at h1
  have h2 : IsOrderedSection k (fun c => a ⁻¹' {Equiv.swap i j c}) := by
    refine ⟨h1.1.comp (Equiv.swap i j).injective, ?_⟩
    have : range (fun c => a ⁻¹' {Equiv.swap i j c}) = range fun c => a ⁻¹' {c} :=
      (Equiv.swap i j).surjective.range_comp (fun c => a ⁻¹' {c})
    rw [this]
    exact h1.2
  obtain ⟨g, hgU, hg⟩ := htr _ _ h1 h2
  obtain ⟨x, hx, hxi⟩ := U.nonempty_of_mem (Filter.inter_mem (mem_neumannGroup.1 hgU) hi)
  have h3 : g x ∈ a ⁻¹' {Equiv.swap i j i} := by
    rw [← hg i]
    exact mem_image_of_mem g hxi
  simp only [mem_ofPred_eq] at hx
  rw [hx] at h3
  simp only [Equiv.swap_apply_left, mem_preimage, mem_singleton_iff] at h3 hxi
  exact hj (h3.symm.trans hxi)

/-- **Kourovka Notebook 9.41 a)**, answer yes. On every countably infinite set there is a
transitive permutation group which, for every finite `k ≥ 2`, is transitive on `k`-sections but
not on ordered `k`-sections. -/
theorem kourovka_9_41_a (Ω : Type*) [Countable Ω] [Infinite Ω] :
    ∃ G : Subgroup (Equiv.Perm Ω), MulAction.IsPretransitive G Ω ∧
      ∀ k : ℕ, 2 ≤ k → TransitiveOnSections G k ∧ ¬ TransitiveOnOrderedSections G k :=
  ⟨neumannGroup (Filter.hyperfilter Ω),
    neumannGroup_isPretransitive Filter.hyperfilter_le_cofinite,
    fun k hk => ⟨neumannGroup_transitiveOnSections Filter.hyperfilter_le_cofinite k,
      neumannGroup_not_transitiveOnOrderedSections _ hk⟩⟩

/-! ### Neumann's group and countably infinite sections -/

/-- There is a section into infinitely many cells, one of which is in the ultrafilter. -/
theorem exists_section_with_large_cell [Countable Ω] {U : Ultrafilter Ω}
    (hU : (U : Filter Ω) ≤ Filter.cofinite) :
    ∃ P : Set (Set Ω), IsSection ⊤ P ∧ ∃ A ∈ P, A ∈ U := by
  classical
  obtain ⟨M, -, hMU, hMc⟩ := exists_half hU (Filter.univ_mem (f := (U : Filter Ω)))
  have := hMc.to_subtype
  obtain ⟨e⟩ : Nonempty ((univ \ M : Set Ω) ≃ ℕ × ℕ) := nonempty_equiv_of_countable
  let a : Ω → Option ℕ := fun x => if h : x ∈ univ \ M then some (e ⟨x, h⟩).1 else none
  have hnone : a ⁻¹' {none} = M := by
    ext x
    by_cases hx : x ∈ M <;> simp [a, hx]
  have ha : ∀ i, (a ⁻¹' {i}).Infinite := by
    rintro (_ | i)
    · rw [hnone]
      exact infinite_of_mem hU hMU
    · refine (infinite_range_of_injective
        (f := fun n : ℕ => ((e.symm (i, n) : (univ \ M : Set Ω)) : Ω)) ?_).mono ?_
      · intro m n hmn
        simpa using Subtype.ext hmn
      · rintro _ ⟨n, rfl⟩
        have := (e.symm (i, n)).2
        simp only [mem_preimage, mem_singleton_iff, a]
        rw [dite_eq_left this]
        simp
  have h := (isSection_of_colouring a ha).2
  rw [ENat.card_eq_top_of_infinite] at h
  exact ⟨_, h, _, ⟨none, rfl⟩, by simpa only [hnone] using hMU⟩

/-- There is a section into infinitely many cells, none of which is in the ultrafilter. -/
theorem exists_section_without_large_cell [Countable Ω] [Infinite Ω] {U : Ultrafilter Ω}
    (hU : (U : Filter Ω) ≤ Filter.cofinite) :
    ∃ P : Set (Set Ω), IsSection ⊤ P ∧ ∀ A ∈ P, A ∉ U := by
  classical
  obtain ⟨e⟩ : Nonempty (Ω ≃ ℕ × ℕ) := nonempty_equiv_of_countable
  let a : Ω → ℕ := fun x => (e x).1
  let b : Ω → ℕ := fun x => (e x).2
  have ha : ∀ i, (a ⁻¹' {i}).Infinite := by
    intro i
    refine (infinite_range_of_injective (f := fun n : ℕ => e.symm (i, n)) ?_).mono ?_
    · intro m n hmn
      simpa using hmn
    · rintro _ ⟨n, rfl⟩
      simp [a]
  have hb : ∀ i, (b ⁻¹' {i}).Infinite := by
    intro i
    refine (infinite_range_of_injective (f := fun n : ℕ => e.symm (n, i)) ?_).mono ?_
    · intro m n hmn
      simpa using hmn
    · rintro _ ⟨n, rfl⟩
      simp [b]
  have h1 := (isSection_of_colouring a ha).2
  have h2 := (isSection_of_colouring b hb).2
  rw [ENat.card_eq_top_of_infinite] at h1 h2
  by_cases hc : ∃ i, a ⁻¹' {i} ∈ U
  · obtain ⟨i, hi⟩ := hc
    refine ⟨_, h2, ?_⟩
    rintro _ ⟨j, rfl⟩ hj
    refine infinite_of_mem hU (Filter.inter_mem hi hj) ?_
    refine (Set.finite_singleton (e.symm (i, j))).subset ?_
    rintro x ⟨hx1, hx2⟩
    simp only [a, b, mem_preimage, mem_singleton_iff] at hx1 hx2
    rw [mem_singleton_iff, Equiv.eq_symm_apply]
    exact Prod.ext hx1 hx2
  · refine ⟨_, h1, ?_⟩
    rintro _ ⟨j, rfl⟩ hj
    exact hc ⟨j, hj⟩

/-- For **every** non-principal ultrafilter, Neumann's group is not transitive on partitions of
`Ω` into infinitely many infinite sets. -/
theorem neumannGroup_not_transitive_on_countable_sections [Countable Ω] [Infinite Ω]
    {U : Ultrafilter Ω} (hU : (U : Filter Ω) ≤ Filter.cofinite) :
    ¬ TransitiveOnSections (neumannGroup U) ⊤ := by
  intro htr
  obtain ⟨P, hP, A, hAP, hAU⟩ := exists_section_with_large_cell hU
  obtain ⟨Q, hQ, hQU⟩ := exists_section_without_large_cell hU
  obtain ⟨g, hgU, hg⟩ := htr P Q hP hQ
  refine hQU (g '' A) (hg ▸ mem_image_of_mem _ hAP) ?_
  filter_upwards [mem_neumannGroup.1 hgU, hAU] with x hx hxA
  exact ⟨x, hxA, hx⟩

end Kourovka941a
