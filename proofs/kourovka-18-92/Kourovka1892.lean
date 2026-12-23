module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.Order.ModularLattice
public import Mathlib.Tactic

@[expose] public section

/-!
# Kourovka Notebook, Problem 18.92 (A. N. Skiba)

"A non-empty set `θ` of formations is called a complete lattice of formations if the intersection
of any set of formations in `θ` belongs to `θ` and `θ` has the largest element (with respect to
inclusion). If `L` is a complete lattice, then an element `a ∈ L` is said to be compact if
`a ≤ ⋁ X` for any `X ⊆ L` implies that `a ≤ ⋁ X₁` for some finite `X₁ ⊂ X`. A complete lattice is
called algebraic if every element is the join of a (possibly infinite) set of compact elements.
a) Is there a non-algebraic complete lattice of formations of finite groups?
b) Is there a non-modular complete lattice of formations of finite groups?"

Both answers are yes. The examples of M. Kinyon and J. Urban (preprint, version 4, 19 September
2026, Section 3.29) are `finiteFamily` and `pentagonFamily` below. `bothFamily` answers a) and b)
with one single lattice. In all three the largest formation is the class of all finite groups, so
it does not matter how the intersection of the empty set of formations is read.

The proof is independent of the one in facebookresearch/atlas-lean. Here a complete lattice of
formations is turned into a `CompleteLattice` of Mathlib, ordered by inclusion, and the results are
about that lattice.
-/

universe u

namespace Kourovka1892

/-- A class of finite groups that is closed under isomorphism. -/
@[ext]
structure GroupClass where
  Mem : (G : Type u) → [Group G] → Prop
  finite : ∀ {G : Type u} [Group G], Mem G → Finite G
  iso : ∀ {G H : Type u} [Group G] [Group H], G ≃* H → Mem G → Mem H

/-- Classes of groups are ordered by inclusion. -/
instance : PartialOrder GroupClass.{u} where
  le X Y := ∀ (G : Type u) [Group G], X.Mem G → Y.Mem G
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ G _ h := h₂ G (h₁ G h)
  le_antisymm X Y h₁ h₂ := by
    ext G _
    exact ⟨h₁ G, h₂ G⟩

theorem GroupClass.le_def {X Y : GroupClass.{u}} :
    X ≤ Y ↔ ∀ (G : Type u) [Group G], X.Mem G → Y.Mem G := Iff.rfl

/-- The class of all finite groups. -/
def allFinite : GroupClass.{u} where
  Mem G _ := Finite G
  finite h := h
  iso e h := by
    have := h
    exact Finite.of_equiv _ e.toEquiv

/-- The intersection of a nonempty set of classes. -/
def inter (S : Set GroupClass.{u}) (hS : S.Nonempty) : GroupClass.{u} where
  Mem G _ := ∀ X ∈ S, X.Mem G
  finite h := hS.elim fun X hX ↦ X.finite (h X hX)
  iso e h X hX := X.iso e (h X hX)

/-- A formation of finite groups: a (nonempty) class of finite groups that contains `G ⧸ N` with
`G`, and contains `G ⧸ (N ⊓ M)` with `G ⧸ N` and `G ⧸ M`. -/
structure IsFormation (X : GroupClass.{u}) : Prop where
  trivial_mem : X.Mem PUnit
  quotient : ∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal], X.Mem G → X.Mem (G ⧸ N)
  subdirect : ∀ (G : Type u) [Group G] [Finite G] (N M : Subgroup G) [N.Normal] [M.Normal],
    X.Mem (G ⧸ N) → X.Mem (G ⧸ M) → X.Mem (G ⧸ (N ⊓ M))

/-- Skiba's definition of a complete lattice of formations. -/
structure IsCompleteLatticeOfFormations (θ : Set GroupClass.{u}) : Prop where
  nonempty : θ.Nonempty
  formation : ∀ X ∈ θ, IsFormation X
  inter_mem : ∀ (S : Set GroupClass.{u}) (hS : S.Nonempty), S ⊆ θ → inter S hS ∈ θ
  greatest : ∃ T ∈ θ, ∀ X ∈ θ, X ≤ T

open Classical in
/-- The complete lattice given by a complete lattice of formations. Its order is inclusion. -/
@[instance_reducible]
noncomputable def IsCompleteLatticeOfFormations.completeLattice {θ : Set GroupClass.{u}}
    (h : IsCompleteLatticeOfFormations θ) : CompleteLattice θ :=
  letI : InfSet θ := ⟨fun s ↦
    if hs : s.Nonempty then
      ⟨inter (Subtype.val '' s) (hs.image _), h.inter_mem _ _ (by rintro _ ⟨X, _, rfl⟩; exact X.2)⟩
    else ⟨h.greatest.choose, h.greatest.choose_spec.1⟩⟩
  completeLatticeOfInf θ fun s ↦ by
    by_cases hs : s.Nonempty
    · have e : sInf s = ⟨inter (Subtype.val '' s) (hs.image _),
          h.inter_mem _ _ (by rintro _ ⟨X, _, rfl⟩; exact X.2)⟩ := dite_eq_left hs
      rw [e]
      refine ⟨fun X hX G _ hG ↦ hG X.1 ⟨X, hX, rfl⟩, fun Y hY G _ hG ↦ ?_⟩
      rintro _ ⟨X, hX, rfl⟩
      exact hY hX G hG
    · have e : sInf s = ⟨h.greatest.choose, h.greatest.choose_spec.1⟩ := dite_eq_right hs
      rw [e, Set.not_nonempty_iff_eq_empty.mp hs]
      exact ⟨by simp, fun Y _ ↦ h.greatest.choose_spec.2 Y.1 Y.2⟩

theorem IsCompleteLatticeOfFormations.le_iff {θ : Set GroupClass.{u}}
    (h : IsCompleteLatticeOfFormations θ) (X Y : θ) : h.completeLattice.le X Y ↔ X.1 ≤ Y.1 :=
  Iff.rfl

/-- Compact elements, in the words of the Notebook. -/
def Compact {L : Type*} [CompleteLattice L] (a : L) : Prop :=
  ∀ X : Set L, a ≤ sSup X → ∃ X₁ ⊆ X, X₁.Finite ∧ a ≤ sSup X₁

/-- Algebraic lattices, in the words of the Notebook. -/
def Algebraic (L : Type*) [CompleteLattice L] : Prop :=
  ∀ a : L, ∃ C : Set L, (∀ c ∈ C, Compact c) ∧ a = sSup C

/-- These definitions agree with Mathlib's compact elements and compactly generated lattices. -/
theorem compact_iff {L : Type*} [CompleteLattice L] (a : L) : Compact a ↔ IsCompactElement a := by
  rw [isCompactElement_iff_exists_le_sSup_of_le_sSup]
  constructor
  · intro h X hX
    obtain ⟨X₁, hsub, hfin, hle⟩ := h X hX
    exact ⟨hfin.toFinset, by simpa using hsub, by simpa [Finset.sup_id_eq_sSup] using hle⟩
  · intro h X hX
    obtain ⟨t, hsub, hle⟩ := h X hX
    exact ⟨t, hsub, t.finite_toSet, by simpa [Finset.sup_id_eq_sSup] using hle⟩

theorem algebraic_iff (L : Type*) [CompleteLattice L] : Algebraic L ↔ IsCompactlyGenerated L := by
  simp only [Algebraic, compact_iff, eq_comm (b := sSup _), ← isLUB_iff_sSup_eq]
  exact ⟨fun h ↦ ⟨h⟩, fun h ↦ h.exists_isLUB⟩

/-! ### Formations defined by sets of primes -/

/-- The finite groups whose order has all its prime divisors in `S`. -/
def F (S : Set Nat.Primes) : GroupClass.{u} where
  Mem G _ := Finite G ∧ ∀ p : Nat.Primes, (p : ℕ) ∣ Nat.card G → p ∈ S
  finite h := h.1
  iso e h := by
    have := h.1
    exact ⟨Finite.of_equiv _ e.toEquiv, by rw [← Nat.card_congr e.toEquiv]; exact h.2⟩

theorem F_isFormation (S : Set Nat.Primes) : IsFormation (F.{u} S) where
  trivial_mem := ⟨inferInstance, fun p hp ↦ (p.2.not_dvd_one (by simpa using hp)).elim⟩
  quotient G _ N _ h := by
    have := h.1
    exact ⟨inferInstance, fun p hp ↦ h.2 p (hp.trans N.card_quotient_dvd_card)⟩
  subdirect G _ _ N M _ _ hN hM := by
    refine ⟨inferInstance, fun p hp ↦ ?_⟩
    have hd : (N ⊓ M).index ∣ N.index * M.index := by
      rw [Subgroup.index_inf]
      exact mul_dvd_mul (N.relIndex_dvd_index_of_normal M) dvd_rfl
    rcases p.2.dvd_mul.mp (dvd_trans hp hd) with h | h
    · exact hN.2 p h
    · exact hM.2 p h

/-- `S ↦ F S` keeps and reflects inclusion. The cyclic group of order `p` separates. -/
theorem F_le_F {S T : Set Nat.Primes} : F.{u} S ≤ F.{u} T ↔ S ⊆ T := by
  refine ⟨fun h p hp ↦ ?_, fun h G _ hG ↦ ⟨hG.1, fun p hp ↦ h (hG.2 p hp)⟩⟩
  have : NeZero (p : ℕ) := ⟨p.2.ne_zero⟩
  have hcard : Nat.card (ULift.{u} (Multiplicative (ZMod p))) = p := by
    rw [Nat.card_congr Equiv.ulift]
    exact Nat.card_zmod p
  refine (h (ULift.{u} (Multiplicative (ZMod p))) ⟨inferInstance, fun q hq ↦ ?_⟩).2 p
    (by rw [hcard])
  rw [hcard, Nat.prime_dvd_prime_iff_eq q.2 p.2] at hq
  rwa [show q = p from Subtype.ext hq]

theorem F_univ : F.{u} Set.univ = allFinite :=
  le_antisymm (fun _ _ h ↦ h.1) fun _ _ h ↦ ⟨h, fun _ _ ↦ trivial⟩

/-- Every family of sets of primes that is closed under intersections (the empty intersection
being the set of all primes) gives a complete lattice of formations, with the class of all finite
groups on top. -/
theorem family_isComplete {M : Set (Set Nat.Primes)} (hM : ∀ A ⊆ M, ⋂₀ A ∈ M) :
    IsCompleteLatticeOfFormations (F.{u} '' M) where
  nonempty := ⟨_, Set.mem_image_of_mem _ (hM ∅ (Set.empty_subset _))⟩
  formation := by
    rintro _ ⟨S, _, rfl⟩
    exact F_isFormation S
  inter_mem A hA hAM := by
    refine ⟨⋂₀ (M ∩ F ⁻¹' A), hM _ Set.inter_subset_left, le_antisymm ?_ ?_⟩
    · intro G _ hG X hX
      obtain ⟨S, hS, rfl⟩ := hAM hX
      exact F_le_F.2 (Set.sInter_subset_of_mem (show S ∈ M ∩ F ⁻¹' A from ⟨hS, hX⟩)) G hG
    · intro G _ hG
      refine ⟨(inter A hA).finite hG, fun p hp S hS ↦ (hG _ hS.2).2 p hp⟩
  greatest := by
    refine ⟨_, Set.mem_image_of_mem _ (hM ∅ (Set.empty_subset _)), ?_⟩
    rintro _ ⟨S, _, rfl⟩
    exact F_le_F.2 (by simp)

/-- That lattice is isomorphic to the family of sets of primes, ordered by inclusion. -/
noncomputable def familyOrderIso (M : Set (Set Nat.Primes)) : M ≃o (F.{u} '' M) where
  toEquiv := Equiv.Set.image F M fun _ _ h ↦
    Set.Subset.antisymm (F_le_F.1 h.le) (F_le_F.1 h.ge)
  map_rel_iff' := F_le_F

/-- A family whose members other than the set of all primes are finite, and which contains every
finite set of primes that avoids a fixed finite set `E`, gives a non-algebraic lattice. Its only
compact element is the bottom. -/
theorem not_algebraic {M : Set (Set Nat.Primes)} (hM : ∀ A ⊆ M, ⋂₀ A ∈ M)
    (hfin : ∀ S ∈ M, S.Finite ∨ S = Set.univ) {E : Set Nat.Primes} (hE : E.Finite)
    (hmem : ∀ S : Set Nat.Primes, S.Finite → Disjoint S E → S ∈ M) :
    ¬ @Algebraic (F.{u} '' M) (family_isComplete hM).completeLattice := by
  let _ : CompleteLattice (F.{u} '' M) := (family_isComplete hM).completeLattice
  have hempty : ∅ ∈ M := hmem _ Set.finite_empty (Set.empty_disjoint _)
  have huniv : Set.univ ∈ M := by simpa using hM ∅ (Set.empty_subset _)
  let f (S : Set Nat.Primes) (hS : S ∈ M) : (F.{u} '' M) := ⟨F S, Set.mem_image_of_mem _ hS⟩
  have hf {S T : Set Nat.Primes} (hS : S ∈ M) (hT : T ∈ M) : f S hS ≤ f T hT ↔ S ⊆ T := F_le_F
  -- A compact element is the bottom.
  have hcompact (S : Set Nat.Primes) (hS : S ∈ M) (hc : Compact (f S hS)) : S = ∅ := by
    by_contra hne
    obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr hne
    -- the classes of `q`-groups, for the primes `q` outside `E` and different from `p`
    let X : Set (F.{u} '' M) := {Y | ∃ q : Nat.Primes, q ∉ insert p E ∧ Y.1 = F {q}}
    have htop : f S hS ≤ sSup X := by
      obtain ⟨T, hT, hTe⟩ := (sSup X).2
      have hsub : (insert p E)ᶜ ⊆ T := by
        intro q hq
        have hqM : {q} ∈ M := hmem _ (Set.finite_singleton q)
          (Set.disjoint_singleton_left.2 fun h ↦ hq (Set.mem_insert_of_mem _ h))
        have h1 : f {q} hqM ≤ sSup X := le_sSup ⟨q, hq, rfl⟩
        have h2 : F.{u} {q} ≤ F T := hTe ▸ h1
        exact F_le_F.1 h2 rfl
      have hTuniv : T = Set.univ := by
        refine (hfin T hT).resolve_left fun h ↦ ?_
        exact (hE.insert p).infinite_compl (h.subset hsub)
      have h3 : F.{u} S ≤ (sSup X).1 := by
        rw [← hTe, hTuniv]
        exact F_le_F.2 (Set.subset_univ S)
      exact h3
    obtain ⟨X₁, hX₁, hX₁fin, hle⟩ := hc X htop
    -- finitely many of them lie in one member of the family that avoids `p`
    let T : Set Nat.Primes := {q | q ∉ insert p E ∧ ∃ Y ∈ X₁, Y.1 = F.{u} {q}}
    have hTfin : T.Finite := by
      refine Set.Finite.of_finite_image (f := fun q ↦ F.{u} {q})
        ((hX₁fin.image Subtype.val).subset ?_) ?_
      · rintro _ ⟨q, ⟨_, Y, hY, hYq⟩, rfl⟩
        exact ⟨Y, hY, hYq⟩
      · intro q _ r _ hqr
        exact F_le_F.1 (le_of_eq hqr) rfl
    have hTM : T ∈ M := hmem T hTfin
      (Set.disjoint_left.2 fun q hq h ↦ hq.1 (Set.mem_insert_of_mem _ h))
    have hbound : sSup X₁ ≤ f T hTM := by
      refine sSup_le fun Y hY ↦ ?_
      obtain ⟨q, hq, hYq⟩ := hX₁ hY
      have h4 : F.{u} {q} ≤ F T := F_le_F.2 (Set.singleton_subset_iff.2 ⟨hq, Y, hY, hYq⟩)
      have h5 : Y.1 ≤ F.{u} T := hYq ▸ h4
      exact h5
    exact ((hf hS hTM).1 (hle.trans hbound) hp).1 (Set.mem_insert p E)
  intro halg
  obtain ⟨C, hC, hCsup⟩ := halg (f Set.univ huniv)
  have hle : f Set.univ huniv ≤ f ∅ hempty := by
    rw [hCsup]
    refine sSup_le ?_
    rintro ⟨_, S, hS, rfl⟩ hSC
    have := hcompact S hS (hC _ hSC)
    exact (hf hS hempty).2 this.subset
  exact (hf huniv hempty).1 hle (Set.mem_univ ⟨2, Nat.prime_two⟩)

/-- The primes 2, 3 and 5. -/
def p2 : Nat.Primes := ⟨2, by norm_num⟩
@[inherit_doc p2] def p3 : Nat.Primes := ⟨3, by norm_num⟩
@[inherit_doc p2] def p5 : Nat.Primes := ⟨5, by norm_num⟩

@[simp] theorem p2_ne_p3 : p2 ≠ p3 := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
@[simp] theorem p2_ne_p5 : p2 ≠ p5 := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
@[simp] theorem p3_ne_p5 : p3 ≠ p5 := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
@[simp] theorem p3_ne_p2 : p3 ≠ p2 := p2_ne_p3.symm
@[simp] theorem p5_ne_p2 : p5 ≠ p2 := p2_ne_p5.symm
@[simp] theorem p5_ne_p3 : p5 ≠ p3 := p3_ne_p5.symm

/-- A family that contains `∅`, `{2}`, `{2, 3}`, `{5}`, and in which every member with `2` and `5`
also has `3`, gives a non-modular lattice. -/
theorem not_modular {M : Set (Set Nat.Primes)} (hM : ∀ A ⊆ M, ⋂₀ A ∈ M) (h2 : {p2} ∈ M)
    (h23 : {p2, p3} ∈ M) (h5 : {p5} ∈ M) (h : ∀ S ∈ M, p2 ∈ S → p5 ∈ S → p3 ∈ S) :
    ¬ @IsModularLattice (F.{u} '' M) (family_isComplete hM).completeLattice.toLattice := by
  let _ : CompleteLattice (F.{u} '' M) := (family_isComplete hM).completeLattice
  intro hmod
  let f (S : Set Nat.Primes) (hS : S ∈ M) : (F.{u} '' M) := ⟨F S, Set.mem_image_of_mem _ hS⟩
  have hf {S T : Set Nat.Primes} (hS : S ∈ M) (hT : T ∈ M) : f S hS ≤ f T hT ↔ S ⊆ T := F_le_F
  have hle : f _ h2 ≤ f _ h23 := (hf h2 h23).2 (by simp)
  have hmodular := hmod.sup_inf_le_assoc_of_le (f _ h5) hle
  -- the join of `F {2}` and `F {5}` contains `F {2, 3}`
  have hjoin : f _ h23 ≤ f _ h2 ⊔ f _ h5 := by
    obtain ⟨T, hT, hTe⟩ := (f _ h2 ⊔ f _ h5).2
    have a2 : F.{u} {p2} ≤ F T := hTe ▸ (le_sup_left : f _ h2 ≤ f _ h2 ⊔ f _ h5)
    have a5 : F.{u} {p5} ≤ F T := hTe ▸ (le_sup_right : f _ h5 ≤ f _ h2 ⊔ f _ h5)
    have m2 : p2 ∈ T := F_le_F.1 a2 rfl
    have m5 : p5 ∈ T := F_le_F.1 a5 rfl
    have a23 : F.{u} {p2, p3} ≤ (f _ h2 ⊔ f _ h5).1 := by
      rw [← hTe]
      refine F_le_F.2 ?_
      rintro q (rfl | rfl)
      · exact m2
      · exact h T hT m2 m5
    exact a23
  -- the meet of `F {5}` and `F {2, 3}` is contained in `F {2}`
  have hmeet : f _ h5 ⊓ f _ h23 ≤ f _ h2 := by
    obtain ⟨T, hT, hTe⟩ := (f _ h5 ⊓ f _ h23).2
    have b5 : F.{u} T ≤ F {p5} := hTe ▸ (inf_le_left : f _ h5 ⊓ f _ h23 ≤ f _ h5)
    have b23 : F.{u} T ≤ F {p2, p3} := hTe ▸ (inf_le_right : f _ h5 ⊓ f _ h23 ≤ f _ h23)
    have a : (f _ h5 ⊓ f _ h23).1 ≤ F.{u} {p2} := by
      rw [← hTe]
      refine F_le_F.2 fun q hq ↦ ?_
      have e5 : q = p5 := F_le_F.1 b5 hq
      have e23 := F_le_F.1 b23 hq
      subst e5
      simp at e23
    exact a
  have hbad : f _ h23 ≤ f _ h2 :=
    (le_inf hjoin le_rfl).trans (hmodular.trans (sup_le le_rfl hmeet))
  have := (hf h23 h2).1 hbad (show p3 ∈ ({p2, p3} : Set Nat.Primes) by simp)
  simp at this

/-! ### The three families -/

/-- The finite sets of primes and the set of all primes (Kinyon and Urban, part a). -/
def finiteFamily : Set (Set Nat.Primes) := {S | S.Finite ∨ S = Set.univ}

/-- Five sets of primes that form a pentagon (Kinyon and Urban, part b). -/
def pentagonFamily : Set (Set Nat.Primes) := {∅, {p2}, {p2, p3}, {p5}, Set.univ}

/-- The members of `finiteFamily` that contain `3` if they contain `2` and `5`. -/
def bothFamily : Set (Set Nat.Primes) :=
  {S | (S.Finite ∨ S = Set.univ) ∧ (p2 ∈ S → p5 ∈ S → p3 ∈ S)}

theorem finiteFamily_sInter : ∀ A ⊆ finiteFamily, ⋂₀ A ∈ finiteFamily := by
  intro A hA
  by_cases h : ∃ S ∈ A, S.Finite
  · obtain ⟨S, hS, hSfin⟩ := h
    exact Or.inl (hSfin.subset (Set.sInter_subset_of_mem hS))
  · push Not at h
    exact Or.inr (Set.sInter_eq_univ.2 fun S hS ↦ (hA hS).resolve_left (h S hS))

theorem bothFamily_sInter : ∀ A ⊆ bothFamily, ⋂₀ A ∈ bothFamily := fun A hA ↦
  ⟨finiteFamily_sInter A fun _ hS ↦ (hA hS).1,
    fun h2 h5 S hS ↦ (hA hS).2 (h2 S hS) (h5 S hS)⟩

theorem pentagonFamily_sInter : ∀ A ⊆ pentagonFamily, ⋂₀ A ∈ pentagonFamily := by
  have hinf : InfClosed pentagonFamily := by
    simp only [InfClosed, pentagonFamily, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro _ (rfl | rfl | rfl | rfl | rfl) _ (rfl | rfl | rfl | rfl | rfl) <;>
      simp [Set.ext_iff]
  have hfin : pentagonFamily.Finite := by simp [pentagonFamily]
  intro A hA
  exact hinf.sInf_mem (hfin.subset hA) (by simp [pentagonFamily]) hA

/-! ### Answers -/

/-- **Kourovka 18.92 a), with the lattice of Kinyon and Urban.** -/
theorem finiteFamily_not_algebraic :
    ¬ @Algebraic (F.{u} '' finiteFamily) (family_isComplete finiteFamily_sInter).completeLattice :=
  not_algebraic finiteFamily_sInter (fun _ h ↦ h) Set.finite_empty fun _ h _ ↦ Or.inl h

/-- **Kourovka 18.92 b), with the lattice of Kinyon and Urban.** -/
theorem pentagonFamily_not_modular :
    ¬ @IsModularLattice (F.{u} '' pentagonFamily)
      (family_isComplete pentagonFamily_sInter).completeLattice.toLattice := by
  refine not_modular pentagonFamily_sInter (by simp [pentagonFamily]) (by simp [pentagonFamily])
    (by simp [pentagonFamily]) ?_
  rintro S (rfl | rfl | rfl | rfl | rfl) <;> simp

/-- **Kourovka 18.92 a) and b) with one lattice**, whose largest element is the class of all finite
groups. -/
theorem kourovka_18_92 :
    ∃ (θ : Set GroupClass.{u}) (h : IsCompleteLatticeOfFormations θ), allFinite ∈ θ ∧
      ¬ @Algebraic θ h.completeLattice ∧ ¬ @IsModularLattice θ h.completeLattice.toLattice := by
  refine ⟨F '' bothFamily, family_isComplete bothFamily_sInter, ?_, ?_, ?_⟩
  · exact ⟨Set.univ, ⟨Or.inr rfl, fun _ _ ↦ trivial⟩, F_univ⟩
  · refine not_algebraic bothFamily_sInter (fun _ h ↦ h.1) (E := {p2}) (Set.finite_singleton _) ?_
    exact fun S hS hd ↦ ⟨Or.inl hS, fun h ↦ (Set.disjoint_singleton_right.1 hd h).elim⟩
  · refine not_modular bothFamily_sInter ?_ ?_ ?_ (fun _ h ↦ h.2) <;>
      exact ⟨Or.inl (by simp), by simp⟩

/-- a) There is a non-algebraic complete lattice of formations of finite groups. -/
theorem kourovka_18_92_a :
    ∃ (θ : Set GroupClass.{u}) (h : IsCompleteLatticeOfFormations θ),
      ¬ @Algebraic θ h.completeLattice :=
  let ⟨θ, h, _, ha, _⟩ := kourovka_18_92.{u}
  ⟨θ, h, ha⟩

/-- b) There is a non-modular complete lattice of formations of finite groups. -/
theorem kourovka_18_92_b :
    ∃ (θ : Set GroupClass.{u}) (h : IsCompleteLatticeOfFormations θ),
      ¬ @IsModularLattice θ h.completeLattice.toLattice :=
  let ⟨θ, h, _, _, hb⟩ := kourovka_18_92.{u}
  ⟨θ, h, hb⟩

end Kourovka1892
