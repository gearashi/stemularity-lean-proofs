module

public import Mathlib

@[expose] public section

/-!
# Steiner triple systems on 15 points, isomorphism, Pasch switches, the switch graph

Definitions used in the statement of the main theorem, and their first properties.
-/

namespace STS15

/-- A Steiner triple system on the 15 points `Fin 15`: a set of 3-element blocks such that
every two distinct points lie together in exactly one block. -/
@[ext] structure STS where
  blocks : Finset (Finset (Fin 15))
  card_three : ∀ B ∈ blocks, B.card = 3
  pair : ∀ x y : Fin 15, x ≠ y → ∃! B, B ∈ blocks ∧ x ∈ B ∧ y ∈ B

/-- Two systems are isomorphic when a permutation of the 15 points maps one block set onto
the other. -/
def Iso (S S' : STS) : Prop :=
  ∃ σ : Equiv.Perm (Fin 15), S'.blocks = S.blocks.image (fun B => B.image σ)

/-- `S'` arises from `S` by one Pasch switch: `S` contains the Pasch configuration
`abc, ade, fbd, fce` on six distinct points, and `S'` is `S` with these four blocks replaced by
`abd, ace, fbc, fde`. -/
def PaschSwitch (S S' : STS) : Prop :=
  ∃ a b c d e f : Fin 15, [a, b, c, d, e, f].Nodup ∧
    {a, b, c} ∈ S.blocks ∧ {a, d, e} ∈ S.blocks ∧ {f, b, d} ∈ S.blocks ∧ {f, c, e} ∈ S.blocks ∧
    S'.blocks = (S.blocks \ {{a, b, c}, {a, d, e}, {f, b, d}, {f, c, e}}) ∪
      {{a, b, d}, {a, c, e}, {f, b, c}, {f, d, e}}

/-- `S` contains no Pasch configuration. -/
def AntiPasch (S : STS) : Prop :=
  ¬ ∃ a b c d e f : Fin 15, [a, b, c, d, e, f].Nodup ∧
    {a, b, c} ∈ S.blocks ∧ {a, d, e} ∈ S.blocks ∧ {f, b, d} ∈ S.blocks ∧ {f, c, e} ∈ S.blocks

theorem image_image' (s : Finset (Finset (Fin 15))) (σ τ : Equiv.Perm (Fin 15)) :
    (s.image (fun B => B.image σ)).image (fun B => B.image τ) =
      s.image (fun B => B.image (σ.trans τ)) := by
  rw [Finset.image_image]
  apply Finset.image_congr
  intro B _
  simp [Finset.image_image]

theorem image_refl' (s : Finset (Finset (Fin 15))) :
    s.image (fun B => B.image (Equiv.refl (Fin 15))) = s := by
  simp

theorem Iso.refl (S : STS) : Iso S S := ⟨Equiv.refl _, (image_refl' _).symm⟩

theorem Iso.symm {S S' : STS} (h : Iso S S') : Iso S' S := by
  obtain ⟨σ, h⟩ := h
  refine ⟨σ.symm, ?_⟩
  rw [h, image_image', Equiv.self_trans_symm, image_refl']

theorem Iso.trans {S S' S'' : STS} (h : Iso S S') (h' : Iso S' S'') : Iso S S'' := by
  obtain ⟨σ, h⟩ := h
  obtain ⟨τ, h'⟩ := h'
  exact ⟨σ.trans τ, by rw [h', h, image_image']⟩

instance isoSetoid : Setoid STS := ⟨Iso, Iso.refl, Iso.symm, Iso.trans⟩

/-- The isomorphism classes of Steiner triple systems of order 15. -/
abbrev IsoClass : Type := Quotient isoSetoid

/-- The Pasch-switch graph on the isomorphism classes: two different classes are joined when
some Pasch switch turns a member of one into a member of the other. -/
def switchGraph : SimpleGraph IsoClass :=
  SimpleGraph.fromRel fun p q => ∃ S S' : STS, ⟦S⟧ = p ∧ ⟦S'⟧ = q ∧ PaschSwitch S S'

/-! ### Triples -/

/-- `x, y, z` form a block. -/
def Tri (S : STS) (x y z : Fin 15) : Prop := ({x, y, z} : Finset (Fin 15)) ∈ S.blocks

theorem Tri.ne {S : STS} {x y z : Fin 15} (h : Tri S x y z) : x ≠ y ∧ x ≠ z ∧ y ≠ z :=
  Finset.card_eq_three.mp (S.card_three _ h) |> fun ⟨_, _, _, _⟩ => by
    have h3 := S.card_three _ h
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
    · have : ({x, x, z} : Finset (Fin 15)).card ≤ 2 := by
        rw [Finset.insert_idem]; exact Finset.card_le_two
      omega
    · have : ({x, y, x} : Finset (Fin 15)).card ≤ 2 := by
        rw [Finset.pair_comm y x, Finset.insert_idem]; exact Finset.card_le_two
      omega
    · have : ({x, y, y} : Finset (Fin 15)).card ≤ 2 := by
        rw [Finset.pair_eq_singleton]; exact Finset.card_le_two
      omega

theorem Tri.swap {S : STS} {x y z : Fin 15} (h : Tri S x y z) : Tri S y x z := by
  unfold Tri at *; rwa [Finset.insert_comm]

theorem Tri.rot {S : STS} {x y z : Fin 15} (h : Tri S x y z) : Tri S x z y := by
  unfold Tri at *; rwa [Finset.pair_comm z y]

theorem Tri.unique {S : STS} {x y z w : Fin 15} (h : Tri S x y z) (h' : Tri S x y w) : z = w := by
  have hn := h.ne
  have hn' := h'.ne
  have := (S.pair x y hn.1).unique ⟨h, by simp, by simp⟩ ⟨h', by simp, by simp⟩
  have hz : z ∈ ({x, y, w} : Finset (Fin 15)) := by rw [← this]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · exact absurd rfl hn.2.1
  · exact absurd rfl hn.2.2
  · rfl

theorem exists_of_mem {S : STS} {B : Finset (Fin 15)} (hB : B ∈ S.blocks) {x y : Fin 15}
    (hxy : x ≠ y) (hx : x ∈ B) (hy : y ∈ B) : ∃ z, B = {x, y, z} := by
  have h3 := S.card_three B hB
  have hsub : ({x, y} : Finset (Fin 15)) ⊆ B := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  have hc : (B \ {x, y}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, h3, Finset.card_pair hxy]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc
  refine ⟨z, ?_⟩
  have : B = {x, y} ∪ (B \ {x, y}) := by rw [Finset.union_sdiff_of_subset hsub]
  rw [this, hz]
  ext u; simp

theorem Tri.exists {S : STS} {x y : Fin 15} (h : x ≠ y) : ∃ z, Tri S x y z := by
  obtain ⟨B, ⟨hB, hx, hy⟩, _⟩ := S.pair x y h
  obtain ⟨z, rfl⟩ := exists_of_mem hB h hx hy
  exact ⟨z, hB⟩

/-- A system all of whose blocks belong to another system is equal to it. -/
theorem blocks_eq_of_subset {S S' : STS} (h : S.blocks ⊆ S'.blocks) : S.blocks = S'.blocks := by
  refine Finset.Subset.antisymm h ?_
  intro B hB
  have h3 := S'.card_three B hB
  obtain ⟨x, y, z, hxy, _, _, rfl⟩ := Finset.card_eq_three.mp h3
  obtain ⟨w, hw⟩ := Tri.exists (S := S) hxy
  have : z = w := Tri.unique (S := S') hB (h hw)
  rw [this]; exact hw

theorem card_blocks (S : STS) : S.blocks.card = 35 := by
  have h1 : (Finset.univ : Finset (Fin 15)).offDiag = S.blocks.biUnion Finset.offDiag := by
    ext ⟨x, y⟩
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro h
      obtain ⟨B, ⟨hB, hx, hy⟩, _⟩ := S.pair x y h
      exact ⟨B, hB, hx, hy, h⟩
    · rintro ⟨B, _, _, _, h⟩; exact h
  have h2 : (S.blocks.biUnion Finset.offDiag).card = ∑ B ∈ S.blocks, B.offDiag.card := by
    apply Finset.card_biUnion
    intro B hB C hC hBC
    change Disjoint B.offDiag C.offDiag
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h h'
    simp only [Finset.mem_offDiag] at h h'
    exact hBC ((S.pair x y h.2.2).unique ⟨hB, h.1, h.2.1⟩ ⟨hC, h'.1, h'.2.1⟩)
  have h3 : ∑ B ∈ S.blocks, B.offDiag.card = ∑ B ∈ S.blocks, 6 := by
    apply Finset.sum_congr rfl
    intro B hB
    rw [Finset.offDiag_card, S.card_three B hB]
  have h4 : (Finset.univ : Finset (Fin 15)).offDiag.card = 210 := by
    rw [Finset.offDiag_card]; simp
  rw [h1, h2, h3, Finset.sum_const, smul_eq_mul] at h4
  omega

/-! ### Relabelling -/

theorem image_triple (σ : Equiv.Perm (Fin 15)) (x y z : Fin 15) :
    ({x, y, z} : Finset (Fin 15)).image σ = {σ x, σ y, σ z} := by
  simp [Finset.image_insert]

theorem image_inj' (σ : Equiv.Perm (Fin 15)) :
    Function.Injective (fun B : Finset (Fin 15) => B.image σ) :=
  Finset.image_injective σ.injective

/-- The system obtained by renaming the points with `σ`. -/
def relabel (S : STS) (σ : Equiv.Perm (Fin 15)) : STS where
  blocks := S.blocks.image (fun B => B.image σ)
  card_three := by
    intro B hB
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB
    rw [Finset.card_image_of_injective _ σ.injective, S.card_three C hC]
  pair := by
    intro x y hxy
    have hxy' : σ.symm x ≠ σ.symm y := fun h => hxy (σ.symm.injective h)
    obtain ⟨B, ⟨hB, hx, hy⟩, hu⟩ := S.pair _ _ hxy'
    refine ⟨B.image σ, ⟨Finset.mem_image_of_mem _ hB, ?_, ?_⟩, ?_⟩
    · exact Finset.mem_image.mpr ⟨_, hx, by simp⟩
    · exact Finset.mem_image.mpr ⟨_, hy, by simp⟩
    · rintro C ⟨hC, hx', hy'⟩
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC
      have : D = B := by
        apply hu D
        refine ⟨hD, ?_, ?_⟩
        · obtain ⟨u, hu, hu'⟩ := Finset.mem_image.mp hx'
          rw [← hu']; simpa using hu
        · obtain ⟨u, hu, hu'⟩ := Finset.mem_image.mp hy'
          rw [← hu']; simpa using hu
      rw [this]

theorem relabel_blocks (S : STS) (σ : Equiv.Perm (Fin 15)) :
    (relabel S σ).blocks = S.blocks.image (fun B => B.image σ) := rfl

theorem iso_relabel (S : STS) (σ : Equiv.Perm (Fin 15)) : Iso S (relabel S σ) := ⟨σ, rfl⟩

theorem iso_iff {S S' : STS} : Iso S S' ↔ ∃ σ, relabel S σ = S' := by
  constructor
  · rintro ⟨σ, h⟩; exact ⟨σ, STS.ext h.symm⟩
  · rintro ⟨σ, rfl⟩; exact iso_relabel S σ

theorem tri_relabel {S : STS} {σ : Equiv.Perm (Fin 15)} {x y z : Fin 15} :
    Tri (relabel S σ) (σ x) (σ y) (σ z) ↔ Tri S x y z := by
  unfold Tri
  rw [relabel_blocks, ← image_triple]
  constructor
  · intro h
    obtain ⟨C, hC, h'⟩ := Finset.mem_image.mp h
    rwa [← image_inj' σ h']
  · intro h; exact Finset.mem_image_of_mem _ h

theorem tri_relabel_symm {S : STS} {σ : Equiv.Perm (Fin 15)} {x y z : Fin 15} :
    Tri (relabel S σ.symm) x y z ↔ Tri S (σ x) (σ y) (σ z) := by
  have := tri_relabel (S := S) (σ := σ.symm) (x := σ x) (y := σ y) (z := σ z)
  simpa using this

theorem nodup_map (σ : Equiv.Perm (Fin 15)) {a b c d e f : Fin 15}
    (h : [a, b, c, d, e, f].Nodup) : [σ a, σ b, σ c, σ d, σ e, σ f].Nodup := by
  have := h.map σ.injective
  simpa using this

theorem PaschSwitch.relabel {S S' : STS} (h : PaschSwitch S S') (σ : Equiv.Perm (Fin 15)) :
    PaschSwitch (relabel S σ) (relabel S' σ) := by
  obtain ⟨a, b, c, d, e, f, hn, h1, h2, h3, h4, h5⟩ := h
  refine ⟨σ a, σ b, σ c, σ d, σ e, σ f, nodup_map σ hn, tri_relabel.mpr h1, tri_relabel.mpr h2,
    tri_relabel.mpr h3, tri_relabel.mpr h4, ?_⟩
  rw [relabel_blocks, relabel_blocks, h5, Finset.image_union,
    Finset.image_sdiff _ _ (image_inj' σ)]
  simp only [Finset.image_insert, Finset.image_singleton]

end STS15
