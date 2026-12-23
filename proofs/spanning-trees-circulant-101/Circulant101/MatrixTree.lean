module

public import Mathlib

@[expose] public section

/-!
# The matrix-tree theorem (Kirchhoff), at an arbitrary root

`SimpleGraph.lapMatrix` is Mathlib's Laplacian. We replace the row of a root `r` by the unit
vector `e_r` and show that the determinant is the number of spanning trees.
A spanning tree of `G` is a graph `T` on the same vertex set with `T ≤ G` and `T.IsTree`.
-/

open Finset Matrix

namespace Circulant101

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number of spanning trees of `G`. -/
noncomputable def numSpanningTrees {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card {T : SimpleGraph V // T ≤ G ∧ T.IsTree}

/-- `f` leads every vertex to the root `r`. -/
def Reaches (f : V → V) (r : V) : Prop := ∀ v, ∃ k : ℕ, f^[k] v = r

/-- The graph of the parent function `f`. -/
def parentGraph (f : V → V) (r : V) : SimpleGraph V :=
  SimpleGraph.fromRel fun v u => v ≠ r ∧ f v = u

/-- The matrix with row `e_r` at the root and `e_v - e_{f v}` elsewhere. -/
def parentMatrix (f : V → V) (r : V) : Matrix V V ℤ := fun v =>
  if v = r then Pi.single r 1 else Pi.single v 1 - Pi.single (f v) 1

section det

variable {f : V → V} {r : V}

theorem det_parentMatrix_of_reaches (h : Reaches f r) : (parentMatrix f r).det = 1 := by
  classical
  let d : V → ℕ := fun v => Nat.find (h v)
  have hd : ∀ v, v ≠ r → d (f v) < d v := by
    intro v hv
    have h1 : f^[d v] v = r := Nat.find_spec (h v)
    have h0 : d v ≠ 0 := by
      intro h0
      rw [h0] at h1
      exact hv h1
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
    rw [hm, Function.iterate_succ_apply] at h1
    have : d (f v) ≤ m := Nat.find_min' (h (f v)) h1
    omega
  have hentry : ∀ v u, v ≠ u → d v ≤ d u → parentMatrix f r v u = 0 := by
    intro v u hvu hle
    by_cases hv : v = r
    · subst hv
      simp [parentMatrix, hvu.symm]
    · have h2 : u ≠ f v := by
        rintro rfl
        exact absurd (hd v hv) (by omega)
      simp [parentMatrix, hv, hvu.symm, h2]
  have hdiag : ∀ v, parentMatrix f r v v = 1 := by
    intro v
    by_cases hv : v = r
    · subst hv; simp [parentMatrix]
    · have h2 : v ≠ f v := by
        intro h2
        have := hd v hv
        rw [← h2] at this
        omega
      simp [parentMatrix, hv, h2]
  have hT : BlockTriangular (parentMatrix f r) (fun v => OrderDual.toDual (d v)) := by
    intro v u hlt
    have hlt' : d v < d u := hlt
    exact hentry v u (by rintro rfl; omega) hlt'.le
  rw [hT.det]
  refine prod_eq_one fun a _ => ?_
  have : (parentMatrix f r).toSquareBlock (fun v => OrderDual.toDual (d v)) a = 1 := by
    ext ⟨v, hv⟩ ⟨u, hu⟩
    by_cases huv : v = u
    · subst huv; simp [toSquareBlock, toSquareBlockProp, toBlock, hdiag]
    · have : d v = d u := by
        have := hv.trans hu.symm
        simpa using this
      simp [toSquareBlock, toSquareBlockProp, toBlock, huv,
        hentry v u huv this.le]
  rw [this, det_one]

theorem det_parentMatrix_of_not_reaches (hr : f r = r) (h : ¬ Reaches f r) :
    (parentMatrix f r).det = 0 := by
  classical
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  simp only [Reaches, not_forall] at h
  obtain ⟨v₀, hv₀⟩ := h
  refine ⟨fun v => if ∃ k : ℕ, f^[k] v = r then 0 else 1, ?_, ?_⟩
  · intro h0
    have := congrFun h0 v₀
    simp [hv₀] at this
  · have key : ∀ v, v ≠ r → ((∃ k : ℕ, f^[k] v = r) ↔ ∃ k : ℕ, f^[k] (f v) = r) := by
      intro v hv
      constructor
      · rintro ⟨k, hk⟩
        cases k with
        | zero => exact absurd hk hv
        | succ m => exact ⟨m, by rwa [Function.iterate_succ_apply] at hk⟩
      · rintro ⟨k, hk⟩
        exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩
    funext v
    by_cases hv : v = r
    · subst hv
      have : ∃ k : ℕ, f^[k] v = v := ⟨0, rfl⟩
      simp [parentMatrix, Matrix.mulVec, this]
    · have h3 := key v hv
      simp only [parentMatrix, Matrix.mulVec, hv, ite_false, sub_dotProduct, single_dotProduct,
        one_mul, Pi.zero_apply]
      by_cases h4 : ∃ k : ℕ, f^[k] v = r
      · rw [ite_eq_left h4, ite_eq_left (h3.1 h4), sub_zero]
      · rw [ite_eq_right h4, ite_eq_right (fun h5 => h4 (h3.2 h5)), sub_self]

end det

section trees

variable {f g : V → V} {r : V}

omit [Fintype V] [DecidableEq V] in
theorem parentGraph_adj {v u : V} :
    (parentGraph f r).Adj v u ↔ v ≠ u ∧ ((v ≠ r ∧ f v = u) ∨ (u ≠ r ∧ f u = v)) := by
  simp [parentGraph]

omit [Fintype V] [DecidableEq V] in
theorem Reaches.ne (h : Reaches f r) {v : V} (hv : v ≠ r) : f v ≠ v := by
  intro h1
  obtain ⟨k, hk⟩ := h v
  rw [Function.iterate_fixed h1] at hk
  exact hv hk

omit [Fintype V] [DecidableEq V] in
theorem parentGraph_adj_parent (h : Reaches f r) {v : V} (hv : v ≠ r) :
    (parentGraph f r).Adj v (f v) :=
  parentGraph_adj.2 ⟨(h.ne hv).symm, Or.inl ⟨hv, rfl⟩⟩

theorem parentGraph_connected (h : Reaches f r) : (parentGraph f r).Connected := by
  have h1 : ∀ k : ℕ, ∀ v, f^[k] v = r → (parentGraph f r).Reachable v r := by
    intro k
    induction k with
    | zero => rintro v rfl; exact SimpleGraph.Reachable.refl _
    | succ m ih =>
      intro v hv
      by_cases hvr : v = r
      · subst hvr; exact SimpleGraph.Reachable.refl _
      · rw [Function.iterate_succ_apply] at hv
        exact (parentGraph_adj_parent h hvr).reachable.trans (ih _ hv)
  have h2 : ∀ v, (parentGraph f r).Reachable v r := fun v => by
    obtain ⟨k, hk⟩ := h v
    exact h1 k v hk
  have : Nonempty V := ⟨r⟩
  exact ⟨fun v u => (h2 v).trans (h2 u).symm⟩

theorem parentGraph_isTree (h : Reaches f r) : (parentGraph f r).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨parentGraph_connected h, le_antisymm ?_
    (parentGraph_connected h).card_vert_le_card_edgeSet_add_one⟩
  have hsub : (parentGraph f r).edgeSet ⊆
      ((univ.erase r).image fun v => s(v, f v) : Finset (Sym2 V)) := by
    intro e
    induction e with
    | _ v u =>
      rw [SimpleGraph.mem_edgeSet, parentGraph_adj]
      rintro ⟨_, ⟨hv, rfl⟩ | ⟨hu, rfl⟩⟩
      · simpa using ⟨v, hv, Or.inl ⟨rfl, rfl⟩⟩
      · simpa using ⟨u, hu, Or.inr ⟨rfl, rfl⟩⟩
  have h1 : Nat.card (parentGraph f r).edgeSet ≤ (univ.erase r).card := by
    refine le_trans (Nat.card_mono (Finset.finite_toSet _) hsub) ?_
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    exact card_image_le
  rw [card_erase_of_mem (mem_univ r), card_univ] at h1
  have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨r⟩
  rw [Nat.card_eq_fintype_card (α := V)]
  omega

theorem parentGraph_injective (hf : Reaches f r) (hg : Reaches g r) (hfr : f r = r)
    (hgr : g r = r) (h : parentGraph f r = parentGraph g r) : f = g := by
  have key : ∀ k : ℕ, ∀ v, f^[k] v = r → f v = g v := by
    intro k
    induction k with
    | zero => rintro v rfl; exact hfr.trans hgr.symm
    | succ m ih =>
      intro v hv
      by_cases hvr : v = r
      · subst hvr; exact hfr.trans hgr.symm
      rw [Function.iterate_succ_apply] at hv
      have h1 := ih _ hv
      have h2 := parentGraph_adj_parent hf hvr
      rw [h, parentGraph_adj] at h2
      rcases h2 with ⟨_, ⟨_, h3⟩ | ⟨h4, h5⟩⟩
      · exact h3.symm
      · -- `f (f v) = v`, a 2-cycle that never meets the root
        exfalso
        have h6 : f (f v) = v := h1.trans h5
        have h7 : ∀ j : ℕ, f^[j] v = v ∨ f^[j] v = f v := by
          intro j
          induction j with
          | zero => exact Or.inl rfl
          | succ j ihj =>
            rw [Function.iterate_succ_apply']
            rcases ihj with h8 | h8
            · exact Or.inr (by rw [h8])
            · exact Or.inl (by rw [h8, h6])
        obtain ⟨j, hj⟩ := hf v
        rcases h7 j with h8 | h8
        · exact hvr (h8.symm.trans hj)
        · exact h4 (h8.symm.trans hj)
  funext v
  obtain ⟨k, hk⟩ := hf v
  exact key k v hk

theorem exists_parent {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    ∃ f : V → V, f r = r ∧ (∀ v, v ≠ r → T.Adj v (f v)) ∧ Reaches f r ∧ parentGraph f r = T := by
  classical
  have h1 : ∀ v, v ≠ r → ∃ u, T.Adj v u ∧ T.dist u r < T.dist v r := by
    intro v hv
    obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist v r
    cases p with
    | nil => exact absurd rfl hv
    | cons hadj q =>
      refine ⟨_, hadj, ?_⟩
      have := SimpleGraph.dist_le q
      rw [SimpleGraph.Walk.length_cons] at hp
      omega
  choose! F hF using h1
  let f : V → V := fun v => if v = r then r else F v
  have hfr : f r = r := by simp [f]
  have hfv : ∀ v, v ≠ r → f v = F v := fun v hv => by simp [f, hv]
  have hreach : Reaches f r := by
    have : ∀ n : ℕ, ∀ v, T.dist v r ≤ n → ∃ k : ℕ, f^[k] v = r := by
      intro n
      induction n with
      | zero =>
        intro v hv
        exact ⟨0, (hT.connected.dist_eq_zero_iff).1 (Nat.le_zero.1 hv)⟩
      | succ m ih =>
        intro v hv
        by_cases hvr : v = r
        · exact ⟨0, hvr⟩
        · obtain ⟨k, hk⟩ := ih (f v) (by have := (hF v hvr).2; rw [hfv v hvr]; omega)
          exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩
    exact fun v => this _ v le_rfl
  have hadj : ∀ v, v ≠ r → T.Adj v (f v) := fun v hv => by rw [hfv v hv]; exact (hF v hv).1
  refine ⟨f, hfr, hadj, hreach, ?_⟩
  have hle : parentGraph f r ≤ T := by
    intro v u hvu
    rcases parentGraph_adj.1 hvu with ⟨_, ⟨hv, rfl⟩ | ⟨hu, rfl⟩⟩
    · exact hadj v hv
    · exact (hadj u hu).symm
  have hc1 := (SimpleGraph.isTree_iff_connected_and_card.1 (parentGraph_isTree hreach)).2
  have hc2 := (SimpleGraph.isTree_iff_connected_and_card.1 hT).2
  have h3 : (parentGraph f r).edgeSet = T.edgeSet := by
    refine Set.eq_of_subset_of_ncard_le (SimpleGraph.edgeSet_mono hle) ?_ (Set.toFinite _)
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    omega
  exact SimpleGraph.edgeSet_injective h3

end trees

/-- The choices of a parent for every vertex other than the root. -/
def parentChoices (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) : Finset (V → V) :=
  Fintype.piFinset fun v => if v = r then {r} else G.neighborFinset v

theorem mem_parentChoices {G : SimpleGraph V} [DecidableRel G.Adj] {r : V} {f : V → V} :
    f ∈ parentChoices G r ↔ f r = r ∧ ∀ v, v ≠ r → G.Adj v (f v) := by
  simp only [parentChoices, Fintype.mem_piFinset]
  constructor
  · intro h
    refine ⟨by simpa using h r, fun v hv => by simpa [hv] using h v⟩
  · rintro ⟨h1, h2⟩ v
    by_cases hv : v = r
    · subst hv; simp [h1]
    · simpa [hv] using h2 v hv

/-- **Matrix-tree theorem.** -/
theorem det_updateRow_lapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    ((G.lapMatrix ℤ).updateRow r (Pi.single r 1)).det = numSpanningTrees G := by
  classical
  have hrow : (G.lapMatrix ℤ).updateRow r (Pi.single r 1) = fun v =>
      ∑ u ∈ (if v = r then {r} else G.neighborFinset v),
        (if v = r then (Pi.single r 1 : V → ℤ) else Pi.single v 1 - Pi.single u 1) := by
    funext v
    by_cases hv : v = r
    · subst hv; simp
    · rw [updateRow_ne hv]
      simp only [hv, ite_false]
      funext u
      simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply, diagonal_apply,
        SimpleGraph.adjMatrix_apply, Finset.sum_apply, Pi.sub_apply, Pi.single_apply,
        sum_sub_distrib, sum_const, SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
      · by_cases h : v = u
        · simp [h]
        · simp [h, Ne.symm h]
      · simp
  have hdet : ((G.lapMatrix ℤ).updateRow r (Pi.single r 1)).det =
      ∑ f ∈ parentChoices G r, (parentMatrix f r).det := by
    rw [hrow]
    have := (Matrix.detRowAlternating (n := V) (R := ℤ)).toMultilinearMap.map_sum_finset
      (fun v u => if v = r then (Pi.single r 1 : V → ℤ) else Pi.single v 1 - Pi.single u 1)
      (fun v => if v = r then {r} else G.neighborFinset v)
    exact this
  have hval : ∀ f ∈ parentChoices G r,
      (parentMatrix f r).det = if Reaches f r then 1 else 0 := by
    intro f hf
    split_ifs with h
    · exact det_parentMatrix_of_reaches h
    · exact det_parentMatrix_of_not_reaches (mem_parentChoices.1 hf).1 h
  rw [hdet, sum_congr rfl hval, sum_boole, numSpanningTrees]
  congr 1
  have e : {f // f ∈ (parentChoices G r).filter fun f => Reaches f r} ≃
      {T : SimpleGraph V // T ≤ G ∧ T.IsTree} := by
    refine Equiv.ofBijective (fun f => ⟨parentGraph f.1 r, ?_, ?_⟩) ⟨?_, ?_⟩
    · obtain ⟨h1, _⟩ := mem_filter.1 f.2
      have h2 := (mem_parentChoices.1 h1).2
      intro v u hvu
      rcases parentGraph_adj.1 hvu with ⟨_, ⟨hv, h3⟩ | ⟨hu, h3⟩⟩
      · rw [← h3]; exact h2 v hv
      · rw [← h3]; exact (h2 u hu).symm
    · exact parentGraph_isTree (mem_filter.1 f.2).2
    · intro f g hfg
      have h1 := mem_filter.1 f.2
      have h2 := mem_filter.1 g.2
      exact Subtype.ext (parentGraph_injective h1.2 h2.2 (mem_parentChoices.1 h1.1).1
        (mem_parentChoices.1 h2.1).1 (congrArg Subtype.val hfg))
    · rintro ⟨T, hTG, hT⟩
      obtain ⟨f, h1, h2, h3, h4⟩ := exists_parent hT r
      exact ⟨⟨f, mem_filter.2 ⟨mem_parentChoices.2 ⟨h1, fun v hv => hTG (h2 v hv)⟩, h3⟩⟩,
        Subtype.ext h4⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

end Circulant101
