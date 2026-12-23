module

public import Mathlib

@[expose] public section

/-!
# Spanning trees as parent maps, and leaves as determinants

`G` is a finite simple graph and `r` a chosen vertex, the root. Orienting every edge of a spanning
tree towards `r` turns the tree into a parent map `f : V → V` with `f r = r`, `f v` a neighbour of
`v` for `v ≠ r`, and every vertex reaching `r` under iteration of `f`. Expanding a determinant row
by row counts exactly these maps (`card_reaches`). A vertex `v ≠ r` is a leaf of the tree exactly
when it is nobody's parent, so the trees in which `v` is a leaf are counted by the same determinant
with the edges into `v` removed. Their quotient is a determinant of size four (`leaf_ratio`), when
every vertex has at most four neighbours.
-/

open Finset SimpleGraph Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace GridLeaves

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every vertex reaches `r` under iteration of `f`. -/
def Reaches (r : V) (f : V → V) : Prop := ∀ v, ∃ k, f^[k] v = r

/-- `e_r` for the root row, `e_v - e_w` for every other row. -/
def rowV (r v w : V) : V → ℚ :=
  if v = r then Pi.single r 1 else Pi.single v 1 - Pi.single w 1

section Depth

variable {r : V} {f : V → V}

open Classical in
/-- Number of steps from `v` to the root. -/
noncomputable def depth (h : Reaches r f) (v : V) : ℕ := Nat.find (h v)

theorem depth_lt (h : Reaches r f) {v : V} (hv : v ≠ r) : depth h (f v) < depth h v := by
  classical
  have h1 : f^[depth h v] v = r := Nat.find_spec (h v)
  obtain ⟨j, hj⟩ : ∃ j, depth h v = j + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => hv ?_
    simpa [h0] using h1
  rw [hj, Function.iterate_succ_apply] at h1
  have h2 : depth h (f v) ≤ j := Nat.find_min' (h (f v)) h1
  omega

theorem ne_of_reaches (h : Reaches r f) {v : V} (hv : v ≠ r) : f v ≠ v := by
  intro e
  have := depth_lt h hv
  rw [e] at this
  exact lt_irrefl _ this

theorem no_two_cycle (hr : f r = r) (h : Reaches r f) {v : V} (hv : v ≠ r) : f (f v) ≠ v := by
  intro e
  by_cases h1 : f v = r
  · rw [h1, hr] at e
    exact hv e.symm
  · have h2 := depth_lt h hv
    have h3 := depth_lt h h1
    rw [e] at h3
    omega

theorem det_of_reaches (h : Reaches r f) :
    Matrix.det (Matrix.of fun v => rowV r v (f v)) = 1 := by
  classical
  have hM : BlockTriangular (Matrix.of fun v => rowV r v (f v))
      (fun v => OrderDual.toDual (depth h v)) := by
    intro i j hij
    have hij' : depth h i < depth h j := hij
    have hne : j ≠ i := by rintro rfl; exact lt_irrefl _ hij'
    by_cases hi : i = r
    · subst hi
      simp [rowV, hne]
    · have hjf : j ≠ f i := by
        rintro rfl
        exact lt_asymm hij' (depth_lt h hi)
      simp [rowV, hi, hne, hjf]
  rw [hM.det]
  refine Finset.prod_eq_one fun a _ => ?_
  have : (Matrix.of fun v => rowV r v (f v)).toSquareBlock
      (fun v => OrderDual.toDual (depth h v)) a = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    have hd : depth h i = depth h j := OrderDual.toDual.injective (hi.trans hj.symm)
    have e0 : (Matrix.of fun v => rowV r v (f v)).toSquareBlock
        (fun v => OrderDual.toDual (depth h v)) a ⟨i, hi⟩ ⟨j, hj⟩ = rowV r i (f i) j := rfl
    have e1 : (1 : Matrix {x // OrderDual.toDual (depth h x) = a}
        {x // OrderDual.toDual (depth h x) = a} ℚ) ⟨i, hi⟩ ⟨j, hj⟩ = if j = i then 1 else 0 := by
      simp only [Matrix.one_apply, Subtype.mk.injEq, eq_comm]
    rw [e0, e1]
    by_cases hir : i = r
    · subst hir
      simp [rowV, Pi.single_apply]
    · have hjf : j ≠ f i := by
        rintro rfl
        have := depth_lt h hir
        omega
      simp [rowV, hir, hjf, Pi.single_apply]
  rw [this, det_one]

theorem det_of_not_reaches (h : ¬ Reaches r f) :
    Matrix.det (Matrix.of fun v => rowV r v (f v)) = 0 := by
  classical
  unfold Reaches at h
  push Not at h
  obtain ⟨v₀, hv₀⟩ := h
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun v => if ∀ k, f^[k] v ≠ r then 1 else 0, ?_, ?_⟩
  · intro h0
    have := congrFun h0 v₀
    simp [hv₀] at this
  · ext v
    have key : (Matrix.of (fun v => rowV r v (f v)) *ᵥ
        fun v => if ∀ k, f^[k] v ≠ r then (1 : ℚ) else 0) v
        = rowV r v (f v) ⬝ᵥ fun v => if ∀ k, f^[k] v ≠ r then (1 : ℚ) else 0 := rfl
    rw [key]
    by_cases hv : v = r
    · have : ¬ ∀ k, f^[k] r ≠ r := fun H => H 0 rfl
      simp only [rowV, hv, ite_true, single_dotProduct, ite_eq_right this, mul_zero, Pi.zero_apply]
    · have : (∀ k, f^[k] v ≠ r) ↔ ∀ k, f^[k] (f v) ≠ r := by
        constructor
        · intro H k
          have := H (k + 1)
          rwa [Function.iterate_succ_apply] at this
        · intro H k
          cases k with
          | zero => simpa using hv
          | succ k => rw [Function.iterate_succ_apply]; exact H k
      simp only [rowV, hv, ite_false, sub_dotProduct, single_dotProduct, one_mul, Pi.zero_apply]
      simp only [this, sub_self]

end Depth

open Classical in
/-- The number of root-reaching maps with `f v ∈ A v` is a determinant. -/
theorem card_reaches (A : V → Finset V) (r : V) :
    (#{f ∈ Fintype.piFinset A | Reaches r f} : ℚ)
      = Matrix.det (Matrix.of fun v => ∑ w ∈ A v, rowV r v w) := by
  have h1 : Matrix.det (Matrix.of fun v => ∑ w ∈ A v, rowV r v w)
      = ∑ f ∈ Fintype.piFinset A, Matrix.det (Matrix.of fun v => rowV r v (f v)) :=
    (Matrix.detRowAlternating (R := ℚ) (n := V)).toMultilinearMap.map_sum_finset
      (fun v w => rowV r v w) A
  rw [h1, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs with h
  · exact (det_of_reaches h).symm
  · exact (det_of_not_reaches h).symm

/-- The graph joining every vertex to its parent. -/
def parentGraph (f : V → V) : SimpleGraph V := SimpleGraph.fromRel fun a b => f a = b

theorem parentGraph_adj {f : V → V} {a b : V} :
    (parentGraph f).Adj a b ↔ a ≠ b ∧ (f a = b ∨ f b = a) := SimpleGraph.fromRel_adj _ _ _

/-- `v` has exactly one neighbour. -/
def IsLeaf (T : SimpleGraph V) (v : V) : Prop := ∃! w, T.Adj v w

section Trees

variable {r : V} {f g : V → V}

theorem parentGraph_connected (h : Reaches r f) : (parentGraph f).Connected := by
  have key : ∀ k v, f^[k] v = r → (parentGraph f).Reachable v r := by
    intro k
    induction k with
    | zero => intro v hv; rw [show v = r from hv]
    | succ k ih =>
      intro v hv
      rw [Function.iterate_succ_apply] at hv
      by_cases e : v = f v
      · rw [e]; exact ih _ hv
      · exact (SimpleGraph.Adj.reachable (parentGraph_adj.2 ⟨e, Or.inl rfl⟩)).trans (ih _ hv)
  have : Nonempty V := ⟨r⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  obtain ⟨k, hk⟩ := h a
  obtain ⟨l, hl⟩ := h b
  exact (key k a hk).trans (key l b hl).symm

theorem parentGraph_isTree (hr : f r = r) (h : Reaches r f) : (parentGraph f).IsTree := by
  classical
  rw [isTree_iff_connected_and_card]
  refine ⟨parentGraph_connected h, le_antisymm ?_ ?_⟩
  · have hsub : (parentGraph f).edgeSet ⊆
        ((Finset.univ.erase r).image fun v => s(v, f v) : Finset (Sym2 V)) := by
      intro e
      induction e using Sym2.ind with
      | _ a b =>
        intro hab
        rw [SimpleGraph.mem_edgeSet, parentGraph_adj] at hab
        obtain ⟨hne, hab⟩ := hab
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_erase,
          Finset.mem_univ, and_true]
        rcases hab with hab | hab
        · refine ⟨a, ?_, by rw [hab]⟩
          rintro rfl
          exact hne (hr.symm.trans hab)
        · refine ⟨b, ?_, by rw [hab, Sym2.eq_swap]⟩
          rintro rfl
          exact hne (hab.symm.trans hr)
    have h1 : Nat.card (parentGraph f).edgeSet ≤ #(Finset.univ.erase r) := by
      calc Nat.card (parentGraph f).edgeSet
          ≤ Nat.card (((Finset.univ.erase r).image fun v => s(v, f v) : Finset (Sym2 V)) :
              Set (Sym2 V)) := Nat.card_mono (Finset.finite_toSet _) hsub
        _ = #((Finset.univ.erase r).image fun v => s(v, f v)) := by
              rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
        _ ≤ _ := Finset.card_image_le
    have h2 : #(Finset.univ.erase r) + 1 = Nat.card V := by
      rw [Finset.card_erase_add_one (Finset.mem_univ r), Finset.card_univ, Nat.card_eq_fintype_card]
    omega
  · exact (parentGraph_connected h).card_vert_le_card_edgeSet_add_one

theorem parentGraph_injective (hf : f r = r) (hg : g r = r) (h : Reaches r f)
    (e : parentGraph f = parentGraph g) : f = g := by
  by_contra hne
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
  have step : ∀ y, (y ≠ r ∧ f y ≠ g y) → (f y ≠ r ∧ f (f y) ≠ g (f y)) := by
    rintro y ⟨hy, hfg⟩
    have h1 : (parentGraph f).Adj y (f y) :=
      parentGraph_adj.2 ⟨(ne_of_reaches h hy).symm, Or.inl rfl⟩
    rw [e, parentGraph_adj] at h1
    have h2 : g (f y) = y := by
      rcases h1.2 with h2 | h2
      · exact absurd h2.symm hfg
      · exact h2
    refine ⟨fun h3 => hy ?_, ?_⟩
    · rw [← h2, h3, hg]
    · rw [h2]; exact no_two_cycle hf h hy
  have hxr : x ≠ r := by rintro rfl; exact hx (hf.trans hg.symm)
  have all : ∀ k, f^[k] x ≠ r ∧ f (f^[k] x) ≠ g (f^[k] x) := by
    intro k
    induction k with
    | zero => exact ⟨hxr, hx⟩
    | succ k ih => rw [Function.iterate_succ_apply']; exact step _ ih
  obtain ⟨k, hk⟩ := h x
  exact (all k).1 hk

theorem exists_parent {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    ∃ f : V → V, f r = r ∧ (∀ v, v ≠ r → T.Adj v (f v)) ∧ Reaches r f ∧ parentGraph f = T := by
  classical
  have h1 : ∀ v, v ≠ r → ∃ w, T.Adj v w ∧ T.dist w r < T.dist v r := by
    intro v hv
    obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist v r
    cases p with
    | nil => exact absurd rfl hv
    | cons hadj q =>
      refine ⟨_, hadj, ?_⟩
      have := T.dist_le q
      rw [Walk.length_cons] at hp
      omega
  choose! p hp using h1
  set f : V → V := fun v => if v = r then r else p v with hfdef
  have hfr : f r = r := by simp [hfdef]
  have hf : ∀ v, v ≠ r → f v = p v := fun v hv => by simp [hfdef, hv]
  have hreach : Reaches r f := by
    have : ∀ n v, T.dist v r ≤ n → ∃ k, f^[k] v = r := by
      intro n
      induction n with
      | zero =>
        intro v hv
        exact ⟨0, hT.connected.dist_eq_zero_iff.1 (Nat.le_zero.1 hv)⟩
      | succ n ih =>
        intro v hv
        by_cases hvr : v = r
        · exact ⟨0, hvr⟩
        · have h2 := (hp v hvr).2
          obtain ⟨k, hk⟩ := ih (f v) (by rw [hf v hvr]; omega)
          exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
    exact fun v => this _ v le_rfl
  have hadj : ∀ v, v ≠ r → T.Adj v (f v) := fun v hv => by rw [hf v hv]; exact (hp v hv).1
  refine ⟨f, hfr, hadj, hreach, ?_⟩
  have hle : parentGraph f ≤ T := by
    intro a b hab
    rw [parentGraph_adj] at hab
    obtain ⟨hne, hab | hab⟩ := hab
    · have : a ≠ r := by rintro rfl; exact hne (hfr.symm.trans hab)
      rw [← hab]; exact hadj a this
    · have : b ≠ r := by rintro rfl; exact hne (hab.symm.trans hfr)
      rw [← hab]; exact (hadj b this).symm
  exact le_antisymm hle ((isTree_iff_minimal_connected.1 hT).2 (parentGraph_connected hreach) hle)

theorem isLeaf_parentGraph (hr : f r = r) (h : Reaches r f) {v : V} (hv : v ≠ r) :
    IsLeaf (parentGraph f) v ↔ ∀ u, u ≠ r → f u ≠ v := by
  have h0 : (parentGraph f).Adj v (f v) :=
    parentGraph_adj.2 ⟨(ne_of_reaches h hv).symm, Or.inl rfl⟩
  constructor
  · rintro ⟨w, -, hw⟩ u hu huv
    have h1 : (parentGraph f).Adj v u :=
      parentGraph_adj.2 ⟨by rintro rfl; exact ne_of_reaches h hu huv, Or.inr huv⟩
    have h2 : u = f v := (hw u h1).trans (hw (f v) h0).symm
    rw [h2] at huv
    exact no_two_cycle hr h hv huv
  · intro H
    refine ⟨f v, h0, fun w hw => ?_⟩
    replace hw := parentGraph_adj.1 hw
    rcases hw.2 with h1 | h1
    · exact h1.symm
    · refine absurd h1 (H w ?_)
      rintro rfl
      exact hv (h1.symm.trans hr)

end Trees

section Count

variable (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- All spanning trees of `G`: the trees on the same vertices whose edges are edges of `G`. -/
noncomputable def spanningTrees : Finset (SimpleGraph V) := {T | T ≤ G ∧ T.IsTree}

variable {G} in
omit [DecidableRel G.Adj] in
theorem mem_spanningTrees {T : SimpleGraph V} : T ∈ spanningTrees G ↔ T ≤ G ∧ T.IsTree := by
  simp [spanningTrees]

-- Keeps Lean from listing all graphs on 144 vertices when it meets a concrete `spanningTrees`.
attribute [irreducible] spanningTrees

/-- Allowed parents: only the root for the root, any neighbour otherwise. -/
def allow (r u : V) : Finset V := if u = r then {r} else G.neighborFinset u

/-- Allowed parents when `v` may not be a parent. -/
def allowLeaf (r v u : V) : Finset V := if u = r then {r} else (G.neighborFinset u).erase v

theorem card_trees_aux (r : V) (P : SimpleGraph V → Prop) (A : V → Finset V) (hA : A r = {r})
    (h : ∀ f : V → V, f r = r → Reaches r f →
      (((∀ u, u ≠ r → G.Adj u (f u)) ∧ P (parentGraph f)) ↔ ∀ u, u ≠ r → f u ∈ A u)) :
    open Classical in
    #{T ∈ spanningTrees G | P T} = #{f ∈ Fintype.piFinset A | Reaches r f} := by
  classical
  symm
  have root : ∀ f ∈ Fintype.piFinset A, f r = r := by
    intro f hf
    have := Fintype.mem_piFinset.1 hf r
    rwa [hA, Finset.mem_singleton] at this
  refine Finset.card_nbij parentGraph ?_ ?_ ?_
  · intro f hf
    replace hf := Finset.mem_filter.1 hf
    have hr := root f hf.1
    have h1 := (h f hr hf.2).2 fun u _ => Fintype.mem_piFinset.1 hf.1 u
    refine Finset.mem_filter.2 ⟨mem_spanningTrees.2 ⟨?_, parentGraph_isTree hr hf.2⟩, h1.2⟩
    intro a b hab
    rw [parentGraph_adj] at hab
    obtain ⟨hne, hab | hab⟩ := hab
    · have : a ≠ r := by rintro rfl; exact hne (hr.symm.trans hab)
      rw [← hab]; exact h1.1 a this
    · have : b ≠ r := by rintro rfl; exact hne (hab.symm.trans hr)
      rw [← hab]; exact (h1.1 b this).symm
  · intro f hf g hg e
    replace hf := Finset.mem_filter.1 hf
    replace hg := Finset.mem_filter.1 hg
    exact parentGraph_injective (root f hf.1) (root g hg.1) hf.2 e
  · intro T hT
    rw [Finset.mem_coe, Finset.mem_filter, mem_spanningTrees] at hT
    obtain ⟨f, hr, hadj, hre, rfl⟩ := exists_parent hT.1.2 r
    refine ⟨f, ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun u => ?_, hre⟩
    by_cases hu : u = r
    · rw [hu, hA, hr, Finset.mem_singleton]
    · exact (h f hr hre).1 ⟨fun u hu => hT.1.1 (hadj u hu), hT.2⟩ u hu

/-- Matrix-tree theorem in the form used here. -/
theorem card_spanningTrees (r : V) :
    (#(spanningTrees G) : ℚ)
      = Matrix.det (Matrix.of fun u => ∑ w ∈ allow G r u, rowV r u w) := by
  classical
  rw [← card_reaches]
  have := card_trees_aux G r (fun _ => True) (allow G r) (by simp [allow]) (by
    intro f _ _
    refine ⟨fun h u hu => ?_, fun h => ⟨fun u hu => ?_, trivial⟩⟩
    · simpa [allow, hu] using h.1 u hu
    · simpa [allow, hu] using h u hu)
  rw [← this]
  simp

open Classical in
/-- The spanning trees in which `v` is a leaf are counted by a determinant too. -/
theorem card_leafTrees {r v : V} (hv : v ≠ r) :
    (#{T ∈ spanningTrees G | IsLeaf T v} : ℚ)
      = Matrix.det (Matrix.of fun u => ∑ w ∈ allowLeaf G r v u, rowV r u w) := by
  rw [← card_reaches]
  have := card_trees_aux G r (fun T => IsLeaf T v) (allowLeaf G r v) (by simp [allowLeaf]) (by
    intro f hr hre
    rw [isLeaf_parentGraph hr hre hv]
    refine ⟨fun h u hu => ?_, fun h => ⟨fun u hu => ?_, fun u hu => ?_⟩⟩
    · simpa [allowLeaf, hu] using ⟨h.2 u hu, h.1 u hu⟩
    · have := h u hu
      simp only [allowLeaf, hu, ite_false, Finset.mem_erase, mem_neighborFinset] at this
      exact this.2
    · have := h u hu
      simp only [allowLeaf, hu, ite_false, Finset.mem_erase] at this
      exact this.1)
  rw [← this]

open Classical in
/-- A symmetry of the graph carries leaves to leaves. -/
theorem card_leafTrees_symm (φ : G ≃g G) (v : V) :
    #{T ∈ spanningTrees G | IsLeaf T (φ v)} = #{T ∈ spanningTrees G | IsLeaf T v} := by
  have leaf : ∀ (T : SimpleGraph V) (ψ : V ≃ V) (x : V),
      IsLeaf (T.comap ψ) x ↔ IsLeaf T (ψ x) := by
    intro T ψ x
    constructor
    · rintro ⟨w, hw, hu⟩
      refine ⟨ψ w, hw, fun y hy => ?_⟩
      have := hu (ψ.symm y) (by simpa using hy)
      rw [← this, Equiv.apply_symm_apply]
    · rintro ⟨w, hw, hu⟩
      refine ⟨ψ.symm w, by simpa using hw, fun y hy => ?_⟩
      rw [← hu (ψ y) hy, Equiv.symm_apply_apply]
  refine Finset.card_nbij (fun T => T.comap φ.toEquiv) ?_ ?_ ?_
  · intro T hT
    replace hT := Finset.mem_filter.1 hT
    rw [mem_spanningTrees] at hT
    refine Finset.mem_filter.2 ⟨mem_spanningTrees.2 ⟨fun a b hab => ?_, ?_⟩,
      (leaf T φ.toEquiv v).2 hT.2⟩
    · exact φ.map_adj_iff.1 (hT.1.1 hab)
    · exact (Iso.isTree_iff (Iso.comap φ.toEquiv T)).2 hT.1.2
  · intro S _ T _ e
    ext a b
    have := congrArg (fun H : SimpleGraph V => H.Adj (φ.toEquiv.symm a) (φ.toEquiv.symm b)) e
    simpa only [SimpleGraph.comap_adj, Equiv.apply_symm_apply, eq_iff_iff] using this
  · intro T hT
    rw [Finset.mem_coe, Finset.mem_filter, mem_spanningTrees] at hT
    refine ⟨T.comap φ.toEquiv.symm, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_filter, mem_spanningTrees]
      refine ⟨⟨fun a b hab => ?_, ?_⟩, ?_⟩
      · exact φ.symm.map_adj_iff.1 (hT.1.1 hab)
      · exact (Iso.isTree_iff (Iso.comap φ.toEquiv.symm T)).2 hT.1.2
      · rw [leaf]
        have : φ.toEquiv.symm (φ v) = v := φ.toEquiv.symm_apply_apply v
        rw [this]; exact hT.2
    · ext a b
      simp only [SimpleGraph.comap_adj, Equiv.symm_apply_apply]

end Count

section Ratio

variable (G : SimpleGraph V) [DecidableRel G.Adj] (nb : V → Fin 4 → V)

/-- Neighbours in the four directions, with the missing ones and the root replaced by `v`. -/
def nbr (r v : V) (k : Fin 4) : V := if nb v k = r then v else nb v k

/-- `nb` lists the neighbours once each and repeats the vertex itself for missing ones. -/
structure Lists : Prop where
  adj : ∀ v w, G.Adj v w ↔ ∃ k, nb v k ≠ v ∧ nb v k = w
  inj : ∀ v k l, nb v k ≠ v → nb v k = nb v l → k = l

variable {G nb}

theorem Lists.sum (h : Lists G nb) {M : Type*} [AddCommMonoid M] (v : V) (F : V → M) :
    ∑ w ∈ G.neighborFinset v, F w = ∑ k, if nb v k = v then 0 else F (nb v k) := by
  have : G.neighborFinset v = ({k | nb v k ≠ v} : Finset (Fin 4)).image (nb v) := by
    ext w
    simp [h.adj]
  rw [this, Finset.sum_image, Finset.sum_filter]
  · refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : nb v k = v <;> simp [hk]
  · intro k hk l _ e
    exact h.inj v k l (by simpa using hk) e

/-- If `g` inverts the Laplacian (with the root row replaced by `e_r`), then the share of spanning
trees in which `v` is a leaf is a determinant of size four. -/
theorem leaf_ratio (h : Lists G nb) {r : V} (g : V → V → ℚ)
    (hroot : ∀ u, g r u = if r = u then 1 else 0)
    (hg : ∀ v u, v ≠ r → ∑ k, (g v u - g (nb v k) u) = if v = u then 1 else 0)
    {v : V} (hv : v ≠ r) :
    open Classical in
    (#{T ∈ spanningTrees G | IsLeaf T v} : ℚ)
      = Matrix.det (Matrix.of fun k l : Fin 4 =>
          (if k = l then 1 else 0) - (g (nbr nb r v k) (nbr nb r v l) - g v (nbr nb r v l)))
        * #(spanningTrees G) := by
  classical
  rw [card_leafTrees G hv, card_spanningTrees G r]
  set L : Matrix V V ℚ := Matrix.of fun u => ∑ w ∈ allow G r u, rowV r u w with hL
  set L' : Matrix V V ℚ := Matrix.of fun u => ∑ w ∈ allowLeaf G r v u, rowV r u w with hL'
  set U : Matrix V (Fin 4) ℚ := Matrix.of fun u k => if u = nbr nb r v k then 1 else 0 with hU
  set W : Matrix (Fin 4) V ℚ :=
    Matrix.of fun k => Pi.single (nbr nb r v k) 1 - Pi.single v 1 with hW
  have hLg : L * Matrix.of g = 1 := by
    ext u u'
    have e1 : (L * Matrix.of g) u u' = (L u) ⬝ᵥ fun w => g w u' := rfl
    rw [e1, Matrix.one_apply]
    by_cases hu : u = r
    · subst hu
      have : L u = Pi.single u 1 := by
        change (∑ w ∈ allow G u u, rowV u u w) = _
        simp [allow, rowV]
      rw [this, single_dotProduct, one_mul, hroot]
    · have : L u = ∑ k, (Pi.single u 1 - Pi.single (nb u k) 1) := by
        change (∑ w ∈ allow G r u, rowV r u w) = _
        simp only [allow, hu, ite_false, rowV]
        rw [h.sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : nb u k = u <;> simp [hk]
      rw [this, sum_dotProduct, ← hg u u' hu]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sub_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul]
  have hgL : Matrix.of g * L = 1 := mul_eq_one_comm.1 hLg
  have hUW : L' = L - U * W := by
    ext u w
    rw [Matrix.sub_apply]
    have e2 : (U * W) u w
        = ∑ k, (if u = nbr nb r v k then (1 : ℚ) else 0)
            * ((Pi.single (nbr nb r v k) 1 - Pi.single v 1 : V → ℚ) w) := rfl
    have e3 : (U * W) u w = (∑ k, if u = nbr nb r v k then (1 : ℚ) else 0)
        * ((Pi.single u 1 - Pi.single v 1 : V → ℚ) w) := by
      rw [e2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : u = nbr nb r v k
      · rw [← hk]
      · simp [hk]
    rw [e3]
    change (∑ x ∈ allowLeaf G r v u, rowV r u x) w = (∑ x ∈ allow G r u, rowV r u x) w - _
    by_cases hu : u = r
    · have : (∑ k, if u = nbr nb r v k then (1 : ℚ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ite_eq_right ?_
        rw [hu, nbr]
        split_ifs with hk
        · exact hv.symm
        · exact fun e => hk e.symm
      rw [this, zero_mul, sub_zero]
      simp [allowLeaf, allow, hu]
    · by_cases huv : u = v
      · subst huv
        simp [allowLeaf, allow, hu]
      · have hcount : (∑ k, if u = nbr nb r v k then (1 : ℚ) else 0)
            = if G.Adj u v then 1 else 0 := by
          have := h.sum v fun x => if u = x then (1 : ℚ) else 0
          rw [Finset.sum_ite_eq] at this
          simp only [mem_neighborFinset, G.adj_comm v u] at this
          rw [this]
          refine Finset.sum_congr rfl fun k _ => ?_
          unfold nbr
          by_cases h1 : nb v k = r
          · by_cases h2 : nb v k = v <;> simp [h1, huv, hu]
          · by_cases h2 : nb v k = v
            · simp [h2, huv]
            · simp [h1, h2]
        rw [hcount]
        simp only [allowLeaf, allow, hu, ite_false]
        by_cases hadj : G.Adj u v
        · rw [← Finset.add_sum_erase _ _ ((G.mem_neighborFinset u v).2 hadj), Pi.add_apply]
          have : rowV r u v = Pi.single u 1 - Pi.single v 1 := by simp [rowV, hu]
          rw [this]
          simp only [hadj, ite_true, one_mul]
          ring
        · rw [Finset.erase_eq_of_notMem (by simpa using hadj)]
          simp [hadj]
  have hfac : L' = (1 - U * (W * Matrix.of g)) * L := by
    rw [Matrix.sub_mul, one_mul, hUW, Matrix.mul_assoc, Matrix.mul_assoc, hgL, Matrix.mul_one]
  rw [hfac, det_mul, Matrix.det_one_sub_mul_comm]
  congr 2
  ext k l
  have e4 : (W * Matrix.of g * U) k l
      = ∑ x, (W * Matrix.of g) k x * (if x = nbr nb r v l then (1 : ℚ) else 0) := rfl
  have e5 : ∀ x, (W * Matrix.of g) k x
      = (Pi.single (nbr nb r v k) 1 - Pi.single v 1 : V → ℚ) ⬝ᵥ fun y => g y x := fun _ => rfl
  rw [Matrix.sub_apply, Matrix.one_apply, e4]
  simp only [e5, sub_dotProduct, single_dotProduct, one_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.of_apply]

end Ratio

end GridLeaves
