module

public import GridLeaves.Basic
public import GridLeaves.Table

@[expose] public section

/-!
# The 12 x 12 grid

The certificate of `GridLeaves.Table` is checked in the kernel and fed to `leaf_ratio`.
-/

open Finset SimpleGraph Matrix

namespace GridLeaves

/-- Vertices of the 12 x 12 grid. -/
abbrev Vtx := Fin 12 × Fin 12

/-- The 12 x 12 grid graph: the box product of two paths with twelve vertices. -/
abbrev grid : SimpleGraph Vtx := pathGraph 12 □ pathGraph 12

/-- Up, down, left, right; a step out of the grid stays where it is. -/
def nb (v : Vtx) (k : Fin 4) : Vtx :=
  match k with
  | 0 => (⟨v.1.1 - 1, by omega⟩, v.2)
  | 1 => (⟨min (v.1.1 + 1) 11, by omega⟩, v.2)
  | 2 => (v.1, ⟨v.2.1 - 1, by omega⟩)
  | 3 => (v.1, ⟨min (v.2.1 + 1) 11, by omega⟩)

theorem nb_lists : Lists grid nb := by
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
    rw [boxProd_adj, pathGraph_adj, pathGraph_adj]
    constructor
    · rintro (⟨h | h, h'⟩ | ⟨h | h, h'⟩) <;> simp only [Fin.mk.injEq] at h h'
      · exact ⟨1, by simp only [nb, ne_eq, Prod.mk.injEq, Fin.mk.injEq]; omega⟩
      · exact ⟨0, by simp only [nb, ne_eq, Prod.mk.injEq, Fin.mk.injEq]; omega⟩
      · exact ⟨3, by simp only [nb, ne_eq, Prod.mk.injEq, Fin.mk.injEq]; omega⟩
      · exact ⟨2, by simp only [nb, ne_eq, Prod.mk.injEq, Fin.mk.injEq]; omega⟩
    · rintro ⟨k, hk⟩
      match k, hk with
      | 0, hk => simp only [nb, ne_eq, Prod.mk.injEq, Fin.mk.injEq, and_true] at hk ⊢; omega
      | 1, hk => simp only [nb, ne_eq, Prod.mk.injEq, Fin.mk.injEq, and_true] at hk ⊢; omega
      | 2, hk => simp only [nb, ne_eq, Prod.mk.injEq, Fin.mk.injEq, true_and] at hk ⊢; omega
      | 3, hk => simp only [nb, ne_eq, Prod.mk.injEq, Fin.mk.injEq, true_and] at hk ⊢; omega
  · decide +kernel

/-- The entry `D * G(w, u)` of the certificate. -/
def ent (w u : Vtx) : ℕ := (column u.1.1 u.2.1 >>> (64 * (12 * w.1.1 + w.2.1))) % 18446744073709551616

/-- The equations of the inverse for the columns `(i, j)`, `j = 0, ..., 11`. -/
def ColumnsOK (i : Fin 12) : Prop :=
  ∀ j a b : Fin 12,
    if a = 0 ∧ b = 0 then ent (a, b) (i, j) = if i = 0 ∧ j = 0 then D else 0
    else 4 * ent (a, b) (i, j)
      = ent (nb (a, b) 0) (i, j) + ent (nb (a, b) 1) (i, j) + ent (nb (a, b) 2) (i, j)
        + ent (nb (a, b) 3) (i, j) + if a = i ∧ b = j then D else 0

instance (i : Fin 12) : Decidable (ColumnsOK i) := by unfold ColumnsOK; infer_instance

theorem col0 : ColumnsOK 0 := by decide +kernel
theorem col1 : ColumnsOK 1 := by decide +kernel
theorem col2 : ColumnsOK 2 := by decide +kernel
theorem col3 : ColumnsOK 3 := by decide +kernel
theorem col4 : ColumnsOK 4 := by decide +kernel
theorem col5 : ColumnsOK 5 := by decide +kernel
theorem col6 : ColumnsOK 6 := by decide +kernel
theorem col7 : ColumnsOK 7 := by decide +kernel
theorem col8 : ColumnsOK 8 := by decide +kernel
theorem col9 : ColumnsOK 9 := by decide +kernel
theorem col10 : ColumnsOK 10 := by decide +kernel
theorem col11 : ColumnsOK 11 := by decide +kernel

theorem columns_ok : ∀ i, ColumnsOK i
  | 0 => col0 | 1 => col1 | 2 => col2 | 3 => col3 | 4 => col4 | 5 => col5
  | 6 => col6 | 7 => col7 | 8 => col8 | 9 => col9 | 10 => col10 | 11 => col11

/-- The root: the corner `(0, 0)`. -/
abbrev root : Vtx := (0, 0)

theorem D_ne : (D : ℚ) ≠ 0 := by
  have : D ≠ 0 := by decide +kernel
  exact_mod_cast this

/-- The inverse of the Laplacian with root row `e_r`. -/
def green (w u : Vtx) : ℚ := (ent w u : ℚ) / D

theorem green_root (u : Vtx) : green root u = if root = u then 1 else 0 := by
  have h := columns_ok u.1 u.2 0 0
  simp only [and_self, ite_true] at h
  have e : (root = u) ↔ (u.1 = 0 ∧ u.2 = 0) := by
    rw [Prod.ext_iff]; exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
  unfold green
  rw [show ent root u = ent (0, 0) (u.1, u.2) from rfl, h]
  by_cases hu : u.1 = 0 ∧ u.2 = 0
  · simp only [e, hu, and_self, ite_true]; exact div_self D_ne
  · simp only [e, hu, ite_false, Nat.cast_zero, zero_div]

theorem green_eq (v u : Vtx) (hv : v ≠ root) :
    ∑ k, (green v u - green (nb v k) u) = if v = u then 1 else 0 := by
  have h := columns_ok u.1 u.2 v.1 v.2
  have hv' : ¬ (v.1 = 0 ∧ v.2 = 0) := fun h => hv (Prod.ext h.1 h.2)
  rw [ite_eq_right hv'] at h
  have h2 : (4 * ent v u : ℚ) = ent (nb v 0) u + ent (nb v 1) u + ent (nb v 2) u
      + ent (nb v 3) u + if v = u then (D : ℚ) else 0 := by
    have e : (v = u) ↔ (v.1 = u.1 ∧ v.2 = u.2) := Prod.ext_iff
    simp only [e]
    exact_mod_cast h
  have hD := D_ne
  rw [Fin.sum_univ_four]
  unfold green
  field_simp
  split_ifs at h2 ⊢ <;> linear_combination h2

/-- Four directions with missing neighbours and the root replaced by the vertex itself. -/
def nb' (v : Vtx) (k : Fin 4) : Vtx := if nb v k = root then v else nb v k

/-- `D` times the entry of the 4 x 4 matrix of `leaf_ratio`. -/
def m4 (v : Vtx) (k l : Fin 4) : ℤ :=
  (if k = l then (D : ℤ) else 0) - ((ent (nb' v k) (nb' v l) : ℤ) - (ent v (nb' v l) : ℤ))

/-- A 3 x 3 determinant. -/
def det3 (a b c d e f g h i : ℤ) : ℤ := a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

/-- A 4 x 4 determinant, expanded along the first row. -/
def det4 (a : Fin 4 → Fin 4 → ℤ) : ℤ :=
  a 0 0 * det3 (a 1 1) (a 1 2) (a 1 3) (a 2 1) (a 2 2) (a 2 3) (a 3 1) (a 3 2) (a 3 3)
  - a 0 1 * det3 (a 1 0) (a 1 2) (a 1 3) (a 2 0) (a 2 2) (a 2 3) (a 3 0) (a 3 2) (a 3 3)
  + a 0 2 * det3 (a 1 0) (a 1 1) (a 1 3) (a 2 0) (a 2 1) (a 2 3) (a 3 0) (a 3 1) (a 3 3)
  - a 0 3 * det3 (a 1 0) (a 1 1) (a 1 2) (a 2 0) (a 2 1) (a 2 2) (a 3 0) (a 3 1) (a 3 2)

theorem det4_eq (a : Fin 4 → Fin 4 → ℤ) : Matrix.det (Matrix.of a) = det4 a := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, det4, det3, Fin.succAbove]
  ring

/-- `D ^ 4` times the probability that `v` is a leaf (for the root: that of the opposite corner). -/
def leafNum (v : Vtx) : ℤ := if v = root then det4 (m4 (11, 11)) else det4 (m4 v)

open Classical in
theorem leaf_share {v : Vtx} (hv : v ≠ root) :
    (#{T ∈ spanningTrees grid | IsLeaf T v} : ℚ)
      = (det4 (m4 v) : ℚ) / (D : ℚ) ^ 4 * #(spanningTrees grid) := by
  rw [leaf_ratio nb_lists green green_root green_eq hv]
  congr 1
  have hD := D_ne
  have h1 : (Matrix.of fun k l : Fin 4 => (if k = l then (1 : ℚ) else 0)
      - (green (nbr nb root v k) (nbr nb root v l) - green v (nbr nb root v l)))
      = (D : ℚ)⁻¹ • (Matrix.of (m4 v)).map (Int.castRingHom ℚ) := by
    ext k l
    have e : ∀ k, nbr nb root v k = nb' v k := fun _ => rfl
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, m4, e, green, smul_eq_mul,
      Int.coe_castRingHom]
    push_cast
    split_ifs
    · field_simp
    · field_simp
      ring
  rw [h1, Matrix.det_smul, Fintype.card_fin, ← RingHom.mapMatrix_apply, ← RingHom.map_det, det4_eq]
  simp only [Int.coe_castRingHom]
  field_simp

/-- Turning the grid by 180 degrees. -/
def turn : grid ≃g grid where
  toEquiv := Equiv.prodCongr Fin.revPerm Fin.revPerm
  map_rel_iff' := by
    rintro ⟨a, b⟩ ⟨c, d⟩
    simp only [boxProd_adj, pathGraph_adj, Equiv.prodCongr_apply, Prod.map, Fin.revPerm_apply,
      Fin.val_rev, Fin.ext_iff]
    omega

open Classical in
theorem leaf_share_all (v : Vtx) :
    (#{T ∈ spanningTrees grid | IsLeaf T v} : ℚ)
      = (leafNum v : ℚ) / (D : ℚ) ^ 4 * #(spanningTrees grid) := by
  unfold leafNum
  by_cases hv : v = root
  · subst hv
    rw [ite_eq_left rfl, ← leaf_share (by decide), ← card_leafTrees_symm grid turn root]
    rfl
  · rw [ite_eq_right hv, leaf_share hv]

theorem total : 41702805208293647370942237242080662576000 * ∑ v : Vtx, leafNum v
    = 1746310293104059381794906204250678414199423 * (D : ℤ) ^ 4 := by decide +kernel

theorem spanningTrees_nonempty : (spanningTrees grid).Nonempty := by
  have : grid.Connected := (connected_pathGraph_add_one 11).boxProd (connected_pathGraph_add_one 11)
  obtain ⟨T, hT, hT'⟩ := this.exists_isTree_le
  exact ⟨T, mem_spanningTrees.2 ⟨hT, hT'⟩⟩

open Classical in
/-- **TheoremDB P3692.** The average number of leaves (vertices of degree one) over all spanning
trees of the 12 x 12 grid graph. -/
theorem expected_leaves :
    (∑ T ∈ spanningTrees grid, (#{v | T.degree v = 1} : ℚ)) / #(spanningTrees grid)
      = 1746310293104059381794906204250678414199423 / 41702805208293647370942237242080662576000 := by
  have h1 : (∑ T ∈ spanningTrees grid, (#{v | T.degree v = 1} : ℚ))
      = ∑ v : Vtx, (#{T ∈ spanningTrees grid | IsLeaf T v} : ℚ) := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun T _ => ?_
    simp only [degree_eq_one_iff_existsUnique_adj, IsLeaf]
    by_cases h : ∃! w, T.Adj v w <;> simp only [h, ite_true, ite_false]
  have hN : (#(spanningTrees grid) : ℚ) ≠ 0 := by
    exact_mod_cast spanningTrees_nonempty.card_ne_zero
  have hD := D_ne
  have h2 : (41702805208293647370942237242080662576000 * ∑ v : Vtx, (leafNum v : ℚ))
      = 1746310293104059381794906204250678414199423 * (D : ℚ) ^ 4 := by exact_mod_cast total
  rw [h1, Finset.sum_congr rfl fun v _ => leaf_share_all v, ← Finset.sum_mul, ← Finset.sum_div,
    mul_div_assoc, div_self hN, mul_one, div_eq_div_iff (pow_ne_zero 4 hD) (by norm_num)]
  linear_combination h2

/-- The fraction is in lowest terms. -/
theorem lowest_terms : Nat.Coprime 1746310293104059381794906204250678414199423
    41702805208293647370942237242080662576000 := by decide +kernel

open Classical in
/-- The same value as an expectation: `T` is drawn from the uniform probability measure on the set
of spanning trees of the grid. -/
theorem expected_leaves_measure :
    letI : MeasurableSpace (SimpleGraph Vtx) := ⊤
    ∫ T, (#{v | T.degree v = 1} : ℝ)
        ∂(ProbabilityTheory.uniformOn {T : SimpleGraph Vtx | T ≤ grid ∧ T.IsTree})
      = 1746310293104059381794906204250678414199423 / 41702805208293647370942237242080662576000 := by
  let _ : MeasurableSpace (SimpleGraph Vtx) := ⊤
  have : MeasurableSingletonClass (SimpleGraph Vtx) := ⟨fun _ => trivial⟩
  have hS : {T : SimpleGraph Vtx | T ≤ grid ∧ T.IsTree} = (spanningTrees grid : Set _) := by
    ext T; simp [mem_spanningTrees]
  have : MeasureTheory.IsProbabilityMeasure
      (ProbabilityTheory.uniformOn (spanningTrees grid : Set (SimpleGraph Vtx))) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn (Finset.finite_toSet _)
      spanningTrees_nonempty.to_set
  rw [hS, MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
  have h := congrArg (fun q : ℚ => (q : ℝ)) expected_leaves
  push_cast at h
  rw [← h, Finset.sum_div, ← Finset.sum_subset (Finset.subset_univ (spanningTrees grid))]
  · refine Finset.sum_congr rfl fun T hT => ?_
    have : (ProbabilityTheory.uniformOn (spanningTrees grid : Set (SimpleGraph Vtx))).real {T}
        = 1 / #(spanningTrees grid) := by
      rw [MeasureTheory.measureReal_def, ← Finset.coe_singleton,
        ProbabilityTheory.uniformOn_apply_finset, Finset.inter_singleton_of_mem hT]
      simp
    rw [this, smul_eq_mul]; ring
  · intro T _ hT
    have : (ProbabilityTheory.uniformOn (spanningTrees grid : Set (SimpleGraph Vtx))).real {T}
        = 0 := by
      rw [MeasureTheory.measureReal_def, ← Finset.coe_singleton,
        ProbabilityTheory.uniformOn_apply_finset, Finset.inter_singleton_of_notMem hT]
      simp
    rw [this, zero_smul]

end GridLeaves
