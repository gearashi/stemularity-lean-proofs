module

public import Kourovka1046.Norm

@[expose] public section

open Finset Matrix

namespace Kourovka1046

variable {k : Type*} [Field k] {m : ℕ}

/-- A column which does not get longer under `X`. -/
def IsRed (w : Idx m → Rg k m) : Prop := nrm (X k m *ᵥ w) ≤ nrm w

/-- A row which does not get longer under `X`. -/
def IsRedR (g : Idx m → Rg k m) : Prop := nrm (g ᵥ* X k m) ≤ nrm g

theorem nrm_mulVec_le (w : Idx m → Rg k m) : nrm (X k m *ᵥ w) ≤ nrm w + 1 :=
  nrm_le.2 (mulVec_mem (mem_nrm w))

theorem nrm_vecMul_le (g : Idx m → Rg k m) : nrm (g ᵥ* X k m) ≤ nrm g + 1 :=
  nrm_le.2 (vecMul_mem (mem_nrm g))

theorem nrm_of_not_red {w : Idx m → Rg k m} (h : ¬ IsRed w) : nrm (X k m *ᵥ w) = nrm w + 1 :=
  le_antisymm (nrm_mulVec_le w) (not_le.1 h)

theorem nrm_of_not_redR {g : Idx m → Rg k m} (h : ¬ IsRedR g) : nrm (g ᵥ* X k m) = nrm g + 1 :=
  le_antisymm (nrm_vecMul_le g) (not_le.1 h)

theorem ne_zero_of_not_red {w : Idx m → Rg k m} (h : ¬ IsRed w) : w ≠ 0 := by
  rintro rfl; exact h (by simp [IsRed])

theorem ne_zero_of_not_redR {g : Idx m → Rg k m} (h : ¬ IsRedR g) : g ≠ 0 := by
  rintro rfl; exact h (by simp [IsRedR])

theorem red_pos {w : Idx m → Rg k m} (h : IsRed w) (hw : w ≠ 0) : ∃ n, nrm w = n + 1 := by
  rcases h0 : nrm w with _ | n
  · exfalso
    obtain ⟨ω, rfl⟩ := const_of_mem (nrm_le.1 h0.le)
    apply hw
    funext v'
    have h1 := cf_mulVec_const ω 0 v' 0
    rw [cf_eq_zero (nrm_le.1 (h.trans h0.le) 0) (by simp)] at h1
    simp only [ite_true] at h1
    simp [← h1]
  · exact ⟨n, rfl⟩

theorem redR_pos {g : Idx m → Rg k m} (h : IsRedR g) (hg : g ≠ 0) : ∃ n, nrm g = n + 1 := by
  rcases h0 : nrm g with _ | n
  · exfalso
    obtain ⟨ω, rfl⟩ := const_of_mem (nrm_le.1 h0.le)
    apply hg
    funext v
    have h1 := cf_vecMul_const ω v 0 0
    rw [cf_eq_zero (nrm_le.1 (h.trans h0.le) 0) (by simp)] at h1
    simp only [ite_true] at h1
    simp [← h1]
  · exact ⟨n, rfl⟩

/-! ### Splitting off the last factor `X` -/

/-- Basis images for `colpart`. -/
noncomputable def colB (i : Idx m) : Wd m → Rg k m
  | none => 0
  | some (v, q, v') => if v = 0 then br i q v' else 0

/-- Basis images for `rowpart`. -/
noncomputable def rowB (i : Idx m) : Wd m → Rg k m
  | none => 0
  | some (v, p, a) => if a = 0 then br v p i else 0

theorem lc_mem (B : Wd m → Rg k m) {n N : ℕ} {r : Rg k m} (hr : r ∈ Fl n)
    (hB : ∀ b, len b ≤ n → B b ∈ Fl N) : Finsupp.linearCombination k B (crd r) ∈ Fl N := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _
    (hB b (mem_Fl.1 hr b (Finsupp.mem_support_iff.1 hb)))

theorem cf_lc (B : Wd m → Rg k m) (y : Mo k m) (b v' : Idx m) (q : List (Ctc m)) :
    cf b q v' (Finsupp.linearCombination k B y) = y.sum fun d c => c * cf b q v' (B d) := by
  rw [Finsupp.linearCombination_apply, map_finsuppSum]
  simp

theorem cf_colB (y : Mo k m) (i b v' : Idx m) (q : List (Ctc m)) :
    cf b q v' (Finsupp.linearCombination k (colB i) y) =
      if i = b then y (some (0, q, v')) else 0 := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]; split_ifs <;> simp
  | single d c =>
    rw [Finsupp.linearCombination_single, map_smul, smul_eq_mul, Finsupp.single_apply]
    rcases d with _ | ⟨v, q1, v1⟩
    · simp [colB]
    · simp only [colB, Option.some.injEq, Prod.mk.injEq]
      by_cases h : v = 0
      · simp only [h, ite_true, cf_br, true_and]
        by_cases h1 : i = b <;> simp [h1, eq_comm (a := q1), eq_comm (a := v1)]
      · simp [h, Ne.symm h]

theorem cf_rowB (y : Mo k m) (i v a : Idx m) (p : List (Ctc m)) :
    cf v p a (Finsupp.linearCombination k (rowB i) y) =
      if i = a then y (some (v, p, 0)) else 0 := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]; split_ifs <;> simp
  | single d c =>
    rw [Finsupp.linearCombination_single, map_smul, smul_eq_mul, Finsupp.single_apply]
    rcases d with _ | ⟨v1, p1, a1⟩
    · simp [rowB]
    · simp only [rowB, Option.some.injEq, Prod.mk.injEq]
      by_cases h : a1 = 0
      · simp only [h, ite_true, cf_br, and_true]
        by_cases h1 : i = a <;> simp [h1, eq_comm (a := v1), eq_comm (a := p1)]
      · simp [h, Ne.symm h]

theorem dec_col {w : Idx m → Rg k m} {n : ℕ} (h : IsRed w) (hn : nrm w = n + 1) :
    ∃ w1 w2 : Idx m → Rg k m, (∀ i, w1 i ∈ Fl n) ∧ (∀ i, w2 i ∈ Fl n) ∧ w = X k m *ᵥ w1 + w2 := by
  have hw : ∀ i, w i ∈ Fl (n + 1) := nrm_le.1 hn.le
  have hX : ∀ i, (X k m *ᵥ w) i ∈ Fl (n + 1) := nrm_le.1 (h.trans hn.le)
  set u : Idx m → Rg k m := fun i => Finsupp.linearCombination k (colB i) (crd (w 0)) with hu
  refine ⟨-(X k m *ᵥ u), w - u, ?_, ?_, ?_⟩
  · intro i
    rw [Pi.neg_apply]
    refine Submodule.neg_mem _ ?_
    have : (X k m *ᵥ u) i =
        Finsupp.linearCombination k (fun b => ∑ j, x i j * colB j b) (crd (w 0)) := by
      rw [X_mulVec_apply]
      simp only [hu, Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum, Finset.smul_sum,
        mul_smul_comm]
      exact Finset.sum_comm
    rw [this]
    refine lc_mem _ (hw 0) ?_
    rintro (_ | ⟨v, q, v'⟩) hb
    · simp [colB]
    · simp only [len] at hb
      by_cases hv : v = 0
      · simp only [colB, hv, ite_true, sum_x_br]
        exact Fl_mono (by omega) (mrg_mem i q v')
      · simp [colB, hv]
  · intro i
    have h1 : u i ∈ Fl (n + 1) := by
      refine lc_mem _ (hw 0) ?_
      rintro (_ | ⟨v, q, v'⟩) hb
      · simp [colB]
      · simp only [colB]; split_ifs
        · exact Fl_mono hb (br_mem i q v')
        · simp
    refine mem_of_top (Submodule.sub_mem _ (hw i) h1) ?_
    intro b q v' hq
    subst hq
    rw [Pi.sub_apply, map_sub, sub_eq_zero, hu, cf_colB]
    by_cases h0 : (i, b) = (0, 0)
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ b = 0 := by simpa using h0
      rfl
    · have h2 := cf_mulVec hw 0 ⟨(i, b), h0⟩ v' 0
      rw [cf_eq_zero (hX 0) (by simp)] at h2
      simp only [ite_true] at h2
      have h3 := sub_eq_zero.1 h2.symm
      rw [h3]; rfl
  · rw [Matrix.mulVec_neg, mulVec_X_X]; simp

theorem dec_row {g : Idx m → Rg k m} {n : ℕ} (h : IsRedR g) (hn : nrm g = n + 1) :
    ∃ g1 g2 : Idx m → Rg k m, (∀ i, g1 i ∈ Fl n) ∧ (∀ i, g2 i ∈ Fl n) ∧ g = g1 ᵥ* X k m + g2 := by
  have hw : ∀ i, g i ∈ Fl (n + 1) := nrm_le.1 hn.le
  have hX : ∀ i, (g ᵥ* X k m) i ∈ Fl (n + 1) := nrm_le.1 (h.trans hn.le)
  set u : Idx m → Rg k m := fun i => Finsupp.linearCombination k (rowB i) (crd (g 0)) with hu
  refine ⟨-(u ᵥ* X k m), g - u, ?_, ?_, ?_⟩
  · intro j
    rw [Pi.neg_apply]
    refine Submodule.neg_mem _ ?_
    have : (u ᵥ* X k m) j =
        Finsupp.linearCombination k (fun b => ∑ i, rowB i b * x i j) (crd (g 0)) := by
      rw [vecMul_X_apply]
      simp only [hu, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, Finset.smul_sum,
        smul_mul_assoc]
      exact Finset.sum_comm
    rw [this]
    refine lc_mem _ (hw 0) ?_
    rintro (_ | ⟨v, p, a⟩) hb
    · simp [rowB]
    · simp only [len] at hb
      by_cases hv : a = 0
      · simp only [rowB, hv, ite_true]
        exact Fl_mono (by simp; omega) (sum_br_br_mem p v [] j)
      · simp [rowB, hv]
  · intro i
    have h1 : u i ∈ Fl (n + 1) := by
      refine lc_mem _ (hw 0) ?_
      rintro (_ | ⟨v, p, a⟩) hb
      · simp [rowB]
      · simp only [rowB]; split_ifs
        · exact Fl_mono hb (br_mem v p i)
        · simp
    refine mem_of_top (Submodule.sub_mem _ (hw i) h1) ?_
    intro v p a hp
    subst hp
    rw [Pi.sub_apply, map_sub, sub_eq_zero, hu, cf_rowB]
    by_cases h0 : (a, i) = (0, 0)
    · obtain ⟨rfl, rfl⟩ : a = 0 ∧ i = 0 := by simpa using h0
      rfl
    · have h2 := cf_vecMul hw v ⟨(a, i), h0⟩ 0 0
      rw [cf_eq_zero (hX 0) (by simp)] at h2
      simp only [ite_true] at h2
      have h3 := sub_eq_zero.1 h2.symm
      rw [h3]
      by_cases h4 : a = i
      · rw [ite_eq_left h4, ite_eq_left h4.symm]; rfl
      · rw [ite_eq_right h4, ite_eq_right (Ne.symm h4)]
  · rw [Matrix.neg_vecMul, vecMul_X_X]; simp

/-! ### Pairings -/

/-- If `f X` has degree one more than `f`, its leading coefficients are seen in place `0`. -/
theorem exists_top_row {f : Idx m → Rg k m} {n : ℕ} (hf : ∀ i, f i ∈ Fl n)
    (h : ¬ ∀ i, (f ᵥ* X k m) i ∈ Fl n) :
    ∃ v p, p.length = n ∧ cf v p 0 ((f ᵥ* X k m) 0) ≠ 0 := by
  push Not at h
  obtain ⟨j, hj⟩ := h
  obtain ⟨v, p, a, hp, hne⟩ := top_exists (vecMul_mem hf j) hj
  subst hp
  rw [top_vecMul hf] at hne
  exact ⟨v, p, rfl, fun h0 => hne (by rw [h0, ite_self])⟩

theorem exists_top_col {w : Idx m → Rg k m} {n : ℕ} (hw : ∀ i, w i ∈ Fl n)
    (h : ¬ ∀ i, (X k m *ᵥ w) i ∈ Fl n) :
    ∃ q v', q.length = n ∧ cf 0 q v' ((X k m *ᵥ w) 0) ≠ 0 := by
  push Not at h
  obtain ⟨j, hj⟩ := h
  obtain ⟨b, q, v', hq, hne⟩ := top_exists (mulVec_mem hw j) hj
  subst hq
  rw [top_mulVec hw] at hne
  exact ⟨q, v', rfl, fun h0 => hne (by rw [h0, ite_self])⟩

/-- `f` not reducible, `w` reducible: no cancellation in `f w`. -/
theorem pair_red {f w : Idx m → Rg k m} (hf : ¬ IsRedR f) (hw : IsRed w) (hw0 : w ≠ 0) :
    f ⬝ᵥ w ≠ 0 ∧ deg (f ⬝ᵥ w) = nrm f + nrm w := by
  obtain ⟨n, hn⟩ := red_pos hw hw0
  obtain ⟨w1, w2, h1, h2, he⟩ := dec_col hw hn
  obtain ⟨v, p, hp, hG⟩ := exists_top_row (mem_nrm f) (fun h => hf (nrm_le.2 h))
  obtain ⟨q, v', hq, hW⟩ := exists_top_col h1 (fun h => by
    have : nrm w ≤ n := by
      rw [he]; exact nrm_le.2 fun i => Submodule.add_mem _ (h i) (h2 i)
    omega)
  have hc : cf v (p ++ q) v' (f ⬝ᵥ w) ≠ 0 := by
    rw [he, dotProduct_add, map_add, top_triple (by rw [hp]; exact mem_nrm f) (by rwa [hq]),
      cf_eq_zero (dot_mem (mem_nrm f) h2) (by simp; omega), add_zero]
    exact mul_ne_zero hG hW
  refine ⟨fun h => hc (by rw [h, map_zero]), ?_⟩
  have h3 := not_mem_of_cf (n := nrm f + n) hc (by simp; omega)
  have h4 : f ⬝ᵥ w ∈ Fl (nrm f + n + 1) :=
    Fl_mono (by omega) (dot_mem (mem_nrm f) (mem_nrm w))
  rw [deg_eq h4 h3]; omega

/-- `g` reducible, `x` not reducible: no cancellation in `g x`. -/
theorem pair_redR {g w : Idx m → Rg k m} (hg : IsRedR g) (hg0 : g ≠ 0) (hw : ¬ IsRed w) :
    g ⬝ᵥ w ≠ 0 ∧ deg (g ⬝ᵥ w) = nrm g + nrm w := by
  obtain ⟨n, hn⟩ := redR_pos hg hg0
  obtain ⟨g1, g2, h1, h2, he⟩ := dec_row hg hn
  obtain ⟨q, v', hq, hW⟩ := exists_top_col (mem_nrm w) (fun h => hw (nrm_le.2 h))
  obtain ⟨v, p, hp, hG⟩ := exists_top_row h1 (fun h => by
    have : nrm g ≤ n := by
      rw [he]; exact nrm_le.2 fun i => Submodule.add_mem _ (h i) (h2 i)
    omega)
  have hc : cf v (p ++ q) v' (g ⬝ᵥ w) ≠ 0 := by
    rw [he, add_dotProduct, ← dotProduct_mulVec, map_add,
      top_triple (by rwa [hp]) (by rw [hq]; exact mem_nrm w),
      cf_eq_zero (dot_mem h2 (mem_nrm w)) (by simp; omega), add_zero]
    exact mul_ne_zero hG hW
  refine ⟨fun h => hc (by rw [h, map_zero]), ?_⟩
  have h3 := not_mem_of_cf (n := n + nrm w) hc (by simp; omega)
  have h4 : g ⬝ᵥ w ∈ Fl (n + nrm w + 1) :=
    Fl_mono (by omega) (dot_mem (mem_nrm g) (mem_nrm w))
  rw [deg_eq h4 h3]; omega

/-- Two vectors which both do not shrink are not joined to zero by `X`. -/
theorem triple_ne_zero {g w : Idx m → Rg k m} (hg : ¬ IsRedR g) (hw : ¬ IsRed w) :
    g ⬝ᵥ (X k m *ᵥ w) ≠ 0 := by
  obtain ⟨v, p, hp, hG⟩ := exists_top_row (mem_nrm g) (fun h => hg (nrm_le.2 h))
  obtain ⟨q, v', hq, hW⟩ := exists_top_col (mem_nrm w) (fun h => hw (nrm_le.2 h))
  intro h
  have := top_triple (by rw [hp]; exact mem_nrm g) (by rw [hq]; exact mem_nrm w) v v'
  rw [h, map_zero] at this
  exact mul_ne_zero hG hW this.symm

/-- For reducible `g`, `w` the triple product loses length. -/
theorem triple_red {g w : Idx m → Rg k m} (hg : IsRedR g) (hg0 : g ≠ 0) (hw : IsRed w)
    (hw0 : w ≠ 0) : deg (g ⬝ᵥ (X k m *ᵥ w)) < nrm g + nrm w := by
  obtain ⟨a, ha⟩ := redR_pos hg hg0
  obtain ⟨b, hb⟩ := red_pos hw hw0
  obtain ⟨g1, g2, h1, h2, he⟩ := dec_row hg ha
  obtain ⟨w1, w2, h3, h4, he'⟩ := dec_col hw hb
  have e : g ⬝ᵥ (X k m *ᵥ w) = -(g1 ⬝ᵥ (X k m *ᵥ w1)) - g1 ⬝ᵥ w2 - g2 ⬝ᵥ w1
      + g2 ⬝ᵥ (X k m *ᵥ w2) := by
    rw [he, he', mulVec_add, mulVec_X_X, add_dotProduct, dotProduct_add, dotProduct_add,
      ← dotProduct_mulVec, ← dotProduct_mulVec, mulVec_neg, mulVec_X_X]
    simp only [dotProduct_neg]
    abel
  have : g ⬝ᵥ (X k m *ᵥ w) ∈ Fl (a + b + 1) := by
    rw [e]
    refine Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.neg_mem _ ?_) ?_)
      ?_) ?_
    · exact Fl_mono (by omega) (dot_mem h1 (mulVec_mem h3))
    · exact Fl_mono (by omega) (dot_mem h1 h4)
    · exact Fl_mono (by omega) (dot_mem h2 h3)
    · exact Fl_mono (by omega) (dot_mem h2 (mulVec_mem h4))
  have := deg_le.2 this
  omega

/-- If `f x = 0` and both `f`, `x` are reducible, then some `X + lam` makes both shorter. -/
theorem shrink {f x : Idx m → Rg k m} (hf : IsRedR f) (hf0 : f ≠ 0) (hx : IsRed x) (hx0 : x ≠ 0)
    (h : f ⬝ᵥ x = 0) : ∃ lam : k, nrm (f ᵥ* X k m + lam • f) < nrm f := by
  obtain ⟨a, ha⟩ := redR_pos hf hf0
  obtain ⟨b, hb⟩ := red_pos hx hx0
  obtain ⟨f1, f2, h1, h2, he⟩ := dec_row hf ha
  obtain ⟨x1, x2, h3, h4, he'⟩ := dec_col hx hb
  obtain ⟨q0, u0, hq0, hX⟩ := exists_top_col h3 (fun h => by
    have : nrm x ≤ b := by
      rw [he']; exact nrm_le.2 fun i => Submodule.add_mem _ (h i) (h4 i)
    omega)
  set A := cf 0 q0 u0 ((X k m *ᵥ x1) 0)
  set B := cf 0 q0 u0 ((X k m *ᵥ x2) 0) with hB
  refine ⟨B / A, ?_⟩
  have e : f ⬝ᵥ x = f1 ⬝ᵥ (X k m *ᵥ x2) + f2 ⬝ᵥ (X k m *ᵥ x1) + (f2 ⬝ᵥ x2 - f1 ⬝ᵥ x1) := by
    rw [he, he', add_dotProduct, dotProduct_add, dotProduct_add,
      ← dotProduct_mulVec, ← dotProduct_mulVec, mulVec_X_X]
    simp only [dotProduct_neg]
    abel
  have hrel : ∀ v p, p.length = a → cf v p 0 ((f1 ᵥ* X k m) 0) * B +
      cf v p 0 ((f2 ᵥ* X k m) 0) * A = 0 := by
    intro v p hp
    have h5 := congrArg (cf v (p ++ q0) u0) e
    rw [h, map_zero, map_add, map_add, top_triple (by rwa [hp]) (by rwa [hq0]),
      top_triple (by rwa [hp]) (by rwa [hq0]),
      cf_eq_zero (n := a + b) (Submodule.sub_mem _ (dot_mem h2 h4) (dot_mem h1 h3))
        (by simp; omega), add_zero] at h5
    exact h5.symm
  rw [ha, Nat.lt_succ_iff, nrm_le]
  intro j
  have e2 : f ᵥ* X k m + (B / A) • f =
      (f2 ᵥ* X k m + (B / A) • (f1 ᵥ* X k m)) + ((B / A) • f2 - f1) := by
    conv_lhs => rw [he]
    rw [add_vecMul, vecMul_X_X, smul_add]; abel
  rw [e2]
  refine Submodule.add_mem _ ?_
    (Submodule.sub_mem _ (Submodule.smul_mem _ _ (h2 j)) (h1 j))
  refine mem_of_top (Submodule.add_mem _ (vecMul_mem h2 j)
    (Submodule.smul_mem _ _ (vecMul_mem h1 j))) ?_
  intro v p a' hp
  have h6 := hrel v p hp
  subst hp
  rw [Pi.add_apply, Pi.smul_apply, map_add, map_smul, top_vecMul h2, top_vecMul h1, smul_eq_mul]
  split_ifs
  · field_simp
    linear_combination h6
  · simp

end Kourovka1046
