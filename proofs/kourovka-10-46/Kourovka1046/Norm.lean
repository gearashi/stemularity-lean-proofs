module

public import Kourovka1046.Ring

@[expose] public section

open Finset Matrix

namespace Kourovka1046

variable {k : Type*} [Field k] {m : ℕ}

/-! ### Degrees -/

theorem mem_Fl_zero {r : Rg k m} (hr : r ∈ Fl 0) : ∃ c : k, r = algebraMap k _ c := by
  refine ⟨crd r none, ?_⟩
  apply crd_injective
  rw [Algebra.algebraMap_eq_smul_one, map_smul, show (1 : Rg k m) = bb none from rfl, crd_bb]
  ext b
  rcases b with _ | ⟨v, l, v'⟩
  · simp
  · have : crd r (some (v, l, v')) = 0 := by
      by_contra h
      have := mem_Fl.1 hr _ h
      simp [len] at this
    simp [this]

theorem top_exists {n : ℕ} {r : Rg k m} (hr : r ∈ Fl (n + 1)) (hr' : r ∉ Fl n) :
    ∃ v p a, p.length = n ∧ cf v p a r ≠ 0 := by
  rw [mem_Fl] at hr'
  push Not at hr'
  obtain ⟨b, hb, hn⟩ := hr'
  have h2 := mem_Fl.1 hr b hb
  rcases b with _ | ⟨v, p, a⟩
  · simp [len] at hn
  · simp only [len] at hn h2
    exact ⟨v, p, a, by omega, hb⟩

theorem mem_of_top {n : ℕ} {r : Rg k m} (hr : r ∈ Fl (n + 1))
    (h : ∀ v p a, p.length = n → cf v p a r = 0) : r ∈ Fl n := by
  by_contra hr'
  obtain ⟨v, p, a, hp, hne⟩ := top_exists hr hr'
  exact hne (h v p a hp)

theorem not_mem_of_cf {n : ℕ} {r : Rg k m} {v v' : Idx m} {l : List (Ctc m)}
    (h : cf v l v' r ≠ 0) (hn : n ≤ l.length) : r ∉ Fl n :=
  fun hr => h (cf_eq_zero hr (by omega))

/-- The degree of a ring element (`0` for the zero element). -/
noncomputable def deg (r : Rg k m) : ℕ := (crd r).support.sup len

theorem deg_le {r : Rg k m} {n : ℕ} : deg r ≤ n ↔ r ∈ Fl n := by
  rw [deg, Finset.sup_le_iff, mem_Fl]
  simp only [Finsupp.mem_support_iff]

theorem mem_deg (r : Rg k m) : r ∈ Fl (deg r) := deg_le.1 le_rfl

theorem deg_eq {r : Rg k m} {n : ℕ} (h1 : r ∈ Fl (n + 1)) (h2 : r ∉ Fl n) : deg r = n + 1 := by
  have := deg_le.2 h1
  have h3 := mt deg_le.1 h2
  omega

theorem algebraMap_mem (c : k) (n : ℕ) : algebraMap k (Rg k m) c ∈ Fl n := by
  rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ (one_mem' n)

theorem deg_smul {c : k} (hc : c ≠ 0) (r : Rg k m) : deg (c • r) = deg r := by
  apply le_antisymm
  · exact deg_le.2 (Submodule.smul_mem _ _ (mem_deg r))
  · have h : r = c⁻¹ • c • r := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [deg_le]
    nth_rewrite 2 [h]
    exact Submodule.smul_mem _ _ (mem_deg _)

theorem deg_neg (r : Rg k m) : deg (-r) = deg r := by
  have := deg_smul (c := (-1 : k)) (by simp) r
  rwa [neg_one_smul] at this

/-- The degree is additive on products, and the ring has no zero divisors. -/
theorem deg_mul {r s : Rg k m} (hr : r ≠ 0) (hs : s ≠ 0) :
    r * s ≠ 0 ∧ deg (r * s) = deg r + deg s := by
  rcases h1 : deg r with _ | a
  · obtain ⟨c, rfl⟩ := mem_Fl_zero (deg_le.1 h1.le)
    have hc : c ≠ 0 := by rintro rfl; simp at hr
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, deg_smul hc]
    exact ⟨smul_ne_zero hc hs, by simp⟩
  rcases h2 : deg s with _ | b
  · obtain ⟨c, rfl⟩ := mem_Fl_zero (deg_le.1 h2.le)
    have hc : c ≠ 0 := by rintro rfl; simp at hs
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, deg_smul hc, h1]
    exact ⟨smul_ne_zero hc hr, by simp⟩
  have hr1 : r ∈ Fl (a + 1) := deg_le.1 h1.le
  have hs1 : s ∈ Fl (b + 1) := deg_le.1 h2.le
  obtain ⟨v, p, i, hp, hi⟩ := top_exists hr1 (fun h => by have := deg_le.2 h; omega)
  obtain ⟨j, q, v', hq, hj⟩ := top_exists hs1 (fun h => by have := deg_le.2 h; omega)
  have key : ∃ c : Ctc m, cf v (p ++ c :: q) v' (r * s) ≠ 0 := by
    by_contra hall
    push Not at hall
    have h : ∀ c : Ctc m, cf v p c.1.1 r * cf c.1.2 q v' s -
        (if c.1.1 = c.1.2 then cf v p 0 r * cf 0 q v' s else 0) = 0 := fun c => by
      rw [← cf_mul (by rwa [hp]) (by rwa [hq])]; exact hall c
    by_cases hij : i = j
    · subst hij
      by_cases h0 : i = 0
      · subst h0
        have e1 := h ⟨(1, 1), by simp⟩
        have e2 := h ⟨(1, 0), by simp⟩
        simp only [ite_true] at e1
        rw [ite_eq_right (by simp), sub_zero] at e2
        rcases mul_eq_zero.1 e2 with h3 | h3
        · simp only [h3, zero_mul, zero_sub, neg_eq_zero] at e1
          exact mul_ne_zero hi hj e1
        · exact hj h3
      · have e1 := h ⟨(i, i), by simp [h0]⟩
        have e2 := h ⟨(0, i), by simp [h0]⟩
        simp only [ite_true] at e1
        rw [ite_eq_right (by simpa using Ne.symm h0), sub_zero] at e2
        rcases mul_eq_zero.1 e2 with h3 | h3
        · simp only [h3, zero_mul, sub_zero] at e1
          exact mul_ne_zero hi hj e1
        · exact hj h3
    · have e1 := h ⟨(i, j), by simp; rintro rfl rfl; exact hij rfl⟩
      rw [ite_eq_right (by simpa using hij), sub_zero] at e1
      exact mul_ne_zero hi hj e1
  obtain ⟨c, hc⟩ := key
  refine ⟨fun h => hc (by rw [h, map_zero]), ?_⟩
  have h3 := not_mem_of_cf (n := a + b + 1) hc (by simp; omega)
  have h4 : r * s ∈ Fl (a + b + 1 + 1) := Fl_mono (by omega) (mul_mem' hr1 hs1)
  rw [deg_eq h4 h3]; omega

instance : NoZeroDivisors (Rg k m) where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro a b h
    by_contra hh
    push Not at hh
    exact (deg_mul hh.1 hh.2).1 h

instance : Nontrivial (Rg k m) := ⟨⟨1, 0, fun h => by
  have := congrArg (fun r => crd r none) h
  rw [show (1 : Rg k m) = bb none from rfl, crd_bb] at this
  simp at this⟩⟩

/-! ### Norms of rows and columns -/

/-- The largest degree of an entry. -/
noncomputable def nrm (w : Idx m → Rg k m) : ℕ := univ.sup fun i => deg (w i)

theorem nrm_le {w : Idx m → Rg k m} {n : ℕ} : nrm w ≤ n ↔ ∀ i, w i ∈ Fl n := by
  simp [nrm, deg_le]

theorem mem_nrm (w : Idx m → Rg k m) : ∀ i, w i ∈ Fl (nrm w) := nrm_le.1 le_rfl

theorem deg_le_nrm (w : Idx m → Rg k m) (i : Idx m) : deg (w i) ≤ nrm w := deg_le.2 (mem_nrm w i)

theorem exists_deg_eq_nrm {w : Idx m → Rg k m} (hw : w ≠ 0) : ∃ i, w i ≠ 0 ∧ deg (w i) = nrm w := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (univ : Finset (Idx m)) ⟨0, mem_univ _⟩
    (fun i => deg (w i))
  by_cases h : w i = 0
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hw
    refine ⟨j, hj, ?_⟩
    have h1 : nrm w = 0 := by
      rw [nrm, hi, h]; simp [deg]
    have := deg_le_nrm w j
    omega
  · exact ⟨i, h, hi.symm⟩

theorem nrm_add_le (v w : Idx m → Rg k m) : nrm (v + w) ≤ max (nrm v) (nrm w) :=
  nrm_le.2 fun i => Submodule.add_mem _ (Fl_mono (le_max_left _ _) (mem_nrm v i))
    (Fl_mono (le_max_right _ _) (mem_nrm w i))

theorem nrm_neg (w : Idx m → Rg k m) : nrm (-w) = nrm w := by
  simp [nrm, deg_neg]

theorem nrm_add_eq {v w : Idx m → Rg k m} (h : nrm v < nrm w) : nrm (v + w) = nrm w := by
  apply le_antisymm
  · exact (nrm_add_le v w).trans (max_le h.le le_rfl)
  · by_contra hlt
    push Not at hlt
    have h1 := nrm_add_le (v + w) (-v)
    rw [nrm_neg, show v + w + -v = w by abel] at h1
    have := h1.trans_lt (max_lt hlt h)
    exact lt_irrefl _ this

/-- Norm of a column times a scalar. -/
theorem nrm_mul_right {w : Idx m → Rg k m} (hw : w ≠ 0) {c : Rg k m} (hc : c ≠ 0) :
    nrm (fun i => w i * c) = nrm w + deg c := by
  apply le_antisymm
  · exact nrm_le.2 fun i => mul_mem' (mem_nrm w i) (mem_deg c)
  · obtain ⟨i, hi, he⟩ := exists_deg_eq_nrm hw
    rw [← he, ← (deg_mul hi hc).2]
    exact deg_le_nrm (fun i => w i * c) i

/-- Norm of a scalar times a row. -/
theorem nrm_mul_left {w : Idx m → Rg k m} (hw : w ≠ 0) {c : Rg k m} (hc : c ≠ 0) :
    nrm (fun i => c * w i) = deg c + nrm w := by
  apply le_antisymm
  · exact nrm_le.2 fun i => mul_mem' (mem_deg c) (mem_nrm w i)
  · obtain ⟨i, hi, he⟩ := exists_deg_eq_nrm hw
    rw [← he, ← (deg_mul hc hi).2]
    exact deg_le_nrm (fun i => c * w i) i

theorem dot_mem {f w : Idx m → Rg k m} {a b : ℕ} (hf : ∀ i, f i ∈ Fl a) (hw : ∀ i, w i ∈ Fl b) :
    f ⬝ᵥ w ∈ Fl (a + b) :=
  Submodule.sum_mem _ fun i _ => mul_mem' (hf i) (hw i)

/-! ### The matrix `X` -/

variable (k m) in
/-- The generic matrix with `X * X = -1`. -/
noncomputable def X : Matrix (Idx m) (Idx m) (Rg k m) := Matrix.of x

theorem X_mul_X : X k m * X k m = -1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [X, Matrix.of_apply, x_rel, Matrix.neg_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem mulVec_X_X (w : Idx m → Rg k m) : X k m *ᵥ (X k m *ᵥ w) = -w := by
  rw [Matrix.mulVec_mulVec, X_mul_X, Matrix.neg_mulVec, Matrix.one_mulVec]

theorem vecMul_X_X (g : Idx m → Rg k m) : (g ᵥ* X k m) ᵥ* X k m = -g := by
  rw [Matrix.vecMul_vecMul, X_mul_X, Matrix.vecMul_neg, Matrix.vecMul_one]

theorem X_mulVec_apply (w : Idx m → Rg k m) (i : Idx m) :
    (X k m *ᵥ w) i = ∑ j, x i j * w j := rfl

theorem vecMul_X_apply (g : Idx m → Rg k m) (j : Idx m) :
    (g ᵥ* X k m) j = ∑ i, g i * x i j := rfl

theorem x_mem (i j : Idx m) : x (k := k) i j ∈ Fl 1 := br_mem i [] j

theorem mulVec_mem {w : Idx m → Rg k m} {n : ℕ} (hw : ∀ i, w i ∈ Fl n) (i : Idx m) :
    (X k m *ᵥ w) i ∈ Fl (n + 1) := by
  rw [X_mulVec_apply]
  exact Submodule.sum_mem _ fun j _ => x_mul_mem i j (hw j)

theorem vecMul_mem {g : Idx m → Rg k m} {n : ℕ} (hg : ∀ i, g i ∈ Fl n) (j : Idx m) :
    (g ᵥ* X k m) j ∈ Fl (n + 1) := by
  rw [vecMul_X_apply]
  exact Submodule.sum_mem _ fun i _ => mul_mem' (hg i) (x_mem i j)

theorem cf_x (v a i j : Idx m) : cf (k := k) v [] a (x i j) = if i = v ∧ j = a then 1 else 0 := by
  have := cf_br (k := k) v [] a i [] j
  simpa [br] using this

/-- Leading coefficients of `X w`. -/
theorem cf_mulVec {w : Idx m → Rg k m} {q : List (Ctc m)} (hw : ∀ i, w i ∈ Fl (q.length + 1))
    (b : Idx m) (c : Ctc m) (v' i : Idx m) :
    cf b (c :: q) v' ((X k m *ᵥ w) i) = if i = b then
      (cf c.1.2 q v' (w c.1.1) - if c.1.1 = c.1.2 then cf 0 q v' (w 0) else 0) else 0 := by
  rw [X_mulVec_apply, map_sum]
  have : ∀ j, cf b (c :: q) v' (x i j * w j) = if i = b then
      ((if j = c.1.1 then cf c.1.2 q v' (w j) else 0) -
        (if j = 0 then (if c.1.1 = c.1.2 then cf 0 q v' (w j) else 0) else 0)) else 0 := by
    intro j
    have h := cf_mul (p := []) (x_mem (k := k) i j) (hw j) b c v'
    rw [List.nil_append] at h
    rw [h, cf_x, cf_x]
    by_cases h1 : i = b <;> by_cases h2 : j = c.1.1 <;> by_cases h3 : j = 0 <;>
      by_cases h4 : c.1.1 = c.1.2 <;> simp only [h1, h2, h3, h4, true_and, false_and, ite_true,
        ite_false, one_mul, zero_mul, sub_zero, sub_self, ite_self, ite_mul]
  simp only [this]
  by_cases h1 : i = b
  · simp [h1, Finset.sum_sub_distrib]
  · simp [h1]

/-- Leading coefficients of `g X`. -/
theorem cf_vecMul {g : Idx m → Rg k m} {p : List (Ctc m)} (hg : ∀ i, g i ∈ Fl (p.length + 1))
    (v : Idx m) (c : Ctc m) (a j : Idx m) :
    cf v (p ++ [c]) a ((g ᵥ* X k m) j) = if j = a then
      (cf v p c.1.1 (g c.1.2) - if c.1.1 = c.1.2 then cf v p 0 (g 0) else 0) else 0 := by
  rw [vecMul_X_apply, map_sum]
  have : ∀ i, cf v (p ++ [c]) a (g i * x i j) = if j = a then
      ((if i = c.1.2 then cf v p c.1.1 (g i) else 0) -
        (if i = 0 then (if c.1.1 = c.1.2 then cf v p 0 (g i) else 0) else 0)) else 0 := by
    intro i
    rw [cf_mul (q := []) (hg i) (x_mem (k := k) i j) v c a, cf_x, cf_x]
    by_cases h1 : j = a <;> by_cases h2 : i = c.1.2 <;> by_cases h3 : i = 0 <;>
      by_cases h4 : c.1.1 = c.1.2 <;> simp only [h1, h2, h3, h4, and_true, and_false, ite_true,
        ite_false, mul_one, mul_zero, sub_zero, sub_self, ite_self, mul_ite]
  simp only [this]
  by_cases h1 : j = a
  · simp [h1, Finset.sum_sub_distrib]
  · simp [h1]

theorem cf_mulVec_const (ω : Idx m → k) (b v' i : Idx m) :
    cf b [] v' ((X k m *ᵥ fun j => algebraMap k _ (ω j)) i) = if i = b then ω v' else 0 := by
  rw [X_mulVec_apply, map_sum]
  simp only [← Algebra.commutes, ← Algebra.smul_def, map_smul, cf_x, smul_eq_mul]
  by_cases h : i = b <;> simp [h]

theorem cf_vecMul_const (ω : Idx m → k) (v a j : Idx m) :
    cf v [] a (((fun j => algebraMap k _ (ω j)) ᵥ* X k m) j) = if j = a then ω v else 0 := by
  rw [vecMul_X_apply, map_sum]
  simp only [← Algebra.smul_def, map_smul, cf_x, smul_eq_mul]
  by_cases h : j = a <;> simp [h]

theorem const_of_mem {w : Idx m → Rg k m} (hw : ∀ i, w i ∈ Fl 0) :
    ∃ ω : Idx m → k, w = fun i => algebraMap k _ (ω i) := by
  choose ω h using fun i => mem_Fl_zero (hw i)
  exact ⟨ω, funext h⟩

/-- The leading part of `X w` is a scalar multiple of the identity pattern. -/
theorem top_mulVec {w : Idx m → Rg k m} {q : List (Ctc m)} (hw : ∀ i, w i ∈ Fl q.length)
    (b v' i : Idx m) : cf b q v' ((X k m *ᵥ w) i) =
      if i = b then cf 0 q v' ((X k m *ᵥ w) 0) else 0 := by
  rcases q with _ | ⟨c, q⟩
  · obtain ⟨ω, rfl⟩ := const_of_mem hw
    simp [cf_mulVec_const]
  · rw [cf_mulVec hw, cf_mulVec hw]; simp

theorem top_vecMul {g : Idx m → Rg k m} {p : List (Ctc m)} (hg : ∀ i, g i ∈ Fl p.length)
    (v a j : Idx m) : cf v p a ((g ᵥ* X k m) j) =
      if j = a then cf v p 0 ((g ᵥ* X k m) 0) else 0 := by
  rcases List.eq_nil_or_concat' p with rfl | ⟨p, c, rfl⟩
  · obtain ⟨ω, rfl⟩ := const_of_mem hg
    simp [cf_vecMul_const]
  · have hg' : ∀ i, g i ∈ Fl (p.length + 1) := by simpa using hg
    rw [cf_vecMul hg', cf_vecMul hg']; simp

/-- Leading coefficients of `g X w` factor. -/
theorem top_triple {g w : Idx m → Rg k m} {p q : List (Ctc m)} (hg : ∀ i, g i ∈ Fl p.length)
    (hw : ∀ i, w i ∈ Fl q.length) (v v' : Idx m) :
    cf v (p ++ q) v' (g ⬝ᵥ (X k m *ᵥ w)) =
      cf v p 0 ((g ᵥ* X k m) 0) * cf 0 q v' ((X k m *ᵥ w) 0) := by
  rcases List.eq_nil_or_concat' p with rfl | ⟨p, c, rfl⟩
  · obtain ⟨ω, rfl⟩ := const_of_mem hg
    rw [dotProduct, map_sum, cf_vecMul_const]
    simp only [← Algebra.smul_def, map_smul, List.nil_append, smul_eq_mul, top_mulVec hw v]
    simp
  · have hg' : ∀ i, g i ∈ Fl (p.length + 1) := by simpa using hg
    rw [cf_vecMul hg', dotProduct, map_sum, List.append_assoc]
    simp only [List.singleton_append]
    have : ∀ i, cf v (p ++ c :: q) v' (g i * (X k m *ᵥ w) i) =
        (if i = c.1.2 then cf v p c.1.1 (g i) * cf 0 q v' ((X k m *ᵥ w) 0) else 0) -
        (if i = 0 then (if c.1.1 = c.1.2 then cf v p 0 (g i) * cf 0 q v' ((X k m *ᵥ w) 0)
          else 0) else 0) := by
      intro i
      rw [cf_mul (hg' i) (mulVec_mem hw i), top_mulVec hw c.1.2 v' i, top_mulVec hw 0 v' i]
      by_cases h2 : i = c.1.2 <;> by_cases h3 : i = 0 <;> by_cases h4 : c.1.1 = c.1.2 <;>
        simp only [h2, h3, h4, ite_true, ite_false, mul_zero, sub_zero, sub_self, ite_self, mul_ite]
    simp only [this, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    split_ifs <;> ring

end Kourovka1046
