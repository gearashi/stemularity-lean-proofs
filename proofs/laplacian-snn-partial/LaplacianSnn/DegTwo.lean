module

public import LaplacianSnn.DegThree

@[expose] public section

/-!
# A maximum at a vertex of degree two (Lemma A.3 and Appendix A.2)
-/

open Finset

set_option linter.unusedSectionVars false

namespace Snn

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Lemma A.3 -/
lemma two_nbrs {y : V → ℝ} (hy : Eig Gᶜ y) (hy0 : ∑ v, y v = 0) (hyn : ∃ v, y v ≠ 0)
    (hc : NoCut Gᶜ) (hn : 32 ≤ Fintype.card V) {p a b : V} (hab : a ≠ b)
    (hS : G.neighborFinset p = {a, b})
    (h7 : ((Gᶜ.neighborFinset p).filter (G.Adj b)).card ≤ 7)
    (hs : ∃ s ∈ Gᶜ.neighborFinset p, ¬ G.Adj a s ∧ ¬ G.Adj b s) :
    G.Adj a b ∧ ((Gᶜ.neighborFinset p).filter fun i => ¬ G.Adj a i ∧ ¬ G.Adj b i).card ≤ 2 := by
  have hdp : G.degree p = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hS, Finset.card_pair hab]
  have hgr := grounded_compl G hc p (by omega)
  set T := Gᶜ.neighborFinset p with hT
  have hpa : G.Adj p a := by rw [← SimpleGraph.mem_neighborFinset, hS]; simp
  have hpb : G.Adj p b := by rw [← SimpleGraph.mem_neighborFinset, hS]; simp
  have haT : a ∉ T := by simp [hT, hpa]
  have hbT : b ∉ T := by simp [hT, hpb]
  have hcT : (T.card : ℝ) = Fintype.card V - 3 := by
    rw [hT, SimpleGraph.card_neighborFinset_eq_degree, deg_compl, hdp]; push_cast; ring
  have hn' : (32 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  set m : ℝ := (T.card : ℝ) with hm
  set pa : V → ℝ := fun i => if Gᶜ.Adj i a then 1 else 0 with hpa'
  set wb : V → ℝ := fun i => if Gᶜ.Adj i b then 1 else 0 with hwb'
  have hsumS : ∀ (f : V → ℝ) i, ∑ j ∈ (G.neighborFinset p).filter (Gᶜ.Adj i), f j
      = pa i * f a + wb i * f b := by
    intro f i
    rw [hS, Finset.sum_filter, Finset.sum_pair hab]
    simp only [hpa', hwb']
    split_ifs <;> ring
  have hwgt : ∀ i, wgt G p i = pa i + wb i := by
    intro i
    have := hsumS (fun _ => 1) i
    unfold wgt
    simpa using this
  have pa0 : ∀ i, 0 ≤ pa i := fun i => by simp only [hpa']; split_ifs <;> norm_num
  have wb0 : ∀ i, 0 ≤ wb i := fun i => by simp only [hwb']; split_ifs <;> norm_num
  obtain ⟨z, hz⟩ := hgr.exists_sol pa
  obtain ⟨v, hv⟩ := hgr.exists_sol (fun _ => 1)
  have hz0 : ∀ i ∈ T, 0 ≤ z i := hgr.maxp z fun i hi => by rw [hz i hi]; exact pa0 i
  have hz1 : ∀ i ∈ T, z i ≤ 1 := by
    have := hgr.maxp (fun k => (-1) * z k + 1) fun i hi => by
      rw [Grounded.gl_add, Grounded.gl_smul, Grounded.gl_const, hz i hi, hwgt]
      linarith [wb0 i]
    intro i hi; linarith [this i hi]
  have hV1 : ∑ i ∈ T, v i ≤ m + 196 := by
    have hk : (T.filter fun i => wgt G p i = 0).card ≤ 7 := by
      refine le_trans (Finset.card_le_card ?_) h7
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, ?_⟩
      have h0 := hi.2
      rw [hwgt] at h0
      have h1 : wb i = 0 := by linarith [pa0 i, wb0 i]
      by_contra h2
      have h3 : Gᶜ.Adj i b := by
        rw [SimpleGraph.compl_adj]
        exact ⟨fun e => hbT (e ▸ hi.1), fun h => h2 h.symm⟩
      have h4 : wb i = 1 := ite_eq_left h3
      rw [h4] at h1; exact one_ne_zero h1
    have := hgr.total_le hv hk
    have hsq : Grounded.sq 7 = 140 := by simp [Grounded.sq, Finset.sum_range_succ]; norm_num
    rw [hsq] at this; push_cast at this; linarith
  -- the solution on `T`
  have hyT : ∀ i ∈ T, y i = y p * v i + y b + (y a - y b) * z i := by
    have := grounded_abs hgr (fun i => (y p * v i + y b + (y a - y b) * z i) + (-1) * y i)
      (fun _ => 0) fun i hi => by
        rw [Grounded.gl_add, Grounded.gl_add, Grounded.gl_add, Grounded.gl_smul,
          Grounded.gl_smul, Grounded.gl_smul, Grounded.gl_const, Grounded.gl_const, hz i hi,
          hv i hi, gl_eig G hy p hi, hsumS, hwgt]
        rw [show y p * 1 + y b * (pa i + wb i) + (y a - y b) * pa i
          + -1 * (y p + (pa i * y a + wb i * y b)) = 0 by ring]
        simp
    intro i hi
    have h1 := abs_nonpos_iff.1 (this i hi)
    linarith
  set Z := ∑ i ∈ T, z i with hZ
  set A := ∑ i ∈ T, pa i with hA
  set g := ∑ i ∈ T, wb i * z i with hg
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg hz0
  have hZm : Z ≤ m := by
    have := Finset.sum_le_card_nsmul T z 1 hz1
    simpa [hm] using this
  have hpv : ∑ i ∈ T, pa i * v i = Z := by
    have h1 := Grounded.gl_symm (H := Gᶜ) (T := T) (b := wgt G p) z v
    have h2 : ∑ i ∈ T, z i * gl Gᶜ T (wgt G p) v i = Z :=
      Finset.sum_congr rfl fun i hi => by rw [hv i hi, mul_one]
    have h3 : ∑ i ∈ T, v i * gl Gᶜ T (wgt G p) z i = ∑ i ∈ T, pa i * v i :=
      Finset.sum_congr rfl fun i hi => by rw [hz i hi, mul_comm]
    rw [h2, h3] at h1
    exact h1.symm
  have hpz : ∑ i ∈ T, pa i * z i = A - g := by
    have h1 := Grounded.flow (H := Gᶜ) (b := wgt G p) z (subset_refl T)
    rw [Finset.sum_congr rfl hz] at h1
    simp only [sdiff_self, Finset.bot_eq_empty, Finset.filter_empty, Finset.sum_empty,
      Finset.sum_const_zero, add_zero, hwgt, add_mul, Finset.sum_add_distrib] at h1
    linarith
  -- the equations at `p` and `a`, and orthogonality to the constants
  have hsumT : ∑ i ∈ T, y i = y p * ∑ i ∈ T, v i + m * y b + (y a - y b) * Z := by
    rw [Finset.sum_congr rfl hyT, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have hsumpT : ∑ i ∈ T, pa i * y i = y p * Z + y b * A + (y a - y b) * (A - g) := by
    rw [Finset.sum_congr rfl fun i hi => by rw [hyT i hi], ← hpz, ← hpv, hA, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hEp : ∑ i ∈ T, y i = (m - 1) * y p := by
    have := hy p; unfold ns at this
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at this; exact this
  have h0sum : y p + (y a + y b) + ∑ i ∈ T, y i = 0 := by
    rw [← hy0, split_univ G p y, hS, Finset.sum_pair hab]
  -- neighbours of `a` in the complement
  set e : ℝ := if G.Adj a b then 1 else 0 with he
  have hNa : ∀ f : V → ℝ, ∑ i ∈ Gᶜ.neighborFinset a, f i = ∑ i ∈ T, pa i * f i + (1 - e) * f b := by
    intro f
    have h1 : ∑ i ∈ Gᶜ.neighborFinset a, f i = ∑ i, if Gᶜ.Adj i a then f i else 0 := by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext i; simp [Gᶜ.adj_comm a i, -SimpleGraph.compl_adj]) fun _ _ => rfl
    rw [h1, split_univ G p, hS, Finset.sum_pair hab]
    have h2 : ¬ Gᶜ.Adj p a := by simp [hpa]
    have h3 : ¬ Gᶜ.Adj a a := by simp
    have h4 : (if Gᶜ.Adj b a then f b else 0) = (1 - e) * f b := by
      simp only [he, SimpleGraph.compl_adj, G.adj_comm b a, ne_eq, hab.symm, not_false_iff, true_and]
      split_ifs <;> simp_all
    rw [ite_eq_right h2, ite_eq_right h3, h4]
    have h5 : ∀ i, (if Gᶜ.Adj i a then f i else 0) = pa i * f i := by
      intro i; simp only [hpa']; split_ifs <;> simp
    simp_rw [h5]; ring
  have hEa : y p * Z + y b * A + (y a - y b) * (A - g) + (1 - e) * y b = (A + (1 - e) - 1) * y a := by
    have h1 := hy a; unfold ns at h1
    have h2 := hNa (fun _ => 1)
    rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one] at h2
    rw [hNa y, h2, hsumpT] at h1
    simpa using h1
  set V1 := ∑ i ∈ T, v i with hV1'
  have hm29 : 29 ≤ m := by linarith
  -- the two scalar equations of the proof
  have hyab : y a + y b = - m * y p := by linarith
  have E1 : (m ^ 2 / 2 + m - 1 - V1) * y p = (Z - m / 2) * (y a - y b) := by
    have h1 : y b = (- m * y p - (y a - y b)) / 2 := by linarith
    have h2 := hsumT
    rw [hEp] at h2
    have h3 : m * y b = m * ((- m * y p - (y a - y b)) / 2) := by rw [← h1]
    linarith
  have E2 : (2 * g + 1 - 2 * e) * (y a - y b) = (2 * Z - m) * y p := by
    linarith
  have hδ : y a - y b ≠ 0 := by
    intro h0
    have hcoef : 0 < m ^ 2 / 2 + m - 1 - V1 := by nlinarith
    rw [h0, mul_zero] at E1
    have hyp : y p = 0 := by
      rcases mul_eq_zero.1 E1 with h | h
      · exact absurd h hcoef.ne'
      · exact h
    rw [hyp, mul_zero] at hyab
    have hyb : y b = 0 := by linarith
    have hya : y a = 0 := by linarith
    obtain ⟨i, hi⟩ := hyn
    apply hi
    by_cases h1 : i = p
    · rw [h1, hyp]
    · by_cases h2 : G.Adj p i
      · have : i ∈ ({a, b} : Finset V) := by rw [← hS]; simpa using h2
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h <;> rw [h] <;> assumption
      · rw [hyT i (by simp [hT, h2, Ne.symm h1]), hyp, hyb, hya]; ring
  have hg2 : 2 * g + 1 - 2 * e < 2 := by
    have h1 : (2 * g + 1 - 2 * e) * (2 * (m ^ 2 / 2 + m - 1 - V1)) = (2 * Z - m) ^ 2 := by
      have h2 : ((2 * g + 1 - 2 * e) * (2 * (m ^ 2 / 2 + m - 1 - V1)) - (2 * Z - m) ^ 2)
          * (y a - y b) = 0 := by
        linear_combination (2 * (m ^ 2 / 2 + m - 1 - V1)) * E2 + 2 * (2 * Z - m) * E1
      rcases mul_eq_zero.1 h2 with h | h
      · linarith
      · exact absurd h hδ
    have h3 : (2 * Z - m) ^ 2 ≤ m ^ 2 := by nlinarith
    have h4 : m ^ 2 / 4 < m ^ 2 / 2 + m - 1 - V1 := by nlinarith
    by_contra hcon
    push Not at hcon
    nlinarith
  -- counting the common neighbours in the complement
  have hcount : ((T.filter fun i => ¬ G.Adj a i ∧ ¬ G.Adj b i).card : ℝ) ≤ 2 * g := by
    have h1 : 2 * g = ∑ i ∈ T, (pa i * (1 - z i) + wb i * z i) := by
      rw [Finset.sum_add_distrib]
      simp_rw [mul_sub, mul_one]
      rw [Finset.sum_sub_distrib, hpz]; ring
    rw [h1, Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum fun i hi => ?_
    have h2 := hz0 i hi
    have h3 := hz1 i hi
    split_ifs with h
    · have h4 : Gᶜ.Adj i a := by
        rw [SimpleGraph.compl_adj]; exact ⟨fun e => haT (e ▸ hi), fun h' => h.1 h'.symm⟩
      have h5 : Gᶜ.Adj i b := by
        rw [SimpleGraph.compl_adj]; exact ⟨fun e => hbT (e ▸ hi), fun h' => h.2 h'.symm⟩
      simp only [hpa', hwb', h4, h5, ite_true]; linarith
    · have := mul_nonneg (pa0 i) (sub_nonneg.2 h3)
      have := mul_nonneg (wb0 i) h2
      linarith
  have hge1 : (1 : ℝ) ≤ ((T.filter fun i => ¬ G.Adj a i ∧ ¬ G.Adj b i).card : ℝ) := by
    obtain ⟨s, hsT, hs⟩ := hs
    have : 0 < (T.filter fun i => ¬ G.Adj a i ∧ ¬ G.Adj b i).card :=
      Finset.card_pos.2 ⟨s, by rw [Finset.mem_filter]; exact ⟨hsT, hs⟩⟩
    exact_mod_cast this
  have hadj : G.Adj a b := by
    by_contra h
    have : e = 0 := by simp [he, h]
    rw [this] at hg2; linarith
  refine ⟨hadj, ?_⟩
  have he1 : e = 1 := by simp [he, hadj]
  rw [he1] at hg2
  have : ((T.filter fun i => ¬ G.Adj a i ∧ ¬ G.Adj b i).card : ℝ) < 3 := by linarith
  have : (T.filter fun i => ¬ G.Adj a i ∧ ¬ G.Adj b i).card < 3 := by exact_mod_cast this
  omega

end Snn
