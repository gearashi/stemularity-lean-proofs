module

public import LaplacianSnn.Far

@[expose] public section

/-!
# A maximum at a vertex of degree three (Lemma A.2 and Appendix A.1)
-/

open Finset

set_option linter.unusedSectionVars false

namespace Snn

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

lemma grounded_abs {H : SimpleGraph V} [DecidableRel H.Adj] {T : Finset V} {b : V → ℝ}
    (h : Grounded H T b) (u w : V → ℝ) (hu : ∀ i ∈ T, |gl H T b u i| ≤ gl H T b w i) :
    ∀ i ∈ T, |u i| ≤ w i := by
  have h1 := h.maxp (fun k => w k + (-1) * u k) fun i hi => by
    rw [Grounded.gl_add, Grounded.gl_smul]; have := (abs_le.1 (hu i hi)).2; linarith
  have h2 := h.maxp (fun k => w k + 1 * u k) fun i hi => by
    rw [Grounded.gl_add, Grounded.gl_smul]; have := (abs_le.1 (hu i hi)).1; linarith
  intro i hi
  rw [abs_le]
  constructor
  · have := h2 i hi; linarith
  · have := h1 i hi; linarith

/-- Lemma A.2 -/
lemma high_nbr {y : V → ℝ} (hy : Eig Gᶜ y) (hy0 : ∑ v, y v = 0) (hyn : ∃ v, y v ≠ 0)
    (hc : NoCut Gᶜ) (hn : 32 ≤ Fintype.card V) {v : V} (hv : G.degree v = 3)
    (hW : ((Gᶜ.neighborFinset v).filter fun w => ∀ u, G.Adj v u → G.Adj w u).card ≤ 2) :
    ∃ u, G.Adj v u ∧ 14 ≤ G.degree u := by
  have hgr := grounded_compl G hc v (by omega)
  set S := G.neighborFinset v with hS
  set T := Gᶜ.neighborFinset v with hT
  have hn' : (32 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hcS : S.card = 3 := by rw [hS, SimpleGraph.card_neighborFinset_eq_degree, hv]
  obtain ⟨z, hz⟩ := hgr.exists_sol (fun _ => 1)
  have hz0 : ∀ i ∈ T, 0 ≤ z i := hgr.maxp z fun i hi => by rw [hz i hi]; norm_num
  have hk : (T.filter fun i => wgt G v i = 0).card ≤ 2 := by
    refine le_trans (Finset.card_le_card ?_) hW
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨hi.1, fun u hu => ?_⟩
    have h0 := hi.2
    unfold wgt at h0
    have h0' : ((G.neighborFinset v).filter (Gᶜ.Adj i)).card = 0 := by exact_mod_cast h0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0'
    have h1 := h0' (x := u) (by simpa using hu)
    have hvi : Gᶜ.Adj v i := by simpa [hT] using hi.1
    rw [SimpleGraph.compl_adj] at h1 hvi
    by_contra h2
    exact h1 ⟨fun e => hvi.2 (e ▸ hu), h2⟩
  have hsum := fun W hW => hgr.sum_le hz hk (W := W) hW
  have hsq : Grounded.sq 2 = 5 := by simp [Grounded.sq, Finset.sum_range_succ]; norm_num
  rw [hsq] at hsum
  obtain ⟨u, huS, hmax⟩ := Finset.exists_max_image S (fun u => |y u|)
    (Finset.card_pos.1 (by omega))
  set μ := |y u| with hμ
  have hμ0 : 0 ≤ μ := abs_nonneg _
  have huv : G.Adj v u := by simpa [hS] using huS
  have h33 : ((Fintype.card V : ℝ) - 4) * |y v| ≤ 3 * μ := by
    have h1 := eig_compl G hy hy0 v
    unfold ns at h1
    have h2 : |∑ w ∈ S, y w| ≤ 3 * μ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul S _ μ fun i hi => hmax i hi).trans ?_
      rw [hcS]; simp
    rw [h1, abs_mul, hv] at h2
    have h3 : |((3 : ℕ) : ℝ) + 1 - Fintype.card V| = Fintype.card V - 4 := by
      rw [abs_of_nonpos] <;> push_cast <;> linarith
    rwa [h3] at h2
  have h34 : ∀ i ∈ T, |y i| ≤ |y v| * z i + μ := by
    refine grounded_abs hgr y (fun i => |y v| * z i + μ) fun i hi => ?_
    rw [Grounded.gl_add, Grounded.gl_smul, Grounded.gl_const, hz i hi, gl_eig G hy v hi, mul_one]
    refine (abs_add_le _ _).trans ?_
    refine add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ μ fun j hj => hmax j (Finset.mem_filter.1 hj).1).trans ?_
    unfold wgt; rw [nsmul_eq_mul, mul_comm]
  have hμpos : 0 < μ := by
    by_contra hneg
    have h0 : μ = 0 := le_antisymm (not_lt.1 hneg) hμ0
    have hyv : |y v| = 0 := by
      have := abs_nonneg (y v); nlinarith
    obtain ⟨i, hi⟩ := hyn
    apply hi
    rw [← abs_eq_zero]
    refine le_antisymm ?_ (abs_nonneg _)
    by_cases h1 : i = v
    · rw [h1, hyv]
    · by_cases h2 : G.Adj v i
      · have h3 : |y i| ≤ μ := hmax i (by simpa [hS] using h2)
        rwa [h0] at h3
      · have := h34 i (by simp [hT, h2, Ne.symm h1])
        rwa [h0, hyv, zero_mul, zero_add] at this
  refine ⟨u, huv, ?_⟩
  by_contra hdeg
  push Not at hdeg
  have hd13 : (G.degree u : ℝ) ≤ 13 := by exact_mod_cast (by omega : G.degree u ≤ 13)
  -- the neighbours of `u`
  set W := T.filter (G.Adj u) with hW'
  set S' := S.filter (G.Adj u) with hS'
  have hcard : (G.degree u : ℝ) = 1 + S'.card + W.card := by
    have := split_nbr G G huv.symm (fun _ => (1 : ℝ))
    simpa using this
  have h1 : |∑ w ∈ G.neighborFinset u, y w| ≤ |y v| + S'.card * μ + (|y v| * ∑ i ∈ W, z i + W.card * μ) := by
    rw [split_nbr G G huv.symm]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ μ fun j hj => hmax j (Finset.mem_filter.1 hj).1).trans ?_
      rw [nsmul_eq_mul]
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun i hi => h34 i (Finset.mem_filter.1 hi).1).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have h2 := eig_compl G hy hy0 u
  unfold ns at h2
  rw [h2, abs_mul, ← hμ, abs_of_nonpos (by linarith)] at h1
  have h3 := hsum W (Finset.filter_subset _ _)
  push_cast at h3
  have hyv := abs_nonneg (y v)
  have hS'0 : (0 : ℝ) ≤ S'.card := by positivity
  have h4 : |y v| * ∑ i ∈ W, z i ≤ |y v| * (3 * W.card + 5) :=
    mul_le_mul_of_nonneg_left (by linarith) hyv
  have h5 : |y v| * (3 * W.card + 6) ≤ |y v| * 42 :=
    mul_le_mul_of_nonneg_left (by linarith) hyv
  have h6 : ((Fintype.card V : ℝ) - 26) * μ ≤ 42 * |y v| := by nlinarith
  nlinarith

/-- Appendix A.1: a maximum at a vertex of degree three, with the maximum scaled to one -/
lemma deg_three {X y : V → ℝ} (hX : Eig G X) (hy : Eig Gᶜ y) (hy0 : ∑ v, y v = 0)
    (hyn : ∃ v, y v ≠ 0) (hc : NoCut Gᶜ) (hn : 32 ≤ Fintype.card V) {p : V}
    (hp : X p = 1) (hmax : ∀ v, X v ≤ 1) (hd : G.degree p = 3) : 13 / 5 ≤ pos2 X := by
  set S := G.neighborFinset p with hS
  set T := Gᶜ.neighborFinset p with hT
  have hcS : S.card = 3 := by rw [hS, SimpleGraph.card_neighborFinset_eq_degree, hd]
  have hsumS : ∑ w ∈ S, X w = 2 := by
    have := hX p; unfold ns at this; rw [this, hd, hp]; norm_num
  have hnn : ∀ w ∈ S, 0 ≤ X w := fun w hw =>
    nbr_max hX (p := p) (fun v => hp ▸ hmax v) (by simpa [hS] using hw)
  obtain ⟨u, huS, hu⟩ := Finset.exists_max_image S X (Finset.card_pos.1 (by omega))
  have hpu : G.Adj p u := by simpa [hS] using huS
  have hM : 2 / 3 ≤ X u := by
    have := Finset.sum_le_card_nsmul S X (X u) hu
    rw [hcS, hsumS] at this
    simp at this; linarith
  set U := T.filter (G.Adj u) with hU
  have hUsum : (U.card : ℝ) * X u - 1 ≤ ∑ w ∈ U, X w := by
    have h1 := hX u
    unfold ns at h1
    rw [split_nbr G G hpu.symm, hp] at h1
    have h2 : (G.degree u : ℝ) = 1 + (S.filter (G.Adj u)).card + U.card := by
      have := split_nbr G G hpu.symm (fun _ => (1 : ℝ)); simpa using this
    have h3 := Finset.sum_le_card_nsmul (S.filter (G.Adj u)) X (X u)
      fun i hi => hu i (Finset.mem_filter.1 hi).1
    rw [nsmul_eq_mul] at h3
    rw [h2] at h1
    linarith
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]; intro w; simp [hS, hT]; tauto
  have hpS : p ∉ S := by simp [hS]
  have hpT : p ∉ T := by simp [hT]
  have hSsq : ∑ w ∈ S, max (X w) 0 ^ 2 = ∑ w ∈ S, X w ^ 2 :=
    Finset.sum_congr rfl fun w hw => by rw [max_eq_left (hnn w hw)]
  -- lower bound for the positive part, for a subset of `T`
  have hpos : ∀ A ⊆ T, 1 + ∑ w ∈ S, X w ^ 2 + ∑ w ∈ A, max (X w) 0 ^ 2 ≤ pos2 X := by
    intro A hA
    have h1 := pos2_ge X (insert p (S ∪ A))
    have hpA : p ∉ A := fun h => hpT (hA h)
    rw [Finset.sum_insert (by simp [hpS, hpA]),
      Finset.sum_union (Finset.disjoint_of_subset_right hA hST), hp, hSsq] at h1
    norm_num at h1
    linarith
  rcases Nat.lt_or_ge U.card 3 with hm | hm
  · -- few neighbours: use Lemma A.2
    obtain ⟨v, hpv, hdv⟩ := high_nbr hy hy0 hyn hc hn hd (by
      refine le_trans (Finset.card_le_card ?_) (Nat.lt_succ_iff.1 hm)
      intro w hw
      rw [Finset.mem_filter] at hw
      rw [hU, Finset.mem_filter]
      exact ⟨hw.1, (hw.2 u hpu).symm⟩)
    have hvS : v ∈ S := by simpa [hS] using hpv
    have h1 := hX v
    unfold ns at h1
    rw [split_nbr G G hpv.symm, hp] at h1
    set W := T.filter (G.Adj v) with hW
    have hrest : ∑ w ∈ S.erase v, X w = 2 - X v := by
      rw [← hsumS, ← Finset.add_sum_erase _ _ hvS]; ring
    have h2 : ∑ w ∈ S.filter (G.Adj v), X w ≤ 2 - X v := by
      rw [← hrest]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i hi _ => hnn i (Finset.mem_of_mem_erase hi)
      intro i hi
      rw [Finset.mem_filter] at hi
      exact Finset.mem_erase.2 ⟨hi.2.ne', hi.1⟩
    have hsqS : X v ^ 2 + (2 - X v) ^ 2 / 2 ≤ ∑ w ∈ S, X w ^ 2 := by
      have h3 := sq_sum_le_card_mul_sum_sq (s := S.erase v) (f := X)
      rw [hrest, Finset.card_erase_of_mem hvS, hcS] at h3
      rw [← Finset.add_sum_erase _ _ hvS]
      norm_num at h3; linarith
    have hWc : (W.card : ℝ) ≤ (G.degree v : ℝ) - 1 := by
      have : (G.degree v : ℝ) = 1 + (S.filter (G.Adj v)).card + W.card := by
        have := split_nbr G G hpv.symm (fun _ => (1 : ℝ)); simpa using this
      have h0 : (0 : ℝ) ≤ (S.filter (G.Adj v)).card := by positivity
      linarith
    have hposW := hpos W (Finset.filter_subset _ _)
    have hdv' : (14 : ℝ) ≤ G.degree v := by exact_mod_cast hdv
    set d : ℝ := (G.degree v : ℝ) with hddef
    set P := ∑ w ∈ W, max (X w) 0 ^ 2 with hPdef
    have hP0 : 0 ≤ P := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hxv := hnn v hvS
    by_cases hsmall : X v ≤ 3 / 14
    · nlinarith
    push Not at hsmall
    have hpos1 : 0 ≤ d * X v - 3 := by nlinarith
    have h4 := cs_pos X W hpos1 (by linarith)
    have h5 : (d * X v - 3) ^ 2 ≤ (d - 1) * P := h4.trans (mul_le_mul_of_nonneg_right hWc hP0)
    -- reduce to degree 14
    have h6 : (14 * X v - 3) ^ 2 ≤ 13 * P := by
      by_contra hcon
      push Not at hcon
      have h7 : 13 * (d * X v - 3) ^ 2 < (d - 1) * (14 * X v - 3) ^ 2 := by
        nlinarith
      have h8 : (d - 1) * (14 * X v - 3) ^ 2 - 13 * (d * X v - 3) ^ 2
          = - (d - 14) * (13 * d * X v ^ 2 - 14 * X v ^ 2 + 6 * X v - 9 ) := by ring
      have h9 : 0 ≤ 13 * d * X v ^ 2 - 14 * X v ^ 2 + 6 * X v - 9 + 9 := by nlinarith
      nlinarith [mul_pos (sub_pos.2 hsmall) (sub_pos.2 hsmall), mul_nonneg (sub_nonneg.2 hdv') (sq_nonneg (X v))]
    nlinarith [sq_nonneg (X v - 110 / 431)]
  · have hm' : (3 : ℝ) ≤ U.card := by exact_mod_cast hm
    have h1 : (U.card : ℝ) / 3 ≤ ∑ w ∈ U, X w := by nlinarith
    have h2 := cs_pos X U (by positivity) h1
    have h3 : (U.card : ℝ) / 9 ≤ ∑ w ∈ U, max (X w) 0 ^ 2 := by
      have : (0 : ℝ) < U.card := by linarith
      by_contra hcon
      push Not at hcon
      nlinarith
    have h4 := hpos U (Finset.filter_subset _ _)
    have h5 := sq_sum_le_card_mul_sum_sq (s := S) (f := X)
    rw [hcS, hsumS] at h5
    norm_num at h5
    linarith

end Snn
