module

public import LaplacianSnn.DegTwo

@[expose] public section

/-!
# A maximum at a vertex of degree two, and Lemma 4.6
-/

open Finset

set_option linter.unusedSectionVars false

namespace Snn

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- the numerical end of Appendix A.2: (39) and (40) force `t` close to one -/
lemma fr_num {r : ℕ} (h3 : 3 ≤ r) (h9 : r ≤ 9) {t D N : ℝ} (ht : 1 / 2 ≤ t) (ht1 : t ≤ 1)
    (hD : 31 - (r : ℝ) ≤ D)
    (h39 : ((r : ℝ) * t + D * (1 - t) - 2) ^ 2 ≤ r * (N - 1 - t ^ 2 - (1 - t) ^ 2))
    (h40 : (r : ℝ) * (16 - r) * N ≤ 16 * (r - 1 + t) ^ 2) :
    (r = 3 → 19 / 20 < t) ∧ (4 ≤ r → (18 - (r : ℝ)) / 16 < t) := by
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast h3
  have hr9 : (r : ℝ) ≤ 9 := by exact_mod_cast h9
  have h1 : ((r : ℝ) - 2 + (31 - 2 * r) * (1 - t)) ^ 2 ≤ r * (N - 1 - t ^ 2 - (1 - t) ^ 2) := by
    refine le_trans ?_ h39
    apply pow_le_pow_left₀
    · nlinarith
    · nlinarith
  have h2 : (16 - (r : ℝ)) * ((r : ℝ) - 2 + (31 - 2 * r) * (1 - t)) ^ 2
      ≤ 16 * (r - 1 + t) ^ 2 - r * (16 - r) * (1 + t ^ 2 + (1 - t) ^ 2) := by
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 16 - r)
    linarith
  clear h1 h39 h40 hD
  constructor
  · rintro rfl
    norm_num at h2 ⊢
    by_contra hc; push Not at hc
    nlinarith
  · intro h4
    by_contra hc; push Not at hc
    interval_cases r <;> norm_num at h2 hc <;> nlinarith

set_option maxHeartbeats 2000000 in
/-- Appendix A.2 -/
lemma deg_two {X y : V → ℝ} (hX : Eig G X) (hX0 : ∑ v, X v = 0)
    (hpsd : ∀ z : V → ℝ, 2 * ∑ v, z v ^ 2 ≤ ∑ v, z v * ((G.degree v : ℝ) * z v - ns G z v)
      + 2 / (Fintype.card V : ℝ) * (∑ v, z v) ^ 2 + (∑ v, X v * z v) ^ 2 / ∑ v, X v ^ 2)
    (hy : Eig Gᶜ y) (hy0 : ∑ v, y v = 0) (hyn : ∃ v, y v ≠ 0) (hcG : NoCut G) (hc : NoCut Gᶜ)
    (hn : 32 ≤ Fintype.card V) {p s : V} (hp : X p = 1) (hmax : ∀ v, X v ≤ 1)
    (hd : G.degree p = 2) (hsp : s ≠ p) (hs1 : ¬ G.Adj p s)
    (hs2 : ∀ w, G.Adj p w → ¬ G.Adj s w) : 13 / 5 ≤ pos2 X := by
  have hEp := hX p
  unfold ns at hEp
  -- label the neighbours
  obtain ⟨a, b, hab, hS, hXab⟩ : ∃ a b, a ≠ b ∧ G.neighborFinset p = {a, b} ∧ X a ≤ X b := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_two] at hd
    obtain ⟨a, b, hab, hS⟩ := hd
    rcases le_total (X a) (X b) with h | h
    · exact ⟨a, b, hab, hS, h⟩
    · exact ⟨b, a, hab.symm, by rw [hS, Finset.pair_comm], h⟩
  have hpa : G.Adj p a := by rw [← SimpleGraph.mem_neighborFinset, hS]; simp
  have hpb : G.Adj p b := by rw [← SimpleGraph.mem_neighborFinset, hS]; simp
  rw [hS, Finset.sum_pair hab, hd, hp] at hEp
  norm_num at hEp
  set t := X b with ht
  have hXa : X a = 1 - t := by linarith
  have ht2 : 1 / 2 ≤ t := by linarith
  have ht1 : t ≤ 1 := hmax b
  set T := Gᶜ.neighborFinset p with hT
  have hn' : (32 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hcT : (T.card : ℝ) = Fintype.card V - 3 := by
    rw [hT, SimpleGraph.card_neighborFinset_eq_degree, deg_compl, hd]; push_cast; ring
  have hpT : p ∉ T := by simp [hT]
  have haT : a ∉ T := by simp [hT, hpa]
  have hbT : b ∉ T := by simp [hT, hpb]
  have hsT : s ∈ T := by simp [hT, hs1, hsp.symm]
  set U := T.filter (G.Adj b) with hU
  set W := T.filter (G.Adj a) with hW
  set e : ℝ := if G.Adj a b then 1 else 0 with he
  have hNb : ∀ f : V → ℝ, ∑ i ∈ G.neighborFinset b, f i = f p + e * f a + ∑ i ∈ U, f i := by
    intro f
    rw [split_nbr G G hpb.symm, hS, Finset.sum_filter, Finset.sum_pair hab]
    simp only [he, G.adj_comm b a, SimpleGraph.irrefl, ite_false, add_zero]
    split_ifs <;> simp <;> rfl
  have hNa : ∀ f : V → ℝ, ∑ i ∈ G.neighborFinset a, f i = f p + e * f b + ∑ i ∈ W, f i := by
    intro f
    rw [split_nbr G G hpa.symm, hS, Finset.sum_filter, Finset.sum_pair hab]
    simp only [he, SimpleGraph.irrefl, ite_false, zero_add]
    split_ifs <;> simp <;> rfl
  have hdb : (G.degree b : ℝ) = 1 + e + U.card := by simpa using hNb (fun _ => 1)
  have hda : (G.degree a : ℝ) = 1 + e + W.card := by simpa using hNa (fun _ => 1)
  have he01 : 0 ≤ e ∧ e ≤ 1 := by simp only [he]; split_ifs <;> norm_num
  have hEb : ∑ i ∈ U, X i = (e + U.card) * t - 1 - e * (1 - t) := by
    have := hX b; unfold ns at this; rw [hNb, hdb, hp, hXa] at this; linarith
  have hEa : ∑ i ∈ W, X i = (e + W.card) * (1 - t) - 1 - e * t := by
    have := hX a; unfold ns at this; rw [hNa, hda, hp, hXa] at this; linarith
  have hUT : U ⊆ T := Finset.filter_subset _ _
  -- the positive part
  have hpos : 1 + t ^ 2 + (1 - t) ^ 2 + ∑ w ∈ U, max (X w) 0 ^ 2 ≤ pos2 X := by
    have h1 := pos2_ge X (insert p (insert a (insert b U)))
    have h2 : p ∉ insert a (insert b U) := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hpa.ne, hpb.ne, fun h => hpT (hUT h)⟩
    have h3 : a ∉ insert b U := by
      simp only [Finset.mem_insert, not_or]; exact ⟨hab, fun h => haT (hUT h)⟩
    rw [Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_insert fun h => hbT (hUT h),
      hp, hXa, ← ht, max_eq_left (by linarith : (0 : ℝ) ≤ 1 - t),
      max_eq_left (by linarith : (0 : ℝ) ≤ t)] at h1
    norm_num at h1; linarith
  set P := ∑ w ∈ U, max (X w) 0 ^ 2 with hP
  rcases Nat.lt_or_ge U.card 8 with hk | hk
  · -- Case 2
    obtain ⟨hadj, hZ⟩ := two_nbrs hy hy0 hyn hc hn hab hS (Nat.lt_succ_iff.1 hk)
      ⟨s, hsT, fun h => hs2 a hpa h.symm, fun h => hs2 b hpb h.symm⟩
    have he1 : e = 1 := by simp [he, hadj]
    rw [he1] at hdb hda hEb hEa
    set r := U.card + 2 with hr
    have hrR : (r : ℝ) = U.card + 2 := by rw [hr]; push_cast; ring
    have hr9 : r ≤ 9 := by omega
    -- `U` is not empty, since `a` is no cut vertex
    have hr3 : 3 ≤ r := by
      by_contra hcon
      have hUe : U = ∅ := by rw [← Finset.card_eq_zero]; omega
      obtain ⟨u, hu, w, hw, hwa, huw⟩ := hcG a {p, b} (by simp [hpa.ne', hab]) ⟨p, by simp⟩
        ⟨s, by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
               exact ⟨hsp, fun h => hbT (h ▸ hsT)⟩, fun h => haT (h ▸ hsT)⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu hw
      rcases hu with rfl | rfl
      · have : w ∈ ({a, b} : Finset V) := by rw [← hS]; simpa using huw
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h
        · exact hwa h
        · exact hw.2 h
      · have : w ∈ U := by
          rw [hU, Finset.mem_filter]
          refine ⟨?_, huw⟩
          have : ¬ G.Adj p w := by
            intro h
            have : w ∈ ({a, u} : Finset V) := by rw [← hS]; simpa using h
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h | h
            · exact hwa h
            · exact hw.2 h
          simp [hT, this, Ne.symm hw.1]
        rw [hUe] at this; simp at this
    have hr3' : (3 : ℝ) ≤ r := by exact_mod_cast hr3
    have hr9' : (r : ℝ) ≤ 9 := by exact_mod_cast hr9
    -- the coefficients `c = 1` on common neighbours, `-1` on common nonneighbours
    set c : V → ℝ := fun i => (if G.Adj b i then 1 else 0) + (if G.Adj a i then 1 else 0) - 1 with hcdef
    have hcs : ∑ i ∈ T, c i ^ 2 ≤ r := by
      have h1 : ∀ i, c i ^ 2 ≤ (if G.Adj b i then 1 else 0)
          + (if ¬ G.Adj a i ∧ ¬ G.Adj b i then 1 else 0) := by
        intro i; simp only [hcdef]; by_cases h1 : G.Adj a i <;> by_cases h2 : G.Adj b i <;> simp [h1, h2]
      refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      have : ((T.filter fun i => ¬ G.Adj a i ∧ ¬ G.Adj b i).card : ℝ) ≤ 2 := by exact_mod_cast hZ
      rw [← hU]; linarith
    have hdaT : 31 - (r : ℝ) ≤ G.degree a := by
      have h1 : (T.card : ℝ) ≤ U.card + W.card
          + (T.filter fun i => ¬ G.Adj a i ∧ ¬ G.Adj b i).card := by
        have : T ⊆ U ∪ W ∪ (T.filter fun i => ¬ G.Adj a i ∧ ¬ G.Adj b i) := by
          intro i hi
          simp only [hU, hW, Finset.mem_union, Finset.mem_filter, hi, true_and]; tauto
        have h2 := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
        have h3 := Finset.card_union_le U W
        exact_mod_cast h2.trans (by omega)
      have h2 : ((T.filter fun i => ¬ G.Adj a i ∧ ¬ G.Adj b i).card : ℝ) ≤ 2 := by exact_mod_cast hZ
      linarith
    have hcX : ∑ i ∈ T, c i * X i = r * t + G.degree a * (1 - t) - 2 := by
      have h1 : ∑ i ∈ T, X i = -2 := by
        have := split_univ G p X
        rw [hX0, hS, Finset.sum_pair hab, hp, hXa, ← ht, ← hT] at this; linarith
      have h2 : ∀ i, c i * X i = (if G.Adj b i then X i else 0) + (if G.Adj a i then X i else 0) - X i := by
        intro i; simp only [hcdef]; split_ifs <;> ring
      simp_rw [h2]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
        ← hU, ← hW, hEb, hEa, h1, hda, hrR]; ring
    set N := ∑ v, X v ^ 2 with hN
    have hNT : ∑ i ∈ T, X i ^ 2 = N - 1 - t ^ 2 - (1 - t) ^ 2 := by
      have := split_univ G p (fun v => X v ^ 2)
      rw [hS, Finset.sum_pair hab, hp, hXa, ← ht, ← hT] at this; linarith
    have hNpos : 0 < N := by
      have : 0 ≤ ∑ i ∈ T, X i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith [sq_nonneg t, sq_nonneg (1 - t)]
    have h39 : ((r : ℝ) * t + G.degree a * (1 - t) - 2) ^ 2 ≤ r * (N - 1 - t ^ 2 - (1 - t) ^ 2) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq T c X
      rw [hcX, hNT] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right hcs ?_)
      rw [← hNT]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h40 : (r : ℝ) * (16 - r) * N ≤ 16 * (r - 1 + t) ^ 2 := by
      set z : V → ℝ := fun v => if v = b then 1 else if v = p then (r : ℝ) - 1 else 0 with hz
      have hzb : z b = 1 := by simp [hz]
      have hzp : z p = r - 1 := by simp [hz, hpb.ne]
      have hsum : ∀ f : V → ℝ, (∀ v, v ≠ b → v ≠ p → f v = 0) → ∑ v, f v = f b + f p := by
        intro f hf
        rw [← Finset.sum_pair hpb.ne']
        symm
        apply Finset.sum_subset (subset_univ _)
        intro v _ hv
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        exact hf v hv.1 hv.2
      have hz' : ∀ v, v ≠ b → v ≠ p → z v = 0 := fun v h1 h2 => by simp [hz, h1, h2]
      have hnb : ns G z b = r - 1 := by
        unfold ns; rw [hNb, hzp, hz' a hab hpa.ne', Finset.sum_eq_zero]
        · ring
        · intro i hi
          exact hz' i (fun h => hbT (hUT (h ▸ hi))) (fun h => hpT (hUT (h ▸ hi)))
      have hnp : ns G z p = 1 := by
        unfold ns; rw [hS, Finset.sum_pair hab, hz' a hab hpa.ne', hzb]; ring
      have h1 := hpsd z
      rw [hsum (fun v => z v ^ 2) fun v h1 h2 => by rw [hz' v h1 h2]; ring,
        hsum (fun v => z v * ((G.degree v : ℝ) * z v - ns G z v)) fun v h1 h2 => by
          rw [hz' v h1 h2]; ring,
        hsum z hz', hsum (fun v => X v * z v) fun v h1 h2 => by rw [hz' v h1 h2]; ring] at h1
      rw [hnb, hnp, hzb, hzp, hp, ← ht, hd, hdb] at h1
      have h2 : (2 : ℝ) / Fintype.card V ≤ 1 / 16 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have h3 : (r : ℝ) * (16 - r) / 16 ≤ (r - 1 + t) ^ 2 / N := by
        have h4 : (2 : ℝ) / Fintype.card V * (1 + (r - 1)) ^ 2 ≤ 1 / 16 * (1 + (r - 1)) ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        have h5 : (t * 1 + 1 * ((r : ℝ) - 1)) ^ 2 / N = (r - 1 + t) ^ 2 / N := by ring
        rw [h5] at h1
        have h6 : (U.card : ℝ) = r - 2 := by linarith
        rw [h6] at h1
        push_cast at h1
        linarith
      rw [le_div_iff₀ hNpos] at h3
      linarith
    obtain ⟨hf3, hf4⟩ := fr_num hr3 hr9 ht2 ht1 hdaT h39 h40
    have hUX : ∑ i ∈ U, X i = r * t - 2 := by rw [hEb, hrR]; ring
    have hUc : (U.card : ℝ) = r - 2 := by linarith
    rcases Nat.lt_or_ge r 4 with h4 | h4
    · have hr' : r = 3 := by omega
      have h5 := hf3 hr'
      have h6 : (r : ℝ) = 3 := by exact_mod_cast hr'
      have h7 := cs_pos X U (s := 17 / 20) (by norm_num) (by rw [hUX, h6]; linarith)
      rw [hUc, h6] at h7
      nlinarith
    · have h5 := hf4 h4
      have h6 : ((r : ℝ) - 2) * (16 - r) / 16 ≤ ∑ i ∈ U, X i := by rw [hUX]; nlinarith
      have h7 := cs_pos X U (by apply div_nonneg _ (by norm_num); nlinarith) h6
      rw [hUc] at h7
      have h8 : ((r : ℝ) - 2) * (16 - r) ^ 2 / 256 ≤ P := by
        have h9 : (0 : ℝ) < r - 2 := by linarith
        have : ((r : ℝ) - 2) * ((r - 2) * (16 - r) ^ 2 / 256) ≤ (r - 2) * P := by
          calc _ = ((r - 2) * (16 - (r : ℝ)) / 16) ^ 2 := by ring
            _ ≤ _ := h7
        exact le_of_mul_le_mul_left this h9
      have h9 : (11 : ℝ) / 10 ≤ ((r : ℝ) - 2) * (16 - r) ^ 2 / 256 := by
        clear_value r
        interval_cases r <;> norm_num
      nlinarith [sq_nonneg (t - 1 / 2)]
  · -- Case 1
    have hk' : (8 : ℝ) ≤ U.card := by exact_mod_cast hk
    have h1 : ((U.card : ℝ) - 2) / 2 ≤ ∑ i ∈ U, X i := by
      rw [hEb]; nlinarith
    have h2 := cs_pos X U (by linarith) h1
    have h3 : 11 / 10 ≤ P := by
      by_contra hcon
      push Not at hcon
      nlinarith
    nlinarith [sq_nonneg (t - 1 / 2)]

/-- Lemma 4.6, first inequality, at the maximum of a far pair -/
lemma five_thirteen {x y : V → ℝ} (hx : One G x) (hy : One Gᶜ y) (hn : 32 ≤ Fintype.card V)
    {p s : V} (hps : FarPair G x p s) : 13 * x p ^ 2 ≤ 5 * pos2 x := by
  have hcG : NoCut G := noCut hx hy
  have hcG' : NoCut Gᶜ := by
    have hx' : One Gᶜᶜ x := by
      have e : Gᶜᶜ = G := compl_compl G
      convert hx
    exact noCut hy hx'
  have hE : Eig G x := hx.eig
  have hx0 := hps.pos
  set X : V → ℝ := fun v => (x p)⁻¹ * x v with hXdef
  have hXp : X p = 1 := by simp [hXdef, hx0.ne']
  have hXmax : ∀ v, X v ≤ 1 := fun v => by
    rw [← hXp]; exact mul_le_mul_of_nonneg_left (hps.max v) (inv_nonneg.2 hx0.le)
  have hXE : Eig G X := by
    intro v; have := hE v; unfold ns at this ⊢; rw [← Finset.mul_sum, this]; ring
  have hX0 : ∑ v, X v = 0 := by rw [← Finset.mul_sum, hx.sum_zero, mul_zero]
  have hXpos : pos2 X = pos2 x / x p ^ 2 := by
    unfold pos2
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    have : max (X v) 0 = (x p)⁻¹ * max (x v) 0 := by
      rw [mul_max_of_nonneg _ _ (inv_nonneg.2 hx0.le), mul_zero]
    rw [this]; field_simp
  have key : 13 / 5 ≤ pos2 X → 13 * x p ^ 2 ≤ 5 * pos2 x := by
    intro h
    rw [hXpos, le_div_iff₀ (by positivity)] at h; linarith
  -- no vertex of degree at most one
  have hd2 : 2 ≤ G.degree p := by
    by_contra hcon
    have h1 := hE p
    have h2 : (G.degree p : ℝ) ≤ 1 := by exact_mod_cast (by omega : G.degree p ≤ 1)
    have h3 := hE.diff p
    rcases Nat.lt_or_ge (G.degree p) 1 with h | h
    · have : G.neighborFinset p = ∅ := by
        rw [← Finset.card_eq_zero, SimpleGraph.card_neighborFinset_eq_degree]; omega
      rw [this, Finset.sum_empty] at h3; linarith
    · have hd1 : G.degree p = 1 := by omega
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_one] at hd1
      obtain ⟨w, hw⟩ := hd1
      have hpw : G.Adj p w := by rw [← SimpleGraph.mem_neighborFinset, hw]; simp
      have hsp : s ≠ p := fun e => by have := hps.neg; rw [e] at this; linarith
      obtain ⟨u, hu, v, hv, hvw, huv⟩ := hcG w {p} (by simp [hpw.ne']) ⟨p, by simp⟩
        ⟨s, by simpa using hsp, fun e => hps.nadj (e ▸ hpw)⟩
      rw [Finset.mem_singleton] at hu
      subst hu
      have : v ∈ ({w} : Finset V) := by rw [← hw]; simpa using huv
      exact hvw (by simpa using this)
  rcases Nat.lt_or_ge (G.degree p) 4 with h4 | h4
  · rcases Nat.lt_or_ge (G.degree p) 3 with h3 | h3
    · have hd : G.degree p = 2 := by omega
      apply key
      refine deg_two hXE hX0 ?_ hy.eig hy.sum_zero hy.exists_ne hcG hcG' hn hXp hXmax hd ?_
        hps.nadj hps.ncom
      · intro z
        have h1 := hx.psd z
        have h2 : (∑ v, X v * z v) ^ 2 / ∑ v, X v ^ 2 = (∑ v, x v * z v) ^ 2 := by
          have e1 : ∑ v, X v * z v = (x p)⁻¹ * ∑ v, x v * z v := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by simp only [hXdef]; ring
          have e2 : ∑ v, X v ^ 2 = (x p)⁻¹ ^ 2 := by
            simp only [hXdef, mul_pow]; rw [← Finset.mul_sum, hx.unit, mul_one]
          rw [e1, e2, mul_pow]; field_simp
        rw [h2]; exact h1
      · intro e; have := hps.neg; rw [e] at this; linarith
    · have hd : G.degree p = 3 := by omega
      exact key (deg_three hXE hy.eig hy.sum_zero hy.exists_ne hcG' hn hXp hXmax hd)
  · have h1 := deg_bound hE hx0.le (by omega : 1 ≤ G.degree p)
    have h5 : (4 : ℝ) ≤ G.degree p := by exact_mod_cast h4
    have h6 : 0 ≤ x p ^ 2 := sq_nonneg _
    have h7 : 13 * (G.degree p : ℝ) ≤ 5 * ((G.degree p : ℝ) ^ 2 - G.degree p + 1) := by nlinarith
    have h8 : (0 : ℝ) < G.degree p := by linarith
    have : (G.degree p : ℝ) * (13 * x p ^ 2) ≤ G.degree p * (5 * pos2 x) := by nlinarith
    exact le_of_mul_le_mul_left this h8

end Snn
