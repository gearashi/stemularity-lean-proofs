module

public import LaplacianSnn.Compare

@[expose] public section

/-!
# Dominating pairs (Lemma 4.16)
-/

open Finset

set_option linter.unusedSectionVars false

namespace Snn

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- the star of `u` without `v`: exact value of `∑ (x u - x w)²` -/
lemma star_sum {x : V → ℝ} (hEx : Eig G x) {u v : V} (huv : G.Adj u v) :
    ∑ w ∈ (G.neighborFinset u).erase v, (x u - x w) ^ 2
      = ∑ w ∈ (G.neighborFinset u).erase v, x w ^ 2 - ((G.degree u : ℝ) - 1) * x u ^ 2
        + 2 * x u * x v := by
  have h1 := hEx u
  unfold ns at h1
  have hmem : v ∈ G.neighborFinset u := by simpa using huv
  rw [← Finset.add_sum_erase _ _ hmem] at h1
  have h2 : ((G.neighborFinset u).erase v).card = (G.degree u : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hmem, SimpleGraph.card_neighborFinset_eq_degree, Nat.cast_sub]
    · simp
    · rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.2 ⟨v, hmem⟩
  have h3 : ∀ w, (x u - x w) ^ 2 = x u ^ 2 - 2 * x u * x w + x w ^ 2 := fun w => by ring
  simp_rw [h3]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, h2, show ∑ w ∈ (G.neighborFinset u).erase v, x w
      = ((G.degree u : ℝ) - 1) * x u - x v by linarith]
  ring

/-- the bound (16): a vertex of large degree has a small entry -/
lemma entry_le {x : V → ℝ} (hEx : Eig G x) (hx0 : ∑ v, x v = 0) {j : ℝ} {u : V}
    (hu : (Fintype.card V : ℝ) - 1 - j ≤ G.degree u) :
    (G.degree u : ℝ) ^ 2 * x u ^ 2 ≤ j * ∑ w ∈ Gᶜ.neighborFinset u, x w ^ 2 := by
  have h1 := split_univ G u x
  have h2 := hEx u
  unfold ns at h2
  rw [hx0, h2] at h1
  have h3 : (G.degree u : ℝ) * x u = - ∑ w ∈ Gᶜ.neighborFinset u, x w := by linarith
  have h4 := sq_sum_le_card_mul_sum_sq (s := Gᶜ.neighborFinset u) (f := x)
  rw [SimpleGraph.card_neighborFinset_eq_degree, deg_compl] at h4
  calc _ = (∑ w ∈ Gᶜ.neighborFinset u, x w) ^ 2 := by rw [← mul_pow, h3]; ring
    _ ≤ _ := h4
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- the two neighbourhoods of a dominating pair cover all other vertices -/
lemma cover_le {x : V → ℝ} (hx1 : ∑ v, x v ^ 2 = 1) {q r : V}
    (hdom : ∀ w, w ≠ q → w ≠ r → G.Adj q w ∨ G.Adj r w) :
    1 - x q ^ 2 - x r ^ 2 ≤ ∑ w ∈ (G.neighborFinset q).erase r, x w ^ 2
      + ∑ w ∈ (G.neighborFinset r).erase q, x w ^ 2 := by
  have h2 : ∑ w ∈ (G.neighborFinset q).erase r ∪ (G.neighborFinset r).erase q, x w ^ 2
      ≤ ∑ w ∈ (G.neighborFinset q).erase r, x w ^ 2 + ∑ w ∈ (G.neighborFinset r).erase q, x w ^ 2 := by
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h1 : (univ : Finset V)
      ⊆ {q, r} ∪ ((G.neighborFinset q).erase r ∪ (G.neighborFinset r).erase q) := by
    intro w _
    by_cases h1 : w = q
    · simp [h1]
    by_cases h2 : w = r
    · simp [h2]
    rcases hdom w h1 h2 with h | h
    · simp [h, h2]
    · simp [h, h1]
  have h3 := Finset.sum_le_sum_of_subset_of_nonneg h1 (f := fun w => x w ^ 2)
    fun _ _ _ => sq_nonneg _
  rw [hx1] at h3
  have h4 := Finset.sum_union_inter (s₁ := {q, r})
    (s₂ := (G.neighborFinset q).erase r ∪ (G.neighborFinset r).erase q) (f := fun w => x w ^ 2)
  have h5 : 0 ≤ ∑ w ∈ {q, r} ∩ ((G.neighborFinset q).erase r ∪ (G.neighborFinset r).erase q),
    x w ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h6 : ∑ w ∈ ({q, r} : Finset V), x w ^ 2 ≤ x q ^ 2 + x r ^ 2 := by
    by_cases h : q = r
    · subst h; simp; positivity
    · rw [Finset.sum_pair h]
  linarith

/-- the complement neighbourhoods of a dominating pair are disjoint -/
lemma compl_le {x : V → ℝ} (hx1 : ∑ v, x v ^ 2 = 1) {q r : V}
    (hdom : ∀ w, w ≠ q → w ≠ r → G.Adj q w ∨ G.Adj r w) :
    ∑ w ∈ Gᶜ.neighborFinset q, x w ^ 2 + ∑ w ∈ Gᶜ.neighborFinset r, x w ^ 2 ≤ 1 := by
  rw [← Finset.sum_union, ← hx1]
  · exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  · rw [Finset.disjoint_left]
    intro w h1 h2
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj] at h1 h2
    rcases hdom w h1.1.symm h2.1.symm with h | h
    · exact h1.2 h
    · exact h2.2 h

/-- (17), first part -/
lemma seventeen_a {D j a b s t A B : ℝ} (hD : 0 < D) (hj : 0 ≤ j) (ha : D ≤ a) (hb : D ≤ b)
    (h1 : a ^ 2 * s ^ 2 ≤ j * A) (h2 : b ^ 2 * t ^ 2 ≤ j * B) (hAB : A + B ≤ 1) :
    s ^ 2 + t ^ 2 ≤ j / D ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  have h3 : D ^ 2 * s ^ 2 ≤ a ^ 2 * s ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD.le ha 2) (sq_nonneg _)
  have h4 : D ^ 2 * t ^ 2 ≤ b ^ 2 * t ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD.le hb 2) (sq_nonneg _)
  have h5 := mul_le_mul_of_nonneg_left hAB hj
  linarith

/-- (17), second part -/
lemma seventeen_b {D j a b s t A B : ℝ} (hD : 0 < D) (hj : 0 ≤ j) (ha : D ≤ a) (hb : D ≤ b)
    (h1 : a ^ 2 * s ^ 2 ≤ j * A) (h2 : b ^ 2 * t ^ 2 ≤ j * B) (hAB : A + B ≤ 1) :
    a * s ^ 2 + b * t ^ 2 ≤ j / D := by
  rw [le_div_iff₀ hD]
  have h3 : 0 ≤ (a - D) * (a * s ^ 2) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith) (sq_nonneg _))
  have h4 : 0 ≤ (b - D) * (b * t ^ 2) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith) (sq_nonneg _))
  have h5 := mul_le_mul_of_nonneg_left hAB hj
  linarith

/-- the pointwise estimate of Lemma 4.16 -/
lemma pointwise {α β : ℝ} (hα : 1 < α) (hαβ : α * β = α + β) (a b c d : ℝ) :
    (a - b) ^ 2 * (c - d) ^ 2
      ≤ β * (a - b) ^ 2 * c ^ 2 + α * (9 / 5 * b ^ 2 + 9 / 4 * a ^ 2) * d ^ 2 := by
  have h1 : (c - d) ^ 2 ≤ β * c ^ 2 + α * d ^ 2 := by
    have h2 : (α - 1) * (β - 1) = 1 := by linarith
    have h3 : (α - 1) * (β * c ^ 2 + α * d ^ 2 - (c - d) ^ 2) = (c + (α - 1) * d) ^ 2 := by
      linear_combination (c ^ 2) * h2
    have h4 : 0 ≤ (α - 1) * (β * c ^ 2 + α * d ^ 2 - (c - d) ^ 2) := by rw [h3]; positivity
    have := nonneg_of_mul_nonneg_right h4 (by linarith)
    linarith
  have h5 : (a - b) ^ 2 ≤ 9 / 5 * b ^ 2 + 9 / 4 * a ^ 2 := by
    nlinarith [sq_nonneg (5 * a + 4 * b)]
  have h6 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (a - b))
  have h7 := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ α * d ^ 2)
  linarith

/-- the pointwise estimate summed over one star -/
lemma star_one {x y : V → ℝ} (hy1 : ∑ v, y v ^ 2 = 1) {α β : ℝ} (hα : 1 < α)
    (hαβ : α * β = α + β) {u v : V} (huv : G.Adj u v) :
    ∑ w ∈ (G.neighborFinset u).erase v, (x u - x w) ^ 2 * (y u - y w) ^ 2
      ≤ β * y u ^ 2 * ∑ w ∈ (G.neighborFinset u).erase v, (x u - x w) ^ 2
        + α * (9 / 5) * ∑ v, x v ^ 2 * y v ^ 2
        + α * (9 / 4) * x u ^ 2 * (1 - y u ^ 2 - y v ^ 2) := by
  have h1 : ∑ w ∈ (G.neighborFinset u).erase v, x w ^ 2 * y w ^ 2 ≤ ∑ v, x v ^ 2 * y v ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
  have h2 : ∑ w ∈ (G.neighborFinset u).erase v, y w ^ 2 ≤ 1 - y u ^ 2 - y v ^ 2 := by
    have h3 := Finset.sum_le_sum_of_subset_of_nonneg
      (subset_univ (insert u (insert v ((G.neighborFinset u).erase v))))
      (f := fun v => y v ^ 2) fun v _ _ => sq_nonneg _
    rw [Finset.sum_insert (by simp [huv.ne]), Finset.sum_insert (by simp), hy1] at h3
    linarith
  have h3 : 0 ≤ α * (9 / 4) * x u ^ 2 := by positivity
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ α * (9 / 5))
  have h5 := mul_le_mul_of_nonneg_left h2 h3
  calc _ ≤ ∑ w ∈ (G.neighborFinset u).erase v, (β * y u ^ 2 * (x u - x w) ^ 2
        + α * (9 / 5) * (x w ^ 2 * y w ^ 2) + α * (9 / 4) * x u ^ 2 * y w ^ 2) :=
        Finset.sum_le_sum fun w _ => by linarith [pointwise hα hαβ (x u) (x w) (y u) (y w)]
    _ = β * y u ^ 2 * ∑ w ∈ (G.neighborFinset u).erase v, (x u - x w) ^ 2
        + α * (9 / 5) * ∑ w ∈ (G.neighborFinset u).erase v, x w ^ 2 * y w ^ 2
        + α * (9 / 4) * x u ^ 2 * ∑ w ∈ (G.neighborFinset u).erase v, y w ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum]
    _ ≤ _ := by linarith

/-- the real-number conclusion of Lemma 4.16 -/
lemma star_real {R M α β δ c a b s t Γ₁ Γ₂ L₁ L₂ S : ℝ} (hβ : 0 < β) (hα : 0 < α) (hS : 0 ≤ S)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ Γ₁ + Γ₂) (h1 : 0 ≤ Γ₁) (h2 : 0 ≤ Γ₂) (hc : 0 ≤ c)
    (hst : s + t ≤ c) (hab : 0 ≤ 1 - a - b) (haM : a ≤ M) (hbM : b ≤ M)
    (hL1 : L₁ ≤ β * a * Γ₁ + α * (9 / 5) * S + α * (9 / 4) * s * (1 - a - b))
    (hL2 : L₂ ≤ β * b * Γ₂ + α * (9 / 5) * S + α * (9 / 4) * t * (1 - a - b))
    (hE : 0 ≤ Γ₁ * R - L₁ + (Γ₂ * R - L₂)) :
    δ * (R - β * M) - 9 / 4 * α * c * (1 - a - b) - 18 / 5 * α * S
      ≤ Γ₁ * R - L₁ + (Γ₂ * R - L₂) := by
  by_cases hcase : 0 ≤ R - β * M
  · have h3 : δ * (R - β * M) ≤ (Γ₁ + Γ₂) * (R - β * M) := mul_le_mul_of_nonneg_right hδ hcase
    have h4 : β * a * Γ₁ ≤ β * M * Γ₁ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haM hβ.le) h1
    have h5 : β * b * Γ₂ ≤ β * M * Γ₂ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbM hβ.le) h2
    have h6 : α * (9 / 4) * (s + t) * (1 - a - b) ≤ α * (9 / 4) * c * (1 - a - b) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hst (by positivity)) hab
    linarith
  · push Not at hcase
    have h3 : δ * (R - β * M) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hδ0 hcase.le
    have h4 : 0 ≤ 9 / 4 * α * c * (1 - a - b) := by positivity
    have h5 : 0 ≤ 18 / 5 * α * S := by positivity
    linarith

/-- Lemma 4.16: the dominating pair `{q, r}` -/
lemma star {x y : V → ℝ} (hEx : Eig G x) (hx0 : ∑ v, x v = 0) (hx1 : ∑ v, x v ^ 2 = 1)
    (hy1 : ∑ v, y v ^ 2 = 1) {q r : V} (hqr : G.Adj q r)
    (hdom : ∀ w, w ≠ q → w ≠ r → G.Adj q w ∨ G.Adj r w) {R : ℝ}
    (hR : ∀ v w, (y v - y w) ^ 2 ≤ R) (hn : 32 ≤ Fintype.card V) {j : ℝ} (hj0 : 0 < j)
    (hj : j < 31) (hdq : (Fintype.card V : ℝ) - 1 - j ≤ G.degree q)
    (hdr : (Fintype.card V : ℝ) - 1 - j ≤ G.degree r) {α β δ M : ℝ} (hα : 1 < α)
    (hβ : 1 < β) (hαβ : α * β = α + β) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 - j / (31 - j) - 2 * j / (31 - j) ^ 2) (hMq : y q ^ 2 ≤ M) (hMr : y r ^ 2 ≤ M) :
    δ * (R - β * M) - 9 / 4 * α * (j / (31 - j) ^ 2) * (1 - y q ^ 2 - y r ^ 2)
      - 18 / 5 * α * ∑ v, x v ^ 2 * y v ^ 2 ≤ EE G x y R / 2 := by
  have hn' : (32 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hstar := EE_star (G := G) (x := x) hR hqr.ne
  have hD0 : 0 < 31 - j := by linarith
  have hyqr : y q ^ 2 + y r ^ 2 ≤ 1 := by
    rw [← hy1, ← Finset.sum_pair (f := fun v => y v ^ 2) hqr.ne]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have h16q := entry_le hEx hx0 hdq
  have h16r := entry_le hEx hx0 hdr
  have hAA := compl_le hx1 hdom
  have hdqD : 31 - j ≤ G.degree q := by linarith
  have hdrD : 31 - j ≤ G.degree r := by linarith
  have h17a := seventeen_a hD0 hj0.le hdqD hdrD h16q h16r hAA
  have h17b := seventeen_b hD0 hj0.le hdqD hdrD h16q h16r hAA
  have hcover := cover_le hx1 hdom
  have hG1 := star_sum hEx hqr
  have hG2 := star_sum hEx hqr.symm
  have hL1 := star_one (x := x) hy1 hα hαβ hqr
  have hL2 := star_one (x := x) hy1 hα hαβ hqr.symm
  rw [show 1 - y r ^ 2 - y q ^ 2 = 1 - y q ^ 2 - y r ^ 2 by ring] at hL2
  have hE : ∀ u v, ∑ w ∈ (G.neighborFinset u).erase v, (x u - x w) ^ 2 * (R - (y u - y w) ^ 2)
      = (∑ w ∈ (G.neighborFinset u).erase v, (x u - x w) ^ 2) * R
        - ∑ w ∈ (G.neighborFinset u).erase v, (x u - x w) ^ 2 * (y u - y w) ^ 2 := by
    intro u v
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  have hE0 : 0 ≤ ∑ w ∈ (G.neighborFinset q).erase r, (x q - x w) ^ 2 * (R - (y q - y w) ^ 2)
      + ∑ w ∈ (G.neighborFinset r).erase q, (x r - x w) ^ 2 * (R - (y r - y w) ^ 2) :=
    add_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg (sq_nonneg _) (sub_nonneg.2 (hR _ _)))
      (Finset.sum_nonneg fun w _ => mul_nonneg (sq_nonneg _) (sub_nonneg.2 (hR _ _)))
  rw [hE, hE] at hstar hE0
  have hΓ : 1 - j / (31 - j) - 2 * j / (31 - j) ^ 2
      ≤ ∑ w ∈ (G.neighborFinset q).erase r, (x q - x w) ^ 2
        + ∑ w ∈ (G.neighborFinset r).erase q, (x r - x w) ^ 2 := by
    rw [hG1, hG2, show 2 * j / (31 - j) ^ 2 = 2 * (j / (31 - j) ^ 2) by ring]
    linarith [sq_nonneg (x q + x r)]
  have := star_real (by linarith) (by linarith) (Finset.sum_nonneg fun v _ => by positivity) hδ0
    (hδ.trans hΓ) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity) h17a (by linarith) hMq hMr hL1 hL2 hE0
  linarith

end Snn
