module

public import LaplacianSnn.DegTwoMax

@[expose] public section

/-!
# Comparing the two eigenvectors (Lemmas 4.9, 4.11, 4.14 and 4.16)
-/

open Finset

set_option linter.unusedSectionVars false

namespace Snn

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- the four distinguished vertices of Lemma 4.4 -/
structure Conf (G : SimpleGraph V) (x y : V → ℝ) (p q r s : V) : Prop where
  fx : FarPair G x p s
  fy : FarPair Gᶜ y q r
  pq : G.Adj p q
  rs : G.Adj r s

lemma FarPair.ne {x : V → ℝ} {p s : V} (h : FarPair G x p s) : p ≠ s := fun e => by
  have h1 := h.pos; have h2 := h.neg; rw [e] at h1; linarith

lemma FarPair.neg' {x : V → ℝ} {p s : V} (h : FarPair G x p s) :
    FarPair G (fun v => - x v) s p :=
  ⟨fun v => neg_le_neg (h.min v), fun v => neg_le_neg (h.max v), neg_pos.2 h.neg,
    neg_neg_of_pos h.pos, fun e => h.nadj e.symm, fun w h1 h2 => h.ncom w h2 h1⟩

lemma one_compl_compl {x : V → ℝ} (hx : One G x) : One Gᶜᶜ x := by
  have e : Gᶜᶜ = G := compl_compl G
  convert hx

lemma exists_conf {x y : V → ℝ} (hx : One G x) (hy : One Gᶜ y) :
    ∃ y' p q r s, One Gᶜ y' ∧ Conf G x y' p q r s := by
  obtain ⟨p, s, hps⟩ := exists_far hx (noCut hx hy)
  obtain ⟨q, r, hqr⟩ := exists_far hy (noCut hy (one_compl_compl hx))
  -- `{q, r}` dominates `G`
  have hdom : ∀ w, w ≠ q → w ≠ r → G.Adj q w ∨ G.Adj r w := by
    intro w h1 h2
    by_contra hc
    push Not at hc
    refine hqr.ncom w ?_ ?_
    · rw [SimpleGraph.compl_adj]; exact ⟨h1.symm, hc.1⟩
    · rw [SimpleGraph.compl_adj]; exact ⟨h2.symm, hc.2⟩
  have hqr' : G.Adj q r := by
    by_contra h; exact hqr.nadj (by rw [SimpleGraph.compl_adj]; exact ⟨hqr.ne, h⟩)
  have hnps := hps.ne
  -- the four vertices are distinct
  have key : ∀ u v, G.Adj u v → (∀ w, w ≠ u → w ≠ v → G.Adj u w ∨ G.Adj v w) → p ≠ u ∧ s ≠ u := by
    intro u v huv hd
    have : ∀ a b, a ≠ b → ¬ G.Adj a b → (∀ w, G.Adj a w → ¬ G.Adj b w) → a ≠ u := by
      rintro a b hab h1 h2 rfl
      by_cases hbv : b = v
      · exact h1 (hbv ▸ huv)
      · rcases hd b hab.symm hbv with h | h
        · exact h1 h
        · exact h2 v huv h.symm
    exact ⟨this p s hnps hps.nadj hps.ncom,
      this s p hnps.symm (fun h => hps.nadj h.symm) fun w h1 h2 => hps.ncom w h2 h1⟩
  obtain ⟨hpq, hsq⟩ := key q r hqr' hdom
  obtain ⟨hpr, hsr⟩ := key r q hqr'.symm fun w h1 h2 => (hdom w h2 h1).symm
  rcases hdom p hpq hpr with h1 | h1
  · refine ⟨y, p, q, r, s, hy, hps, hqr, h1.symm, ?_⟩
    rcases hdom s hsq hsr with h2 | h2
    · exact absurd h2.symm (hps.ncom q h1.symm)
    · exact h2
  · refine ⟨fun v => - y v, p, r, q, s, hy.neg, hps, hqr.neg', h1.symm, ?_⟩
    rcases hdom s hsq hsr with h2 | h2
    · exact h2
    · exact absurd h2.symm (hps.ncom r h1.symm)

lemma pos2_add_neg (x : V → ℝ) : pos2 x + pos2 (fun v => - x v) = ∑ v, x v ^ 2 := by
  unfold pos2
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rcases le_total 0 (x v) with h | h
  · rw [max_eq_left h, max_eq_right (show - x v ≤ 0 by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (show 0 ≤ - x v by linarith)]; ring

/-- Lemma 4.9 before normalisation -/
lemma range_aux {x y : V → ℝ} (hx : One G x) (hy : One Gᶜ y) (hn : 32 ≤ Fintype.card V)
    {p s : V} (hps : FarPair G x p s) {h : ℝ} (h0 : 0 < h)
    (hh : h = 5 / 13 ∨ ∃ j : ℕ, 4 ≤ j ∧ j ≤ G.degree p ∧ h = j / ((j : ℝ) ^ 2 - j + 1)) :
    x p ^ 2 / h + 13 / 5 * x s ^ 2 ≤ 1 := by
  have h1 := five_thirteen hx hy hn hps
  have h2 := five_thirteen hx.neg hy hn hps.neg'
  have h3 := pos2_add_neg x
  rw [hx.unit] at h3
  simp only [neg_sq] at h2
  have h4 : x p ^ 2 / h ≤ pos2 x := by
    rw [div_le_iff₀ h0]
    rcases hh with rfl | ⟨j, hj4, hj, rfl⟩
    · linarith
    · have h5 := deg_bound hx.eig hps.pos.le (by omega : 1 ≤ G.degree p)
      have hj4' : (4 : ℝ) ≤ j := by exact_mod_cast hj4
      have hj' : (j : ℝ) ≤ G.degree p := by exact_mod_cast hj
      set d : ℝ := (G.degree p : ℝ)
      have h6 : (0 : ℝ) < (j : ℝ) ^ 2 - j + 1 := by nlinarith
      rw [mul_div_assoc', le_div_iff₀ h6]
      have h7 : d * ((j : ℝ) ^ 2 - j + 1) ≤ j * (d ^ 2 - d + 1) := by
        have h9 : 0 ≤ (d - j) * (j * d - 1) := mul_nonneg (by linarith) (by nlinarith)
        linarith
      have hd0 : 0 < d := by linarith
      have h8 : d * (x p ^ 2 * ((j : ℝ) ^ 2 - j + 1)) ≤ d * (pos2 x * j) := by
        nlinarith [mul_le_mul_of_nonneg_left h7 (sq_nonneg (x p))]
      exact le_of_mul_le_mul_left h8 hd0
  linarith

/-- the function `R` of Definition 4.7 -/
noncomputable def RR (h t : ℝ) : ℝ := t ^ 2 / h + 13 / 5 * (1 - t) ^ 2

/-- Lemma 4.9, with `X = x p / (x p - x s)` -/
lemma range_bound {x y : V → ℝ} (hx : One G x) (hy : One Gᶜ y) (hn : 32 ≤ Fintype.card V)
    {p s : V} (hps : FarPair G x p s) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 5 / 13)
    (hh : h = 5 / 13 ∨ ∃ j : ℕ, 4 ≤ j ∧ (j ≤ G.degree p ∨ j ≤ G.degree s) ∧
      h = j / ((j : ℝ) ^ 2 - j + 1)) :
    (x p - x s) ^ 2 * RR h (min (x p / (x p - x s)) (1 - x p / (x p - x s))) ≤ 1 := by
  have hp := hps.pos
  have hs := hps.neg
  set ρ := x p - x s with hρ
  have hρ0 : 0 < ρ := by linarith
  set X := x p / ρ with hX
  have e1 : x p = ρ * X := by rw [hX]; field_simp
  have e2 : x s = - (ρ * (1 - X)) := by rw [mul_sub, ← e1]; linarith
  have hhi : 13 / 5 ≤ 1 / h := by rw [le_div_iff₀ h0]; linarith
  have key : ∀ a b : ℝ, ρ ^ 2 * (a ^ 2 / h + 13 / 5 * b ^ 2) ≤ 1 → a + b = 1 → 0 ≤ a → 0 ≤ b →
      ρ ^ 2 * RR h (min a b) ≤ 1 := by
    intro a b hab hs1 ha hb
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg ρ)) hab
    unfold RR
    rcases le_total a b with h2 | h2
    · rw [min_eq_left h2, show 1 - a = b by linarith]
    · rw [min_eq_right h2, show 1 - b = a by linarith]
      have : 0 ≤ (1 / h - 13 / 5) * (a ^ 2 - b ^ 2) :=
        mul_nonneg (by linarith) (by nlinarith)
      have e3 : a ^ 2 / h = 1 / h * a ^ 2 := by ring
      have e4 : b ^ 2 / h = 1 / h * b ^ 2 := by ring
      rw [e3, e4]; nlinarith
  have hX0 : 0 ≤ X := by positivity
  have hX1 : 0 ≤ 1 - X := by
    by_contra hc; push Not at hc
    have : 0 < x s := by rw [e2]; nlinarith
    linarith
  have hcase : (x p ^ 2 / h + 13 / 5 * x s ^ 2 ≤ 1) ∨ (x s ^ 2 / h + 13 / 5 * x p ^ 2 ≤ 1) := by
    rcases hh with hh | ⟨j, hj4, hj | hj, hh⟩
    · exact Or.inl (range_aux hx hy hn hps h0 (Or.inl hh))
    · exact Or.inl (range_aux hx hy hn hps h0 (Or.inr ⟨j, hj4, hj, hh⟩))
    · right
      have := range_aux hx.neg hy hn hps.neg' h0 (Or.inr ⟨j, hj4, hj, hh⟩)
      simpa using this
  rcases hcase with h3 | h3
  · refine key X (1 - X) ?_ (by ring) hX0 hX1
    rw [e1, e2] at h3
    calc _ = (ρ * X) ^ 2 / h + 13 / 5 * (-(ρ * (1 - X))) ^ 2 := by ring
      _ ≤ 1 := h3
  · rw [min_comm]
    refine key (1 - X) X ?_ (by ring) hX1 hX0
    rw [e1, e2] at h3
    calc _ = (-(ρ * (1 - X))) ^ 2 / h + 13 / 5 * (ρ * X) ^ 2 := by ring
      _ ≤ 1 := h3

/-- one half of the alternate formula (10), over ordered pairs -/
noncomputable def EE (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V → ℝ) (R : ℝ) : ℝ :=
  ∑ v, ∑ w ∈ G.neighborFinset v, (x v - x w) ^ 2 * (R - (y v - y w) ^ 2)

/-- Lemma 4.11 together with (10) -/
lemma ident {x y : V → ℝ} (hx : One G x) (hy : One Gᶜ y) (hn : 2 < Fintype.card V) (rx ry : ℝ) :
    2 * rx + 2 * ry - 2 - 2 * Fintype.card V * ∑ v, x v ^ 2 * y v ^ 2
      = EE G x y ry + EE Gᶜ y x rx := by
  have h1 : ∑ v, ∑ w, (x v - x w) ^ 2 * (y v - y w) ^ 2
      = 2 * Fintype.card V * ∑ v, x v ^ 2 * y v ^ 2 + 2 := by
    have e : ∀ v w, (x v - x w) ^ 2 * (y v - y w) ^ 2 = x v ^ 2 * y v ^ 2 + x w ^ 2 * y w ^ 2
        + x v ^ 2 * y w ^ 2 + y v ^ 2 * x w ^ 2 + 4 * (x v * y v) * (x w * y w)
        - 2 * (x v ^ 2 * y v) * y w - 2 * (y v ^ 2 * x v) * x w
        - 2 * x v * (y w ^ 2 * x w) - 2 * y v * (x w ^ 2 * y w) := by intros; ring
    have inner : ∀ v, ∑ w, (x v - x w) ^ 2 * (y v - y w) ^ 2
        = Fintype.card V * (x v ^ 2 * y v ^ 2) + ∑ w, x w ^ 2 * y w ^ 2 + x v ^ 2 + y v ^ 2
          - x v * (2 * ∑ w, y w ^ 2 * x w) - y v * (2 * ∑ w, x w ^ 2 * y w) := by
      intro v
      rw [Finset.sum_congr rfl fun w _ => e v w]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hx.sum_zero, hy.sum_zero, hx.unit, hy.unit, hx.orth hy hn]
      ring
    rw [Finset.sum_congr rfl fun v _ => inner v]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hx.sum_zero, hy.sum_zero, hx.unit, hy.unit]; ring
  have h2 : ∑ v, ∑ w, (x v - x w) ^ 2 * (y v - y w) ^ 2
      = ∑ v, ∑ w ∈ G.neighborFinset v, (x v - x w) ^ 2 * (y v - y w) ^ 2
        + ∑ v, ∑ w ∈ Gᶜ.neighborFinset v, (x v - x w) ^ 2 * (y v - y w) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [split_univ G v]; simp
  have h3 := hx.energy
  have h4 := hy.energy
  unfold EE
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [h3, h4]
  have h5 : ∑ v, ∑ w ∈ Gᶜ.neighborFinset v, (y v - y w) ^ 2 * (x v - x w) ^ 2
      = ∑ v, ∑ w ∈ Gᶜ.neighborFinset v, (x v - x w) ^ 2 * (y v - y w) ^ 2 :=
    Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => mul_comm _ _
  rw [h5]
  linarith

lemma diff_sq_le {y : V → ℝ} {q r : V} (h1 : ∀ v, y v ≤ y q) (h2 : ∀ v, y r ≤ y v) (v w : V) :
    (y v - y w) ^ 2 ≤ (y q - y r) ^ 2 := by
  apply sq_le_sq'
  · linarith [h1 w, h2 v]
  · linarith [h1 v, h2 w]

lemma EE_nonneg {x y : V → ℝ} {R : ℝ} (hR : ∀ v w, (y v - y w) ^ 2 ≤ R) : 0 ≤ EE G x y R :=
  Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ =>
    mul_nonneg (sq_nonneg _) (sub_nonneg.2 (hR v w))

/-- keep two disjoint edges only -/
lemma EE_two {x y : V → ℝ} {R : ℝ} (hR : ∀ v w, (y v - y w) ^ 2 ≤ R) {a b c d : V}
    (h1 : G.Adj a b) (h2 : G.Adj c d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    2 * ((x a - x b) ^ 2 * (R - (y a - y b) ^ 2) + (x c - x d) ^ 2 * (R - (y c - y d) ^ 2))
      ≤ EE G x y R := by
  set f : V → V → ℝ := fun v w => (x v - x w) ^ 2 * (R - (y v - y w) ^ 2) with hf
  have f0 : ∀ v w, 0 ≤ f v w := fun v w => mul_nonneg (sq_nonneg _) (sub_nonneg.2 (hR v w))
  have fs : ∀ v w, f v w = f w v := fun v w => by simp only [hf]; ring
  have hsingle : ∀ v w, G.Adj v w → f v w ≤ ∑ w ∈ G.neighborFinset v, f v w := fun v w h =>
    Finset.single_le_sum (f := fun w => f v w) (fun w _ => f0 v w) (by simpa using h)
  have h3 : ∑ v ∈ ({a, b, c, d} : Finset V), ∑ w ∈ G.neighborFinset v, f v w ≤ EE G x y R :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ =>
      Finset.sum_nonneg fun w _ => f0 v w
  rw [Finset.sum_insert (by simp [h1.ne, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
    Finset.sum_pair h2.ne] at h3
  have := hsingle a b h1
  have := hsingle b a h1.symm
  have := hsingle c d h2
  have := hsingle d c h2.symm
  rw [fs b a] at *
  rw [fs d c] at *
  show 2 * (f a b + f c d) ≤ _
  linarith

/-- keep the edges between `{q, r}` and the rest -/
lemma EE_star {x y : V → ℝ} {R : ℝ} (hR : ∀ v w, (y v - y w) ^ 2 ≤ R) {q r : V} (hqr : q ≠ r) :
    2 * (∑ w ∈ (G.neighborFinset q).erase r, (x q - x w) ^ 2 * (R - (y q - y w) ^ 2)
      + ∑ w ∈ (G.neighborFinset r).erase q, (x r - x w) ^ 2 * (R - (y r - y w) ^ 2))
      ≤ EE G x y R := by
  set f : V → V → ℝ := fun v w => (x v - x w) ^ 2 * (R - (y v - y w) ^ 2) with hf
  have f0 : ∀ v w, 0 ≤ f v w := fun v w => mul_nonneg (sq_nonneg _) (sub_nonneg.2 (hR v w))
  have fs : ∀ v w, f v w = f w v := fun v w => by simp only [hf]; ring
  set A : Finset V := {q, r} with hA
  have h1 : ∀ v, ∑ w ∈ G.neighborFinset v, f v w = ∑ w ∈ (G.neighborFinset v).filter (· ∈ A), f v w
      + ∑ w ∈ (G.neighborFinset v).filter (· ∉ A), f v w := fun v =>
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have h2 : EE G x y R = ∑ v ∈ A, ∑ w ∈ G.neighborFinset v, f v w
      + ∑ v ∈ Aᶜ, ∑ w ∈ G.neighborFinset v, f v w := (Finset.sum_add_sum_compl A _).symm
  have h3 : ∑ v ∈ A, ∑ w ∈ (G.neighborFinset v).filter (· ∉ A), f v w
      ≤ ∑ v ∈ A, ∑ w ∈ G.neighborFinset v, f v w :=
    Finset.sum_le_sum fun v _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun w _ _ => f0 v w
  have h4 : ∑ v ∈ Aᶜ, ∑ w ∈ (G.neighborFinset v).filter (· ∈ A), f v w
      ≤ ∑ v ∈ Aᶜ, ∑ w ∈ G.neighborFinset v, f v w :=
    Finset.sum_le_sum fun v _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun w _ _ => f0 v w
  have h5 : ∑ v ∈ Aᶜ, ∑ w ∈ (G.neighborFinset v).filter (· ∈ A), f v w
      = ∑ v ∈ A, ∑ w ∈ (G.neighborFinset v).filter (· ∉ A), f v w := by
    rw [Finset.sum_comm' (s := Aᶜ) (t := fun v => (G.neighborFinset v).filter (· ∈ A)) (t' := A)
      (s' := fun w => (G.neighborFinset w).filter (· ∉ A))]
    · exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => fs _ _
    · intro v w; simp [G.adj_comm v w]; tauto
  have h6 : ∑ v ∈ A, ∑ w ∈ (G.neighborFinset v).filter (· ∉ A), f v w
      = ∑ w ∈ (G.neighborFinset q).erase r, f q w + ∑ w ∈ (G.neighborFinset r).erase q, f r w := by
    rw [hA, Finset.sum_pair hqr]
    congr 1 <;> refine Finset.sum_congr ?_ fun _ _ => rfl
    · ext w
      simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => ⟨h.2.2, h.1⟩, fun h => ⟨h.2, h.2.ne', h.1⟩⟩
    · ext w
      simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.ne'⟩⟩
  show 2 * (∑ w ∈ (G.neighborFinset q).erase r, f q w + ∑ w ∈ (G.neighborFinset r).erase q, f r w) ≤ _
  linarith

end Snn
