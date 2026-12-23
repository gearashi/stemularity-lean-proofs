module

public import Mathlib

@[expose] public section

/-!
# Basic facts on Laplacian eigenvectors for the eigenvalue one

`One G x` says: `x` is a unit vector with `L(G) x = x`, and every other nonzero Laplacian
eigenvalue of `G` is at least two (in the form of a quadratic inequality).  A pair `One G x`,
`One Gᶜ y` is what N. Johnston (arXiv:2609.26895) calls an eigensimple graph.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Snn

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- neighbour sum -/
noncomputable def ns (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) (v : V) : ℝ :=
  ∑ w ∈ G.neighborFinset v, f w

/-- `x` is a unit Laplacian eigenvector for the eigenvalue `1`, and all remaining nonzero
eigenvalues are at least `2`. -/
structure One (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) : Prop where
  unit : ∑ v, x v ^ 2 = 1
  eig : ∀ v, ns G x v = ((G.degree v : ℝ) - 1) * x v
  psd : ∀ z : V → ℝ, 2 * ∑ v, z v ^ 2 ≤
    ∑ v, z v * ((G.degree v : ℝ) * z v - ns G z v)
      + 2 / (Fintype.card V : ℝ) * (∑ v, z v) ^ 2 + (∑ v, x v * z v) ^ 2

section sums
variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma sum_nbr_comm (f : V → V → ℝ) :
    ∑ v, ∑ w ∈ G.neighborFinset v, f v w = ∑ v, ∑ w ∈ G.neighborFinset v, f w v := by
  rw [Finset.sum_comm' (s := univ) (t := fun v => G.neighborFinset v) (t' := univ)
    (s' := fun w => G.neighborFinset w)]
  intro a b; simp [G.adj_comm]

lemma sum_nbr_const (v : V) (c : ℝ) : ∑ _w ∈ G.neighborFinset v, c = (G.degree v : ℝ) * c := by
  simp

lemma sum_ns (f : V → ℝ) : ∑ v, ns G f v = ∑ v, (G.degree v : ℝ) * f v := by
  unfold ns
  rw [sum_nbr_comm G (fun _ w => f w)]
  exact Finset.sum_congr rfl fun v _ => sum_nbr_const G v _

lemma sum_mul_ns_comm (f g : V → ℝ) : ∑ v, f v * ns G g v = ∑ v, g v * ns G f v := by
  unfold ns
  simp_rw [Finset.mul_sum]
  rw [sum_nbr_comm G (fun v w => f v * g w)]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => mul_comm _ _

/-- the Dirichlet form, over ordered pairs -/
lemma dirichlet (z : V → ℝ) :
    ∑ v, ∑ w ∈ G.neighborFinset v, (z v - z w) ^ 2
      = 2 * ∑ v, z v * ((G.degree v : ℝ) * z v - ns G z v) := by
  have h1 : ∀ v, ∑ w ∈ G.neighborFinset v, (z v - z w) ^ 2
      = (G.degree v : ℝ) * z v ^ 2 - 2 * (z v * ns G z v) + ∑ w ∈ G.neighborFinset v, z w ^ 2 := by
    intro v
    unfold ns
    rw [← sum_nbr_const G v, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  have h2 := sum_ns G (fun v => z v ^ 2)
  unfold ns at h2
  simp_rw [h1]
  rw [Finset.sum_add_distrib, h2, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, mul_sub, two_mul (∑ v, z v * (_ * z v))]
  have : ∀ v, z v * ((G.degree v : ℝ) * z v) = (G.degree v : ℝ) * z v ^ 2 := fun v => by ring
  simp_rw [this]
  ring

lemma nbr_compl (v : V) (f : V → ℝ) :
    ns Gᶜ f v = ∑ w, f w - f v - ns G f v := by
  unfold ns
  have h : (univ : Finset V) = insert v (G.neighborFinset v ∪ Gᶜ.neighborFinset v) := by
    ext w; by_cases h : w = v
    · simp [h]
    · by_cases h' : G.Adj v w <;> simp [h, h', Ne.symm h]
  have hd : Disjoint (G.neighborFinset v) (Gᶜ.neighborFinset v) := by
    rw [Finset.disjoint_left]; intro w; simp; tauto
  rw [h, Finset.sum_insert (by simp), Finset.sum_union hd]
  ring

lemma deg_compl (v : V) : ((Gᶜ.degree v : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 - G.degree v := by
  have h := nbr_compl G v (fun _ => 1)
  simp only [ns, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
    SimpleGraph.card_neighborFinset_eq_degree] at h
  exact h

end sums

namespace One
variable {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ}

lemma sum_zero (h : One G x) : ∑ v, x v = 0 := by
  have h1 := sum_ns G x
  simp_rw [h.eig, sub_mul, one_mul, Finset.sum_sub_distrib] at h1
  linarith

lemma neg (h : One G x) : One G (fun v => - x v) := by
  refine ⟨by simpa using h.unit, fun v => ?_, fun z => ?_⟩
  · have := h.eig v
    unfold ns at this ⊢
    rw [Finset.sum_neg_distrib, this]; ring
  · have := h.psd z
    simpa [neg_mul, Finset.sum_neg_distrib] using this

/-- algebraic connectivity at least one -/
lemma conn (h : One G x) (z : V → ℝ) (hz : ∑ v, z v = 0) :
    ∑ v, z v ^ 2 ≤ ∑ v, z v * ((G.degree v : ℝ) * z v - ns G z v) := by
  have h1 := h.psd z
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq univ x z
  rw [h.unit] at h2
  rw [hz] at h1
  nlinarith

lemma energy (h : One G x) : ∑ v, ∑ w ∈ G.neighborFinset v, (x v - x w) ^ 2 = 2 := by
  rw [dirichlet]
  have : ∀ v, x v * ((G.degree v : ℝ) * x v - ns G x v) = x v ^ 2 := fun v => by
    rw [h.eig]; ring
  simp_rw [this, h.unit]; norm_num

/-- the eigenvector equation as a sum of differences -/
lemma eig' (h : One G x) (v : V) : ∑ w ∈ G.neighborFinset v, (x v - x w) = x v := by
  have := h.eig v
  unfold ns at this
  rw [Finset.sum_sub_distrib, sum_nbr_const, this]; ring

lemma orth {y : V → ℝ} (h : One G x) (h' : One Gᶜ y) (hn : 2 < Fintype.card V) :
    ∑ v, x v * y v = 0 := by
  have h1 := sum_mul_ns_comm G x y
  have h2 : ∀ v, ns G y v = ((G.degree v : ℝ) + 1 - Fintype.card V) * y v := by
    intro v
    have := h'.eig v
    rw [nbr_compl, deg_compl, h'.sum_zero] at this
    linarith
  have h3 : ∀ v, x v * (((G.degree v : ℝ) + 1 - Fintype.card V) * y v)
      - y v * (((G.degree v : ℝ) - 1) * x v) = (2 - Fintype.card V) * (x v * y v) := fun v => by ring
  simp_rw [h.eig, h2] at h1
  have h4 : ∑ v, (2 - (Fintype.card V : ℝ)) * (x v * y v) = 0 := by
    rw [← Finset.sum_congr rfl fun v _ => h3 v, Finset.sum_sub_distrib, h1, sub_self]
  rw [← Finset.mul_sum] at h4
  have : (2 : ℝ) < Fintype.card V := by exact_mod_cast hn
  rcases mul_eq_zero.1 h4 with h5 | h5
  · linarith
  · exact h5

lemma exists_ne (h : One G x) : ∃ v, x v ≠ 0 := by
  by_contra hc
  push Not at hc
  have := h.unit
  simp [hc] at this

end One

/-- No cut vertex: a nonempty set `A` avoiding `w`, with something else left over, sends an edge
to the outside of `A ∪ {w}`. -/
def NoCut (G : SimpleGraph V) : Prop :=
  ∀ (w : V) (A : Finset V), w ∉ A → A.Nonempty → (∃ b, b ∉ A ∧ b ≠ w) →
    ∃ u ∈ A, ∃ v, v ∉ A ∧ v ≠ w ∧ G.Adj u v

lemma noCut {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V → ℝ} (h : One G x) (h' : One Gᶜ y) :
    NoCut G := by
  intro w A hw hA hB
  by_contra hc
  push Not at hc
  set B : Finset V := univ.filter fun b => b ∉ A ∧ b ≠ w with hBdef
  have hBne : B.Nonempty := by obtain ⟨b, hb⟩ := hB; exact ⟨b, by simp [hBdef, hb]⟩
  set α : ℝ := (A.card : ℝ) with hα
  set β : ℝ := (B.card : ℝ) with hβ
  have hαp : 0 < α := by simp [hα, hA.card_pos]
  have hβp : 0 < β := by simp [hβ, hBne.card_pos]
  set z : V → ℝ := fun v => if v ∈ A then β else if v = w then 0 else -α with hz
  have zw : z w = 0 := by simp [hz, hw]
  have zne : ∀ v, v ≠ w → z v ≠ 0 := by
    intro v hv
    by_cases hvA : v ∈ A
    · simp [hz, hvA, hβp.ne']
    · simp [hz, hvA, hv, hαp.ne']
  have hsum : ∑ v, z v = 0 := by
    have e : ∀ v, z v = (if v ∈ A then β else 0) + (if v ∈ B then -α else 0) := by
      intro v
      by_cases hvA : v ∈ A
      · simp [hz, hBdef, hvA]
      · by_cases hv : v = w
        · simp [hz, hBdef, hv, hw]
        · simp [hz, hBdef, hvA, hv]
    simp_rw [e, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul]
    rw [← hα, ← hβ]; ring
  have key : ∀ u v, G.Adj u v → u ≠ w → v ≠ w → z u = z v := by
    intro u v huv hu hv
    by_cases hA1 : u ∈ A
    · by_cases hA2 : v ∈ A
      · simp [hz, hA1, hA2]
      · exact absurd huv (hc u hA1 v hA2 hv)
    · by_cases hA2 : v ∈ A
      · exact absurd huv.symm (hc v hA2 u hA1 hu)
      · simp [hz, hA1, hA2, hu, hv]
  -- the Dirichlet form of `z`
  have hle : ∀ v, z v * ((G.degree v : ℝ) * z v - ns G z v)
      = if G.Adj w v then z v ^ 2 else 0 := by
    intro v
    have e1 : (G.degree v : ℝ) * z v - ns G z v = ∑ u ∈ G.neighborFinset v, (z v - z u) := by
      unfold ns; rw [Finset.sum_sub_distrib, sum_nbr_const]
    by_cases hv : v = w
    · subst hv; simp [zw]
    · rw [e1]
      have e2 : ∀ u ∈ G.neighborFinset v, z v - z u = if u = w then z v else 0 := by
        intro u hu
        rw [SimpleGraph.mem_neighborFinset] at hu
        by_cases huw : u = w
        · simp [huw, zw]
        · simp [huw, key v u hu hv huw]
      rw [Finset.sum_congr rfl e2, Finset.sum_ite_eq']
      by_cases hvw : G.Adj v w
      · simp [hvw, hvw.symm]; ring
      · have hvw' : ¬ G.Adj w v := fun h => hvw h.symm
        rw [ite_eq_right hvw', ite_eq_right (by simpa using hvw), mul_zero]
  have hc1 := h.conn z hsum
  simp_rw [hle] at hc1
  have hall : ∀ v, v ≠ w → G.Adj w v := by
    intro v hv
    by_contra hna
    have : ∑ u, (if G.Adj w u then z u ^ 2 else 0) < ∑ u, z u ^ 2 := by
      apply Finset.sum_lt_sum
      · intro u _
        split_ifs
        · exact le_rfl
        · positivity
      · exact ⟨v, mem_univ _, by simp only [hna, ite_false]; have := zne v hv; positivity⟩
    linarith
  -- `w` is isolated in the complement
  have hdeg : Gᶜ.degree w = 0 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro v
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj, not_and, not_not]
    exact fun hv => hall v hv.symm
  have hiso : ∀ v, ¬ Gᶜ.Adj v w := by
    intro v hv
    have hv' := hv.symm
    rw [SimpleGraph.compl_adj] at hv'
    exact hv'.2 (hall v hv.ne)
  set t : V → ℝ := fun v => if v = w then (1 - (Fintype.card V : ℝ)) else 1 with ht
  have ht0 : ∑ v, t v = 0 := by
    have : ∀ v, t v = 1 + (if v = w then -(Fintype.card V : ℝ) else 0) := by
      intro v; by_cases hv : v = w <;> simp [ht, hv]; ring
    simp_rw [this, Finset.sum_add_distrib]
    simp
  have h5 := h'.conn t ht0
  have h6 : ∀ v, t v * ((Gᶜ.degree v : ℝ) * t v - ns Gᶜ t v) = 0 := by
    intro v
    have e1 : (Gᶜ.degree v : ℝ) * t v - ns Gᶜ t v = ∑ u ∈ Gᶜ.neighborFinset v, (t v - t u) := by
      unfold ns; rw [Finset.sum_sub_distrib, sum_nbr_const]
    by_cases hv : v = w
    · subst hv
      have : Gᶜ.neighborFinset v = ∅ := by
        rw [← Finset.card_eq_zero, SimpleGraph.card_neighborFinset_eq_degree, hdeg]
      rw [e1, this]; simp
    · rw [e1, Finset.sum_eq_zero, mul_zero]
      intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      have : u ≠ w := fun e => hiso v (e ▸ hu)
      simp [ht, hv, this]
  simp_rw [h6] at h5
  obtain ⟨a, ha⟩ := hA
  have haw : a ≠ w := fun e => hw (e ▸ ha)
  have : 0 < ∑ v, t v ^ 2 :=
    Finset.sum_pos' (fun v _ => sq_nonneg _) ⟨a, mem_univ _, by simp [ht, haw]⟩
  simp at h5
  linarith

end Snn
