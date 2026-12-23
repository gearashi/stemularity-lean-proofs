module

public import LaplacianSnn.Grounded

@[expose] public section

/-!
# Position of the extreme entries (Lemma 4.4) and the split around one vertex
-/

open Finset

set_option linter.unusedSectionVars false

namespace Snn

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `X` satisfies the eigenvector equation for the eigenvalue one -/
def Eig (G : SimpleGraph V) [DecidableRel G.Adj] (X : V → ℝ) : Prop :=
  ∀ v, ns G X v = ((G.degree v : ℝ) - 1) * X v

lemma Eig.diff {G : SimpleGraph V} [DecidableRel G.Adj] {X : V → ℝ} (h : Eig G X) (v : V) :
    ∑ w ∈ G.neighborFinset v, (X v - X w) = X v := by
  have := h v
  unfold ns at this
  rw [Finset.sum_sub_distrib, sum_nbr_const, this]; ring

/-- neighbours of a maximum have nonnegative entries -/
lemma nbr_max {G : SimpleGraph V} [DecidableRel G.Adj] {X : V → ℝ} (h : Eig G X) {p w : V}
    (hp : ∀ v, X v ≤ X p) (hw : G.Adj p w) : 0 ≤ X w := by
  have h1 := h.diff p
  have h2 : X p - X w ≤ ∑ w ∈ G.neighborFinset p, (X p - X w) :=
    Finset.single_le_sum (f := fun w => X p - X w) (fun v _ => sub_nonneg.2 (hp v)) (by simpa using hw)
  linarith

lemma nbr_min {G : SimpleGraph V} [DecidableRel G.Adj] {X : V → ℝ} (h : Eig G X) {s w : V}
    (hs : ∀ v, X s ≤ X v) (hw : G.Adj s w) : X w ≤ 0 := by
  have h1 := h.diff s
  have h2 : ∑ w ∈ G.neighborFinset s, (X s - X w) ≤ X s - X w := by
    have := Finset.single_le_sum (f := fun w => X w - X s) (s := G.neighborFinset s)
      (fun v _ => sub_nonneg.2 (hs v)) (by simpa using hw)
    have e : ∑ w ∈ G.neighborFinset s, (X s - X w) = - ∑ w ∈ G.neighborFinset s, (X w - X s) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]; linarith
  linarith

/-- a maximum `p` and a minimum `s` without edge or common neighbour -/
structure FarPair (G : SimpleGraph V) (x : V → ℝ) (p s : V) : Prop where
  max : ∀ v, x v ≤ x p
  min : ∀ v, x s ≤ x v
  pos : 0 < x p
  neg : x s < 0
  nadj : ¬ G.Adj p s
  ncom : ∀ w, G.Adj p w → ¬ G.Adj s w

lemma exists_far {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ} (h : One G x)
    (hc : NoCut G) : ∃ p s, FarPair G x p s := by
  have hE : Eig G x := h.eig
  obtain ⟨v0, hv0⟩ := h.exists_ne
  have hne : (univ : Finset V).Nonempty := ⟨v0, mem_univ _⟩
  obtain ⟨p0, -, hp0⟩ := Finset.exists_max_image univ x hne
  obtain ⟨s, -, hs⟩ := Finset.exists_min_image univ x hne
  replace hp0 : ∀ v, x v ≤ x p0 := fun v => hp0 v (mem_univ _)
  replace hs : ∀ v, x s ≤ x v := fun v => hs v (mem_univ _)
  have hsum := h.sum_zero
  have hpos : 0 < x p0 := by
    by_contra hneg; push Not at hneg
    have : ∑ v, x v < 0 := Finset.sum_neg' (fun v _ => (hp0 v).trans hneg)
      ⟨v0, mem_univ _, lt_of_le_of_ne ((hp0 v0).trans hneg) hv0⟩
    linarith
  have hneg : x s < 0 := by
    by_contra hneg; push Not at hneg
    have : 0 < ∑ v, x v := Finset.sum_pos' (fun v _ => hneg.trans (hs v))
      ⟨v0, mem_univ _, lt_of_le_of_ne (hneg.trans (hs v0)) hv0.symm⟩
    linarith
  by_contra hcon
  push Not at hcon
  -- every maximum has a common neighbour with `s`
  have hcomm : ∀ p, x p = x p0 → ∃ w, G.Adj p w ∧ G.Adj s w := by
    intro p hp
    by_contra hcc
    push Not at hcc
    refine hcon p s ⟨fun v => hp ▸ hp0 v, hs, hp ▸ hpos, hneg, ?_, hcc⟩
    intro hadj
    have := nbr_max hE (p := p) (fun v => hp ▸ hp0 v) hadj
    linarith
  have hzero : ∀ p w, x p = x p0 → G.Adj p w → G.Adj s w → x w = 0 := by
    intro p w hp h1 h2
    exact le_antisymm (nbr_min hE hs h2) (nbr_max hE (fun v => hp ▸ hp0 v) h1)
  obtain ⟨w, hw1, hw2⟩ := hcomm p0 rfl
  have hw0 := hzero p0 w rfl hw1 hw2
  -- the other neighbours of `s` are minima
  have hsn : ∀ v, G.Adj s v → v ≠ w → x v = x s := by
    intro v hv hvw
    have h1 := hE.diff s
    rw [← Finset.add_sum_erase _ _ (show w ∈ G.neighborFinset s by simpa using hw2), hw0,
      sub_zero] at h1
    have h2 : ∑ u ∈ (G.neighborFinset s).erase w, (x s - x u) = 0 := by linarith
    have := (Finset.sum_eq_zero_iff_of_nonpos fun u _ => sub_nonpos.2 (hs u)).1 h2 v
      (by simp [hv, hvw])
    linarith
  have hM : ∀ p, x p = x p0 → ∀ v, G.Adj p v → v ≠ w → x v = x p0 := by
    intro p hp v hv hvw
    obtain ⟨w', h1, h2⟩ := hcomm p hp
    have h3 := hzero p w' hp h1 h2
    have hww : w' = w := by
      by_contra hne
      have := hsn w' h2 hne
      linarith
    subst hww
    have h4 := hE.diff p
    rw [← Finset.add_sum_erase _ _ (show w' ∈ G.neighborFinset p by simpa using h1), h3,
      sub_zero] at h4
    have h5 : ∑ u ∈ (G.neighborFinset p).erase w', (x p - x u) = 0 := by linarith
    have := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => sub_nonneg.2 (hp ▸ hp0 u)).1 h5 v
      (by simp [hv, hvw])
    linarith
  obtain ⟨u, hu, v, hv, hvw, huv⟩ := hc w (univ.filter fun v => x v = x p0)
    (by simp [hw0, hpos.ne]) ⟨p0, by simp⟩
    ⟨s, by simp; linarith, fun e => by rw [e, hw0] at hneg; exact lt_irrefl _ hneg⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  exact hv (hM u hu v huv hvw)

section split
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- for a neighbour `u` of `v` in `K`: split `N_K(u)` into `v`, `N_G(v)` and the rest -/
lemma split_nbr (K : SimpleGraph V) [DecidableRel K.Adj] {u v : V} (huv : K.Adj u v) (f : V → ℝ) :
    ∑ w ∈ K.neighborFinset u, f w = f v + ∑ w ∈ (G.neighborFinset v).filter (K.Adj u), f w
      + ∑ w ∈ (Gᶜ.neighborFinset v).filter (K.Adj u), f w := by
  have e : K.neighborFinset u = insert v ((G.neighborFinset v).filter (K.Adj u) ∪
      (Gᶜ.neighborFinset v).filter (K.Adj u)) := by
    ext w
    by_cases h1 : w = v
    · simp [h1, huv]
    · by_cases h2 : G.Adj v w <;> simp [h1, h2, Ne.symm h1]
  have hd : Disjoint ((G.neighborFinset v).filter (K.Adj u))
      ((Gᶜ.neighborFinset v).filter (K.Adj u)) := by
    rw [Finset.disjoint_left]; intro w; simp; tauto
  rw [e, Finset.sum_insert (by simp), Finset.sum_union hd]; ring

lemma split_univ (v : V) (f : V → ℝ) :
    ∑ w, f w = f v + ∑ w ∈ G.neighborFinset v, f w + ∑ w ∈ Gᶜ.neighborFinset v, f w := by
  have := nbr_compl G v f
  unfold ns at this
  linarith

/-- the weights in the grounded Laplacian of the complement around `v` -/
noncomputable def wgt (v : V) (i : V) : ℝ := ((G.neighborFinset v).filter (Gᶜ.Adj i)).card

lemma grounded_compl (hc : NoCut Gᶜ) (v : V) (hv : 0 < G.degree v) :
    Grounded Gᶜ (Gᶜ.neighborFinset v) (wgt G v) := by
  constructor
  · intro i _
    unfold wgt
    rcases Nat.eq_zero_or_pos ((G.neighborFinset v).filter (Gᶜ.Adj i)).card with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  · intro S hS hne hb
    have hvS : v ∉ S := fun h => by simpa using hS h
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos] at hv
    obtain ⟨a, ha⟩ := hv
    rw [SimpleGraph.mem_neighborFinset] at ha
    obtain ⟨u, hu, w, hw, hwv, huw⟩ := hc v S hvS hne
      ⟨a, fun h => by have := hS h; simp [ha] at this, ha.ne'⟩
    refine ⟨u, hu, w, ?_, hw, huw⟩
    by_contra hwT
    have haw : G.Adj v w := by
      by_contra h
      exact hwT (by simp [h, Ne.symm hwv])
    have h0 := hb u hu
    unfold wgt at h0
    have : ((G.neighborFinset v).filter (Gᶜ.Adj u)).card = 0 := by exact_mod_cast h0
    rw [Finset.card_eq_zero] at this
    have h1 : w ∈ (G.neighborFinset v).filter (Gᶜ.Adj u) := by
      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]; exact ⟨haw, huw⟩
    rw [this] at h1; simp at h1

/-- equation (31) -/
lemma gl_eig {y : V → ℝ} (hy : Eig Gᶜ y) (v : V) {i : V} (hi : i ∈ Gᶜ.neighborFinset v) :
    gl Gᶜ (Gᶜ.neighborFinset v) (wgt G v) y i
      = y v + ∑ j ∈ (G.neighborFinset v).filter (Gᶜ.Adj i), y j := by
  have hiv : Gᶜ.Adj i v := ((SimpleGraph.mem_neighborFinset _ _ _).1 hi).symm
  have h1 := split_nbr G Gᶜ hiv (fun w => y i - y w)
  have h2 := hy.diff i
  rw [h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h2
  unfold gl wgt
  linarith

lemma eig_compl {y : V → ℝ} (hy : Eig Gᶜ y) (h0 : ∑ v, y v = 0) (v : V) :
    ns G y v = ((G.degree v : ℝ) + 1 - Fintype.card V) * y v := by
  have := hy v
  rw [nbr_compl, deg_compl, h0] at this
  linarith

end split

/-- squared norm of the positive part -/
noncomputable def pos2 (X : V → ℝ) : ℝ := ∑ v, max (X v) 0 ^ 2

lemma cs_pos (X : V → ℝ) (A : Finset V) {s : ℝ} (h0 : 0 ≤ s) (hs : s ≤ ∑ v ∈ A, X v) :
    s ^ 2 ≤ A.card * ∑ v ∈ A, max (X v) 0 ^ 2 := by
  have h1 : ∑ v ∈ A, X v ≤ ∑ v ∈ A, max (X v) 0 := Finset.sum_le_sum fun _ _ => le_max_left _ _
  have h2 := sq_sum_le_card_mul_sum_sq (s := A) (f := fun v => max (X v) 0)
  have h3 : s ^ 2 ≤ (∑ v ∈ A, max (X v) 0) ^ 2 := by
    apply pow_le_pow_left₀ h0; linarith
  linarith

lemma pos2_ge (X : V → ℝ) (A : Finset V) : ∑ v ∈ A, max (X v) 0 ^ 2 ≤ pos2 X :=
  Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

/-- inequality (8) -/
lemma deg_bound {G : SimpleGraph V} [DecidableRel G.Adj] {X : V → ℝ} (h : Eig G X) {v : V}
    (hv : 0 ≤ X v) (hd : 1 ≤ G.degree v) :
    X v ^ 2 * ((G.degree v : ℝ) ^ 2 - G.degree v + 1) ≤ G.degree v * pos2 X := by
  have h1 := h v
  have hd' : (1 : ℝ) ≤ G.degree v := by exact_mod_cast hd
  have h2 := cs_pos X (G.neighborFinset v) (s := ((G.degree v : ℝ) - 1) * X v)
    (mul_nonneg (by linarith) hv) (le_of_eq h1.symm)
  rw [SimpleGraph.card_neighborFinset_eq_degree] at h2
  have h3 := pos2_ge X (insert v (G.neighborFinset v))
  rw [Finset.sum_insert (by simp), max_eq_left hv] at h3
  nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ G.degree v)]

end Snn
