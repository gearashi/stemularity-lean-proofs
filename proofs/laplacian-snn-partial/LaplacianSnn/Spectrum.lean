module

public import LaplacianSnn.Basic

@[expose] public section

/-!
# From the spectrum to eigenvectors

A graph with Laplacian spectrum `{0, 1, …, n - 1}` is eigensimple: `G` and its complement both have a
simple eigenvalue `1`, and all their other non-zero eigenvalues are at least `2`.
-/

open Finset Matrix

namespace Snn

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Laplacian spectrum of `G` is `{0, 1, …, n - 1}`, where `n` is the number of vertices. -/
def RealizesSnn (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  spectrum ℝ (G.lapMatrix ℝ) = {t : ℝ | ∃ i : ℕ, i < Fintype.card V ∧ t = i}

/-- An orthonormal eigenbasis of the Laplacian, in coordinates. -/
structure EB (G : SimpleGraph V) [DecidableRel G.Adj] (lam : V → ℝ) (B : V → V → ℝ) : Prop where
  pars : ∀ z w : V → ℝ, ∑ i, (∑ v, B i v * z v) * (∑ v, B i v * w v) = ∑ v, z v * w v
  orth : ∀ i j, ∑ v, B i v * B j v = if i = j then 1 else 0
  eig : ∀ i v, (G.degree v : ℝ) * B i v - ns G (B i) v = lam i * B i v

variable {G : SimpleGraph V} [DecidableRel G.Adj]

lemma exists_EB (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ lam B, EB G lam B ∧ spectrum ℝ (G.lapMatrix ℝ) = Set.range lam := by
  have hA : (G.lapMatrix ℝ).IsHermitian := G.isHermitian_lapMatrix ℝ
  refine ⟨hA.eigenvalues, fun i v => hA.eigenvectorBasis i v, ⟨?_, ?_, ?_⟩,
    hA.spectrum_real_eq_range_eigenvalues⟩
  · intro z w
    have h := hA.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 z) (WithLp.toLp 2 w)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h
    simp_rw [mul_comm (w _)] at h
    rw [← h]
  · intro i j
    have h := orthonormal_iff_ite.1 hA.eigenvectorBasis.orthonormal i j
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h
    rw [← h]
    exact Finset.sum_congr rfl fun v _ => mul_comm _ _
  · intro i v
    have h := congrFun (hA.mulVec_eigenvectorBasis i) v
    rw [SimpleGraph.lapMatrix_mulVec_apply] at h
    simpa [ns] using h

/-- the eigenvalues as natural numbers -/
lemma exists_data (h : RealizesSnn G) : ∃ (g : V → ℕ) (B : V → V → ℝ), Function.Injective g ∧
    (∀ v, g v < Fintype.card V) ∧ (∀ i < Fintype.card V, ∃ v, g v = i) ∧
    EB G (fun v => (g v : ℝ)) B := by
  obtain ⟨lam, B, hB, hs⟩ := exists_EB G
  unfold RealizesSnn at h
  rw [hs] at h
  have h1 : ∀ v, ∃ i : ℕ, i < Fintype.card V ∧ lam v = i := fun v => by
    have : lam v ∈ Set.range lam := ⟨v, rfl⟩
    rw [h] at this; exact this
  choose g hg hlam using h1
  have h2 : ∀ i < Fintype.card V, ∃ v, g v = i := by
    intro i hi
    have : (i : ℝ) ∈ Set.range lam := by rw [h]; exact ⟨i, hi, rfl⟩
    obtain ⟨v, hv⟩ := this
    rw [hlam] at hv
    exact ⟨v, by exact_mod_cast hv⟩
  have h3 : Function.Bijective (fun v => (⟨g v, hg v⟩ : Fin (Fintype.card V))) := by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨fun i => ?_, by simp⟩
    obtain ⟨v, hv⟩ := h2 i i.2
    exact ⟨v, Fin.ext hv⟩
  refine ⟨g, B, fun a b hab => h3.1 (Fin.ext hab), hg, h2, ?_⟩
  have : lam = fun v => (g v : ℝ) := funext hlam
  rwa [this] at hB

/-- the Laplacian is symmetric -/
lemma lap_symm (z w : V → ℝ) : ∑ v, z v * ((G.degree v : ℝ) * w v - ns G w v)
    = ∑ v, ((G.degree v : ℝ) * z v - ns G z v) * w v := by
  have h : ∑ v, z v * ns G w v = ∑ v, ns G z v * w v := by
    unfold ns
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [sum_nbr_comm G (fun v w' => z v * w w')]
  simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [h]
  congr 1
  exact Finset.sum_congr rfl fun v _ => by ring

lemma EB.quad {lam : V → ℝ} {B : V → V → ℝ} (h : EB G lam B) (z : V → ℝ) :
    ∑ v, z v * ((G.degree v : ℝ) * z v - ns G z v) = ∑ i, lam i * (∑ v, B i v * z v) ^ 2 := by
  rw [← h.pars z (fun v => (G.degree v : ℝ) * z v - ns G z v)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lap_symm (B i) z]
  simp_rw [h.eig, mul_assoc]
  rw [← Finset.mul_sum]
  ring

lemma EB.sq {lam : V → ℝ} {B : V → V → ℝ} (h : EB G lam B) (z : V → ℝ) :
    ∑ v, z v ^ 2 = ∑ i, (∑ v, B i v * z v) ^ 2 := by
  have := h.pars z z
  simp_rw [← pow_two] at this
  exact this.symm

/-- eigenvectors for non-zero eigenvalues have sum zero -/
lemma EB.sum_zero {lam : V → ℝ} {B : V → V → ℝ} (h : EB G lam B) {i : V} (hi : lam i ≠ 0) :
    ∑ v, B i v = 0 := by
  have h1 : ∑ v, lam i * B i v = 0 := by
    simp_rw [← h.eig, Finset.sum_sub_distrib]
    rw [sum_ns, sub_self]
  rw [← Finset.mul_sum] at h1
  exact (mul_eq_zero.1 h1).resolve_left hi

/-- the square of the sum of `z` is `n` times the square of its first coefficient -/
lemma EB.sum_sq {lam : V → ℝ} {B : V → V → ℝ} (h : EB G lam B) {o : V}
    (ho : ∀ i, i ≠ o → lam i ≠ 0) (z : V → ℝ) :
    (∑ v, z v) ^ 2 = Fintype.card V * (∑ v, B o v * z v) ^ 2 := by
  have h1 := h.pars (fun _ => 1) z
  have h2 := h.pars (fun _ => 1) (fun _ => 1)
  simp only [mul_one, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1 h2
  rw [Finset.sum_eq_single o (fun i _ hi => by rw [h.sum_zero (ho i hi), zero_mul])
    (by simp)] at h1 h2
  rw [← h1, mul_pow, ← h2]
  ring

/-- a graph with spectrum `{0, …, n - 1}` is eigensimple (Section 4.1) -/
theorem eigensimple (hr : RealizesSnn G) (hn : 3 < Fintype.card V) :
    ∃ x y, One G x ∧ One Gᶜ y := by
  obtain ⟨g, B, hinj, hlt, hex, hB⟩ := exists_data hr
  obtain ⟨o, ho⟩ := hex 0 (by omega)
  obtain ⟨a, ha⟩ := hex 1 (by omega)
  obtain ⟨b, hb⟩ := hex (Fintype.card V - 1) (by omega)
  have hnpos : (0 : ℝ) < Fintype.card V := by
    have : 0 < Fintype.card V := by omega
    exact_mod_cast this
  have ho' : ∀ i, i ≠ o → (g i : ℝ) ≠ 0 := fun i hi h => hi (hinj (by
    rw [ho]; exact_mod_cast h))
  have hoa : o ≠ a := fun e => by rw [e, ha] at ho; omega
  have hob : o ≠ b := fun e => by rw [e, hb] at ho; omega
  have hbR : (g b : ℝ) = Fintype.card V - 1 := by
    rw [hb, Nat.cast_sub (by omega), Nat.cast_one]
  have hone : ∀ i, ∑ v, B i v ^ 2 = 1 := fun i => by
    have := hB.orth i i
    simp only [ite_true] at this
    rw [← this]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hs := fun z => hB.sum_sq (o := o) ho' z
  refine ⟨B a, B b, ⟨hone a, fun v => ?_, fun z => ?_⟩, ⟨hone b, fun v => ?_, fun z => ?_⟩⟩
  · have := hB.eig a v
    simp only [ha, Nat.cast_one] at this
    linarith
  · rw [hB.quad, hB.sq, hs]
    have h1 : 2 / (Fintype.card V : ℝ) * (Fintype.card V * (∑ v, B o v * z v) ^ 2)
        = ∑ i, if i = o then 2 * (∑ v, B i v * z v) ^ 2 else 0 := by
      rw [Finset.sum_ite_eq' univ o]; simp; field_simp
    have h2 : (∑ v, B a v * z v) ^ 2
        = ∑ i, if i = a then (∑ v, B i v * z v) ^ 2 else 0 := by
      rw [Finset.sum_ite_eq' univ a]; simp
    rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hq := sq_nonneg (∑ v, B i v * z v)
    by_cases hio : i = o
    · subst hio; rw [ite_eq_left rfl, ite_eq_right hoa, ho]; simp
    by_cases hia : i = a
    · subst hia; rw [ite_eq_right hio, ite_eq_left rfl, ha]; push_cast; linarith
    rw [ite_eq_right hio, ite_eq_right hia]
    have h3 : 2 ≤ g i := by
      by_contra hc
      have h4 : g i = 0 ∨ g i = 1 := by omega
      rcases h4 with h4 | h4
      · exact hio (hinj (h4.trans ho.symm))
      · exact hia (hinj (h4.trans ha.symm))
    have h4 : (2 : ℝ) ≤ g i := by exact_mod_cast h3
    have := mul_le_mul_of_nonneg_right h4 hq
    linarith
  · have h1 := hB.eig b v
    simp only [hbR] at h1
    have h2 : ∑ v, B b v = 0 := hB.sum_zero (ho' b hob.symm)
    rw [nbr_compl, deg_compl, h2]
    linarith
  · have hq2 : ∑ v, z v * ((Gᶜ.degree v : ℝ) * z v - ns Gᶜ z v)
        = Fintype.card V * ∑ v, z v ^ 2 - (∑ v, z v) ^ 2
          - ∑ v, z v * ((G.degree v : ℝ) * z v - ns G z v) := by
      have h1 : ∀ v, z v * ((Gᶜ.degree v : ℝ) * z v - ns Gᶜ z v)
          = Fintype.card V * z v ^ 2 - z v * (∑ w, z w)
            - z v * ((G.degree v : ℝ) * z v - ns G z v) := by
        intro v
        rw [nbr_compl, deg_compl]; ring
      simp_rw [h1, Finset.sum_sub_distrib]
      rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
    rw [hq2, hB.quad, hB.sq, hs]
    have h1 : 2 / (Fintype.card V : ℝ) * (Fintype.card V * (∑ v, B o v * z v) ^ 2)
        - Fintype.card V * (∑ v, B o v * z v) ^ 2
        = ∑ i, if i = o then (2 - Fintype.card V) * (∑ v, B i v * z v) ^ 2 else 0 := by
      rw [Finset.sum_ite_eq' univ o]; simp; field_simp
    have h2 : (∑ v, B b v * z v) ^ 2
        = ∑ i, if i = b then (∑ v, B i v * z v) ^ 2 else 0 := by
      rw [Finset.sum_ite_eq' univ b]; simp
    suffices hsuff : 2 * ∑ i, (∑ v, B i v * z v) ^ 2
        ≤ Fintype.card V * ∑ i, (∑ v, B i v * z v) ^ 2 - ∑ i, (g i : ℝ) * (∑ v, B i v * z v) ^ 2
          + (∑ i, if i = o then (2 - Fintype.card V) * (∑ v, B i v * z v) ^ 2 else 0)
          + ∑ i, if i = b then (∑ v, B i v * z v) ^ 2 else 0 by
      rw [← h1, ← h2] at hsuff; linarith
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hq := sq_nonneg (∑ v, B i v * z v)
    by_cases hio : i = o
    · subst hio; rw [ite_eq_left rfl, ite_eq_right hob, ho]; push_cast; linarith
    by_cases hib : i = b
    · subst hib; rw [ite_eq_right hio, ite_eq_left rfl, hbR]; linarith
    rw [ite_eq_right hio, ite_eq_right hib]
    have h3 : g i + 2 ≤ Fintype.card V := by
      have h4 := hlt i
      have h5 : g i ≠ Fintype.card V - 1 := fun h => hib (hinj (h.trans hb.symm))
      omega
    have h4 : (g i : ℝ) + 2 ≤ Fintype.card V := by exact_mod_cast h3
    have := mul_le_mul_of_nonneg_right h4 hq
    linarith

end Snn
