module

public import LaplacianSnn.Spectrum

@[expose] public section

/-!
# The two classical necessary conditions

If a graph on `n ≥ 2` vertices has Laplacian spectrum `{0, 1, …, n - 1}`, then `n ≡ 0, 1 (mod 4)`
(the trace is twice the number of edges) and `n ∣ (n - 1)!` (matrix-tree theorem); so `n` is neither
prime nor `4`.
-/

open Finset Matrix

set_option linter.unusedSectionVars false

namespace Snn

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- the eigenvalues are `0, …, n - 1` -/
lemma image_eigen {g : V → ℕ} (hlt : ∀ v, g v < Fintype.card V)
    (hex : ∀ i < Fintype.card V, ∃ v, g v = i) :
    (univ : Finset V).image g = Finset.range (Fintype.card V) := by
  ext i
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
  exact ⟨fun ⟨v, hv⟩ => hv ▸ hlt v, hex i⟩

lemma EB.trace {lam : V → ℝ} {B : V → V → ℝ} (h : EB G lam B) :
    ∑ i, lam i = ∑ v, (G.degree v : ℝ) := by
  have h1 : ∀ v, ∑ i, B i v * ((G.degree v : ℝ) * B i v - ns G (B i) v) = G.degree v := by
    intro v
    have hp : ∀ w, ∑ i, B i v * B i w = if v = w then 1 else 0 := by
      intro w
      have := h.pars (Pi.single v 1) (Pi.single w 1)
      simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true] at this
      rw [this]
      by_cases hvw : v = w
      · subst hvw; simp
      · simp [hvw, Ne.symm hvw]
    unfold ns
    simp_rw [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    simp only [hp]
    rw [Finset.sum_eq_zero (s := G.neighborFinset v) (fun w hw => by
      have : v ≠ w := by
        rintro rfl; simp at hw
      simp [this])]
    have h2 : ∀ i, B i v * ((G.degree v : ℝ) * B i v) = G.degree v * (B i v * B i v) :=
      fun i => by ring
    simp_rw [h2]
    rw [← Finset.mul_sum, hp]
    simp
  rw [Finset.sum_congr rfl fun v _ => (h1 v).symm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [h.eig]
  have h2 : ∀ v, B i v * (lam i * B i v) = lam i * (B i v * B i v) := fun v => by ring
  simp_rw [h2]
  rw [← Finset.mul_sum, h.orth]
  simp

/-- the number of vertices is `0` or `1` modulo `4` -/
theorem card_mod_four (hr : RealizesSnn G) :
    Fintype.card V % 4 = 0 ∨ Fintype.card V % 4 = 1 := by
  obtain ⟨g, B, hinj, hlt, hex, hB⟩ := exists_data hr
  have h1 := hB.trace
  have h2 : ∑ i, g i = ∑ v, G.degree v := by exact_mod_cast h1
  rw [G.sum_degrees_eq_twice_card_edges] at h2
  have h3 : ∑ i, g i = ∑ i ∈ Finset.range (Fintype.card V), i := by
    rw [← image_eigen hlt hex, Finset.sum_image fun a _ b _ hab => hinj hab]
  have h4 := Finset.sum_range_id_mul_two (Fintype.card V)
  rw [← h3, h2] at h4
  generalize Fintype.card V = n at h4 ⊢
  generalize G.edgeFinset.card = e at h4
  have h5 : n * (n - 1) % 4 = 0 := by rw [← h4]; omega
  have h6 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h6 with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · have h7 : (n - 1) % 4 = 1 := by omega
    rw [Nat.mul_mod, h, h7] at h5; omega
  · have h7 : (n - 1) % 4 = 2 := by omega
    rw [Nat.mul_mod, h, h7] at h5; omega

/-- an `n × n` integer matrix whose rows and columns all sum to `n` has determinant divisible
by `n²` -/
lemma sq_dvd_det [Nonempty V] (M : Matrix V V ℤ) (hrow : ∀ v, ∑ w, M v w = Fintype.card V)
    (hcol : ∀ w, ∑ v, M v w = Fintype.card V) :
    (Fintype.card V : ℤ) * Fintype.card V ∣ M.det := by
  obtain ⟨o⟩ := ‹Nonempty V›
  have h1 : (M.updateRow o ((Fintype.card V : ℤ) • fun _ => (1 : ℤ))).det = M.det := by
    have h2 := Matrix.det_updateRow_sum M o (fun _ => 1)
    rw [one_smul] at h2
    rw [← h2]
    congr 2
    ext w
    rw [Finset.sum_apply]
    simp [hcol]
  rw [Matrix.det_updateRow_smul] at h1
  rw [← h1]
  refine mul_dvd_mul_left _ ?_
  set M' := M.updateRow o fun _ => (1 : ℤ) with hM'
  have h4 : M' *ᵥ (fun _ => 1) = (Fintype.card V : ℤ) • fun _ => 1 := by
    ext v
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul]
    by_cases hv : v = o
    · subst hv; simp [hM', Matrix.updateRow_self]
    · simp only [hM', Matrix.updateRow_ne hv]; exact hrow v
  have h5 : M'.adjugate *ᵥ (M' *ᵥ (fun _ => 1)) = M'.det • fun _ => 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [h4, Matrix.mulVec_smul] at h5
  have h6 := congrFun h5 o
  simp only [Pi.smul_apply, smul_eq_mul, mul_one] at h6
  exact ⟨_, h6.symm⟩

/-- the integer matrix `L + J` -/
def LJ (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℤ :=
  fun v w => (if v = w then (G.degree v : ℤ) else 0) - (if G.Adj v w then 1 else 0) + 1

lemma LJ_row (v : V) : ∑ w, LJ G v w = Fintype.card V := by
  unfold LJ
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_boole]
  have : (univ.filter fun w => G.Adj v w) = G.neighborFinset v := by ext w; simp
  rw [this, SimpleGraph.card_neighborFinset_eq_degree]
  simp

lemma LJ_symm (v w : V) : LJ G v w = LJ G w v := by
  unfold LJ
  by_cases h : v = w
  · subst h; rfl
  · simp [h, Ne.symm h, G.adj_comm]

lemma LJ_mul (w : V) (f : V → ℝ) :
    ∑ v, f v * (LJ G v w : ℝ) = (G.degree w : ℝ) * f w - ns G f w + ∑ v, f v := by
  have h1 : ∀ v, f v * (LJ G v w : ℝ)
      = (if v = w then (G.degree w : ℝ) * f w else 0) - (if G.Adj w v then f v else 0) + f v := by
    intro v
    unfold LJ
    by_cases h : v = w
    · subst h; simp; ring
    · by_cases h' : G.Adj w v
      · simp [h, h', h'.symm]
      · have h'' : ¬ G.Adj v w := fun e => h' e.symm
        simp [h, h', h'']
  simp_rw [h1]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq' univ w, ← Finset.sum_filter]
  have : (univ.filter fun v => G.Adj w v) = G.neighborFinset w := by ext w; simp
  rw [this]
  simp [ns]

/-- `n ∣ (n - 1)!`, the integrality of the number of spanning trees -/
theorem card_dvd_factorial (hr : RealizesSnn G) (hn : 1 < Fintype.card V) :
    Fintype.card V ∣ (Fintype.card V - 1).factorial := by
  obtain ⟨g, B, hinj, hlt, hex, hB⟩ := exists_data hr
  obtain ⟨o, ho⟩ := hex 0 (by omega)
  have ho' : ∀ i, i ≠ o → (g i : ℝ) ≠ 0 := fun i hi h => hi (hinj (by
    rw [ho]; exact_mod_cast h))
  have : Nonempty V := ⟨o⟩
  have hs : ∀ i, i ≠ o → ∑ v, B i v = 0 := fun i hi => hB.sum_zero (ho' i hi)
  have hso : (∑ v, B o v) * ∑ v, B o v = Fintype.card V := by
    have h1 := hB.sum_sq (o := o) ho' (B o)
    rw [hB.orth, ite_eq_left rfl] at h1
    linarith
  set U : Matrix V V ℝ := Matrix.of B with hU
  set MR : Matrix V V ℝ := (LJ G).map (Int.cast : ℤ → ℝ) with hMR
  have hUU : U * Uᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← hB.orth i j]
    rfl
  have hD : U * MR * Uᵀ
      = Matrix.diagonal fun i => (g i : ℝ) + if i = o then (Fintype.card V : ℝ) else 0 := by
    ext i j
    have h1 : ∀ w, (U * MR) i w = g i * B i w + ∑ v, B i v := by
      intro w
      rw [← hB.eig i w, ← LJ_mul]
      rfl
    rw [Matrix.mul_apply]
    simp_rw [h1]
    have h2 : ∑ w, ((g i : ℝ) * B i w + ∑ v, B i v) * Uᵀ w j
        = g i * ∑ w, B i w * B j w + (∑ v, B i v) * ∑ v, B j v := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [hU, Matrix.transpose_apply, Matrix.of_apply]; ring
    rw [h2, hB.orth, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hio : i = o
      · subst hio; rw [hso]; simp
      · rw [hs i hio]; simp [hio]
    · by_cases hio : i = o
      · subst hio; rw [hs j (Ne.symm hij)]; simp [hij]
      · rw [hs i hio]; simp [hij]
  have hdet : MR.det = Fintype.card V * (Fintype.card V - 1).factorial := by
    have h1 := congrArg Matrix.det hD
    have h2 := congrArg Matrix.det hUU
    rw [Matrix.det_mul, Matrix.det_one] at h2
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at h1
    have h3 : U.det * MR.det * Uᵀ.det = MR.det := by
      calc _ = MR.det * (U.det * Uᵀ.det) := by ring
        _ = _ := by rw [h2, mul_one]
    rw [← h3, h1, ← Finset.mul_prod_erase univ _ (Finset.mem_univ o)]
    simp only [ho, Nat.cast_zero, zero_add, ite_true]
    congr 1
    have h4 : ∏ i ∈ univ.erase o, ((g i : ℝ) + if i = o then (Fintype.card V : ℝ) else 0)
        = ((∏ i ∈ univ.erase o, g i : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun i hi => ?_
      simp [(Finset.mem_erase.1 hi).1]
    rw [h4]
    congr 1
    have h5 : (univ.erase o).image g = Finset.Ico 1 (Fintype.card V - 1 + 1) := by
      ext k
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Ico]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have h6 := hlt i
        have h7 : g i ≠ 0 := fun h => hi (hinj (h.trans ho.symm))
        omega
      · rintro ⟨h6, h7⟩
        obtain ⟨i, hi⟩ := hex k (by omega)
        refine ⟨i, ?_, hi⟩
        rintro rfl
        omega
    rw [← Finset.prod_Ico_id_eq_factorial, ← h5,
      Finset.prod_image fun a _ b _ hab => hinj hab]
  have hdetZ : (LJ G).det = Fintype.card V * (Fintype.card V - 1).factorial := by
    have h1 : ((LJ G).det : ℝ) = MR.det := Int.cast_det (LJ G)
    rw [hdet] at h1
    exact_mod_cast h1
  have h7 := sq_dvd_det (LJ G) LJ_row (fun w => by simp_rw [LJ_symm _ w]; exact LJ_row w)
  rw [hdetZ] at h7
  have h8 : (Fintype.card V : ℤ) ≠ 0 := by
    have : Fintype.card V ≠ 0 := by omega
    exact_mod_cast this
  have h9 := Int.dvd_of_mul_dvd_mul_left h8 h7
  exact_mod_cast h9

/-- the number of vertices is not prime -/
theorem card_not_prime (hr : RealizesSnn G) : ¬ (Fintype.card V).Prime := by
  intro hp
  have h := card_dvd_factorial hr hp.one_lt
  rw [hp.dvd_factorial] at h
  have := hp.pos
  omega

end Snn
