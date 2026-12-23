/-
Talagrand's operator cotype problem (Research Problem 19.1.2 in M. Talagrand, "Upper and Lower Bounds
for Stochastic Processes", 2nd ed., Springer 2021): is there a universal constant `L` with
`C_q^r(U) ≤ L max (C_q^g(U), ‖U‖_{q,1})` for every bounded operator `U` between Banach spaces?

The answer is no (Xinglong Wu, arXiv:2609.19731v1, for `q = 2`). This file proves it for every fixed
real `q ≥ 2`, with Wu's spaces: `ℓ_∞^n` with the norm `max (‖v‖_∞, ‖W v‖_∞ / τ)`, `W` the Walsh matrix.
The scale `τ` is larger than Wu's, and the Gaussian estimate `gauss_core` is a new elementary argument
that replaces the cited bound for the Gaussian cotype constant of `ℓ_∞^n`; the ratio is only shown to
be unbounded, without Wu's rate `√(log n)`.

Main results: `talagrand_operator_cotype`, `exists_counterexample`, `kwapien_decomposition`.
First written for Lean 4.33.1, now for the Lean and Mathlib versions of this repository.
-/
module

public import Mathlib

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal BigOperators

universe u

namespace OperatorCotype

/-- The law of `m` independent standard Gaussian variables. -/
noncomputable def stdGauss (m : ℕ) : Measure (Fin m → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance (m : ℕ) : IsProbabilityMeasure (stdGauss m) := by unfold stdGauss; infer_instance

local notation "γ" => gaussianReal 0 1

lemma memLp_eval {m : ℕ} (i : Fin m) : MemLp (fun g : Fin m → ℝ => g i) 2 (stdGauss m) := by
  have h := (measurePreserving_eval (fun _ : Fin m => γ) i)
  exact (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).comp_measurePreserving h

/-- The linear combination `∑ g i * c i`. -/
def lin {m : ℕ} (c : Fin m → ℝ) (g : Fin m → ℝ) : ℝ := ∑ i, g i * c i

/-- Euclidean length of the coefficient vector. -/
noncomputable def len {m : ℕ} (c : Fin m → ℝ) : ℝ := Real.sqrt (∑ i, c i ^ 2)

lemma len_nonneg {m : ℕ} (c : Fin m → ℝ) : 0 ≤ len c := Real.sqrt_nonneg _

lemma len_sq {m : ℕ} (c : Fin m → ℝ) : len c ^ 2 = ∑ i, c i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (c i))

lemma measurable_lin {m : ℕ} (c : Fin m → ℝ) : Measurable (lin c) := by
  unfold lin; fun_prop

/-- A linear combination of independent standard Gaussians is a centred Gaussian. -/
lemma law_lin {m : ℕ} (c : Fin m → ℝ) :
    (stdGauss m).map (lin c) = (γ).map (fun z => len c * z) := by
  have hind : iIndepFun (fun (i : Fin m) (g : Fin m → ℝ) => g i * c i) (stdGauss m) :=
    iIndepFun_pi (μ := fun _ : Fin m => γ) (X := fun i (z : ℝ) => z * c i)
      (fun i => (measurable_id.mul_const _).aemeasurable)
  have hlaw : ∀ i, HasLaw (fun g : Fin m → ℝ => g i * c i)
      (gaussianReal 0 (NNReal.mk (c i ^ 2) (sq_nonneg _))) (stdGauss m) := by
    intro i
    have h1 : HasLaw (fun g : Fin m → ℝ => g i) (gaussianReal 0 1) (stdGauss m) :=
      (measurePreserving_eval (fun _ : Fin m => γ) i).hasLaw
    simpa using gaussianReal_mul_const h1 (c i)
  have hsum : HasGaussianLaw (lin c) (stdGauss m) := by
    refine hind.hasGaussianLaw_fun_sum (fun i => ?_)
    exact (hlaw i).hasGaussianLaw
  have hm : ∀ i, ∫ g, g i * c i ∂(stdGauss m) = 0 := by
    intro i
    have := (hlaw i).integral_eq
    rw [this]; simp
  have hmean : ∫ g, lin c g ∂(stdGauss m) = 0 := by
    unfold lin
    rw [integral_finsetSum _ (fun i _ => ((memLp_eval i).mul_const (c i)).integrable (by norm_num))]
    simp [hm]
  have hvar : Var[lin c; stdGauss m] = ∑ i, c i ^ 2 := by
    have := variance_sum_pi (μ := fun _ : Fin m => γ) (X := fun i (z : ℝ) => z * c i)
      (fun i => (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).mul_const (c i))
    have h2 : (∑ i, fun g : Fin m → ℝ => g i * c i) = lin c := by ext; simp [lin]
    rw [h2] at this
    unfold stdGauss
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 := variance_mul_const (c i) (fun z : ℝ => z) (γ)
    simp only [variance_fun_id_gaussianReal] at h3
    rw [h3]; simp
  have h0 : 0 ≤ ∑ i, c i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (c i)
  rw [hsum.map_eq_gaussianReal, hmean, hvar, gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext; simp [len, Real.sq_sqrt h0, h0]

lemma integral_lin {m : ℕ} (c : Fin m → ℝ) (f : ℝ → ℝ) (hf : Measurable f) :
    ∫ g, f (lin c g) ∂(stdGauss m) = ∫ z, f (len c * z) ∂γ := by
  rw [← integral_map (φ := lin c) (measurable_lin c).aemeasurable hf.aestronglyMeasurable, law_lin,
    integral_map (by fun_prop) hf.aestronglyMeasurable]

lemma integrable_lin {m : ℕ} (c : Fin m → ℝ) (f : ℝ → ℝ) (hf : Measurable f) :
    Integrable (fun g => f (lin c g)) (stdGauss m) ↔ Integrable (fun z => f (len c * z)) γ := by
  have h1 := integrable_map_measure (μ := stdGauss m) (f := lin c) (g := f)
    hf.aestronglyMeasurable (measurable_lin c).aemeasurable
  have h2 := integrable_map_measure (μ := γ) (f := fun z => len c * z) (g := f)
    hf.aestronglyMeasurable (by fun_prop)
  rw [law_lin] at h1
  exact h1.symm.trans h2

/-! ### Three constants of the standard normal law -/

/-- `P(|N| > t)` -/
noncomputable def tail (t : ℝ) : ℝ := (γ).real {z | t < |z|}
/-- `E|N|` -/
noncomputable def κ₁ : ℝ := ∫ z, |z| ∂γ
/-- `E N^4` -/
noncomputable def κ₄ : ℝ := ∫ z, z ^ 4 ∂γ

lemma tail_pos (t : ℝ) : 0 < tail t := by
  have h : (γ) {z | t < |z|} ≠ 0 := by
    intro h
    have h1 := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero h
    have h2 : volume (Set.Ioi t) ≤ volume {z : ℝ | t < |z|} :=
      measure_mono fun z hz => lt_of_lt_of_le hz (le_abs_self z)
    rw [h1] at h2
    simp at h2
  exact ENNReal.toReal_pos h (measure_ne_top _ _)

lemma tail_le_one (t : ℝ) : tail t ≤ 1 := measureReal_le_one

lemma integrable_abs : Integrable (fun z : ℝ => |z|) γ :=
  ((memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl).abs

lemma integrable_four : Integrable (fun z : ℝ => z ^ 4) γ := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by simp)).integrable_norm_pow (by norm_num)
  refine h.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [id, Real.norm_eq_abs]
  exact (Even.pow_abs (by decide) z)

lemma κ₁_pos : 0 < κ₁ := by
  unfold κ₁
  rw [integral_pos_iff_support_of_nonneg (fun z => abs_nonneg z) integrable_abs]
  have h := tail_pos 1
  have h' : 0 < (γ) {z | 1 < |z|} := by
    by_contra h0
    have : (γ) {z | 1 < |z|} = 0 := by simpa using h0
    simp [tail, Measure.real, this] at h
  refine lt_of_lt_of_le h' (measure_mono fun z hz => ?_)
  simp only [Function.mem_support]
  have : (1:ℝ) < |z| := hz
  linarith

lemma κ₄_nonneg : 0 ≤ κ₄ := integral_nonneg fun z => by positivity

lemma integral_abs_lin {m : ℕ} (c : Fin m → ℝ) :
    ∫ g, |lin c g| ∂(stdGauss m) = len c * κ₁ := by
  rw [integral_lin c (fun z => |z|) (by fun_prop)]
  simp only [abs_mul, abs_of_nonneg (len_nonneg c)]
  rw [integral_const_mul]; rfl

lemma integrable_abs_lin {m : ℕ} (c : Fin m → ℝ) :
    Integrable (fun g => |lin c g|) (stdGauss m) := by
  rw [integrable_lin c (fun z => |z|) (by fun_prop)]
  simp only [abs_mul]
  exact integrable_abs.const_mul _

lemma integral_four_lin {m : ℕ} (c : Fin m → ℝ) :
    ∫ g, lin c g ^ 4 ∂(stdGauss m) = len c ^ 4 * κ₄ := by
  rw [integral_lin c (fun z => z ^ 4) (by fun_prop)]
  simp only [mul_pow]
  rw [integral_const_mul]; rfl

lemma integrable_four_lin {m : ℕ} (c : Fin m → ℝ) :
    Integrable (fun g => lin c g ^ 4) (stdGauss m) := by
  rw [integrable_lin c (fun z => z ^ 4) (by fun_prop)]
  simp only [mul_pow]
  exact integrable_four.const_mul _

/-- Indicator of `|z| > s`. -/
noncomputable def ind (s z : ℝ) : ℝ := if s < |z| then 1 else 0
/-- `sign z` on `|z| > s`, zero elsewhere. -/
noncomputable def cut (s z : ℝ) : ℝ := if s < |z| then SignType.sign z else 0

lemma measurable_ind (s : ℝ) : Measurable (ind s) :=
  Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const measurable_const

lemma measurable_sign' : Measurable (fun z : ℝ => ((SignType.sign z : SignType) : ℝ)) := by
  have : (fun z : ℝ => ((SignType.sign z : SignType) : ℝ)) =
      fun z => if 0 < z then 1 else if z < 0 then -1 else 0 := by
    ext z; rw [sign_apply]; split_ifs <;> simp
  rw [this]
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

lemma measurable_cut (s : ℝ) : Measurable (cut s) :=
  Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_sign' measurable_const

lemma ind_nonneg (s z : ℝ) : 0 ≤ ind s z := by unfold ind; split_ifs <;> norm_num
lemma ind_le_one (s z : ℝ) : ind s z ≤ 1 := by unfold ind; split_ifs <;> norm_num

lemma abs_cut_le (s z : ℝ) : |cut s z| ≤ ind s z := by
  unfold cut ind
  split_ifs
  · rcases lt_trichotomy z 0 with h | h | h <;> simp [h]
  · simp

lemma cut_mul_self (s z : ℝ) : cut s z * z = ind s z * |z| := by
  unfold cut ind
  split_ifs
  · rw [one_mul, sign_mul_self]
  · simp

lemma ind_mul_ge (s z : ℝ) : s * ind s z ≤ cut s z * z := by
  rw [cut_mul_self]; unfold ind
  split_ifs with h
  · linarith
  · simp

lemma integral_ind_lin {m : ℕ} (c : Fin m → ℝ) (t : ℝ) (hc : 0 < len c) :
    ∫ g, ind (t * len c) (lin c g) ∂(stdGauss m) = tail t := by
  rw [integral_lin c _ (measurable_ind _)]
  have : (fun z => ind (t * len c) (len c * z)) = Set.indicator {z | t < |z|} (fun _ => (1:ℝ)) := by
    ext z
    unfold ind
    have h : t * len c < |len c * z| ↔ t < |z| := by
      rw [abs_mul, abs_of_pos hc, mul_comm t, mul_lt_mul_iff_right₀ hc]
    simp only [h, Set.indicator, Set.mem_ofPred_eq]
  rw [this, integral_indicator (measurableSet_lt measurable_const (by fun_prop))]
  simp [tail]

lemma integral_ind_lin_le {m : ℕ} (c : Fin m → ℝ) (t : ℝ) :
    ∫ g, ind (t * len c) (lin c g) ∂(stdGauss m) ≤ tail t := by
  rcases (len_nonneg c).eq_or_lt with h | h
  · rw [integral_lin c _ (measurable_ind _), ← h]
    simp [ind, (tail_pos t).le]
  · exact (integral_ind_lin c t h).le

lemma integrable_bdd_lin {m : ℕ} (c : Fin m → ℝ) (f : ℝ → ℝ) (hf : Measurable f)
    (h1 : ∀ z, |f z| ≤ 1) : Integrable (fun g => f (lin c g)) (stdGauss m) :=
  (integrable_const (1:ℝ)).mono' (hf.comp (measurable_lin c)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g => by simpa using h1 _)

/-! ### Independence of combinations with disjoint supports -/

lemma lin_eq_sum {m : ℕ} (c : Fin m → ℝ) (S : Finset (Fin m)) (h : ∀ i ∉ S, c i = 0) (g : Fin m → ℝ) :
    lin c g = ∑ i : S, g i * c i := by
  rw [Finset.sum_coe_sort S (fun i => g i * c i)]
  unfold lin
  symm
  apply Finset.sum_subset (Finset.subset_univ S)
  intro i _ hi
  simp [h i hi]

lemma indep_lin {m : ℕ} (c d : Fin m → ℝ) (h : ∀ i, c i = 0 ∨ d i = 0) :
    IndepFun (lin c) (lin d) (stdGauss m) := by
  classical
  let S : Finset (Fin m) := univ.filter fun i => c i ≠ 0
  let T : Finset (Fin m) := univ.filter fun i => c i = 0
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]; intro i hi hi'
    simp [S, T] at hi hi'; exact hi hi'
  have hind : iIndepFun (fun (i : Fin m) (g : Fin m → ℝ) => g i) (stdGauss m) :=
    iIndepFun_pi (μ := fun _ : Fin m => γ) (X := fun _ (z : ℝ) => z)
      (fun i => measurable_id.aemeasurable)
  have h1 := hind.indepFun_finset S T hST (fun i => measurable_pi_apply i)
  have h2 := h1.comp (φ := fun a : S → ℝ => ∑ i : S, a i * c i) (ψ := fun a : T → ℝ => ∑ i : T, a i * d i)
    (by fun_prop) (by fun_prop)
  have e1 : lin c = (fun a : S → ℝ => ∑ i : S, a i * c i) ∘ (fun a (i : S) => a i) := by
    ext g; rw [lin_eq_sum c S (by intro i hi; simpa [S] using hi)]; rfl
  have e2 : lin d = (fun a : T → ℝ => ∑ i : T, a i * d i) ∘ (fun a (i : T) => a i) := by
    ext g
    rw [lin_eq_sum d T (by intro i hi; exact (h i).resolve_left (by simpa [T] using hi))]; rfl
  rw [e1, e2]; exact h2

/-- `E ψ(Y) Z = 0` when `Z` is a centred combination independent of `Y`. -/
lemma integral_cross {m : ℕ} (c d : Fin m → ℝ) (h : ∀ i, c i = 0 ∨ d i = 0) (f : ℝ → ℝ)
    (hf : Measurable f) : ∫ g, f (lin c g) * lin d g ∂(stdGauss m) = 0 := by
  have h1 := (indep_lin c d h).comp hf measurable_id
  have h2 := h1.integral_fun_mul_eq_mul_integral
    (hf.comp (measurable_lin c)).aestronglyMeasurable (measurable_lin d).aestronglyMeasurable
  have h3 : ∫ g, lin d g ∂(stdGauss m) = 0 := by
    rw [integral_lin d (fun z => z) measurable_id, integral_const_mul]
    simp
  simpa [h3] using h2

/-! ### The Gaussian average of vectors in `ℓ_∞` -/

section core
variable {ι : Type*} [Fintype ι] [Nonempty ι] {m : ℕ}

/-- The random vector `∑ g i • x i`. -/
def vec {X : Type u} [AddCommMonoid X] [Module ℝ X] (x : Fin m → X) (g : Fin m → ℝ) : X :=
  ∑ i, g i • x i

omit [Fintype ι] [Nonempty ι] in
lemma vec_apply (x : Fin m → ι → ℝ) (g : Fin m → ℝ) (j : ι) :
    vec x g j = lin (fun i => x i j) g := by
  simp [vec, lin, Finset.sum_apply]

omit [Nonempty ι] in
lemma abs_lin_le_norm (x : Fin m → ι → ℝ) (g : Fin m → ℝ) (j : ι) :
    |lin (fun i => x i j) g| ≤ ‖vec x g‖ := by
  rw [← vec_apply, ← Real.norm_eq_abs]; exact norm_le_pi_norm _ j

lemma exists_coord (v : ι → ℝ) : ∃ j, ‖v‖ = |v j| := by
  obtain ⟨j, hj⟩ := Finite.exists_max (fun j => |v j|)
  refine ⟨j, le_antisymm ?_ (norm_le_pi_norm v j)⟩
  exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 hj

lemma norm_four_le (x : Fin m → ι → ℝ) (g : Fin m → ℝ) :
    ‖vec x g‖ ^ 4 ≤ ∑ j, lin (fun i => x i j) g ^ 4 := by
  obtain ⟨j, hj⟩ := exists_coord (vec x g)
  rw [hj, vec_apply, Even.pow_abs (by decide)]
  exact Finset.single_le_sum (f := fun j => lin (fun i => x i j) g ^ 4)
    (fun j _ => by positivity) (Finset.mem_univ j)

lemma measurable_norm_vec {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : Fin m → X) :
    AEStronglyMeasurable (fun g => ‖vec x g‖) (stdGauss m) := by
  unfold vec
  exact (by fun_prop : Continuous fun g : Fin m → ℝ => ‖∑ i, g i • x i‖).aestronglyMeasurable

lemma integrable_norm_vec {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : Fin m → X) :
    Integrable (fun g => ‖vec x g‖) (stdGauss m) := by
  have h : Integrable (fun g : Fin m → ℝ => ∑ i, |g i| * ‖x i‖) (stdGauss m) :=
    integrable_finsetSum _ fun i _ =>
      (((memLp_eval i).integrable (by norm_num)).abs).mul_const _
  refine h.mono' (measurable_norm_vec x) (Filter.Eventually.of_forall fun g => ?_)
  rw [norm_norm]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]

/-- The average `E ‖∑ g i • x i‖`. -/
noncomputable def gaussAvg {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : Fin m → X) : ℝ :=
  ∫ g, ‖vec x g‖ ∂(stdGauss m)

lemma gaussAvg_nonneg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : Fin m → X) :
    0 ≤ gaussAvg x := integral_nonneg fun _ => norm_nonneg _

omit [Nonempty ι] in
/-- Every coordinate has standard deviation at most `E‖·‖ / κ₁`. -/
lemma len_coord_le (x : Fin m → ι → ℝ) (j : ι) : len (fun i => x i j) * κ₁ ≤ gaussAvg x := by
  rw [← integral_abs_lin]
  exact integral_mono (integrable_abs_lin _) (integrable_norm_vec x) fun g => abs_lin_le_norm x g j

lemma len_sub_le {c d : Fin m → ℝ} (h : ∀ i, |c i| ≤ |d i|) : len c ≤ len d :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => sq_le_sq.2 (h i))

/-- Main estimate: `∑ ‖x i‖²` against the Gaussian average, with a free cut-off `t`.
Here `r ^ 4` is the dimension. -/
lemma gauss_core (x : Fin m → ι → ℝ) (t r : ℝ) (ht : 0 < t) (hr : 0 < r)
    (hN : (Fintype.card ι : ℝ) = r ^ 4) :
    ∑ i, ‖x i‖ ^ 2 ≤ gaussAvg x ^ 2 *
      ((r ^ 4 * tail t + r ^ 3 * (1 + κ₄ / (8 * κ₁ ^ 4))) / (κ₁ * (t * tail t))) := by
  classical
  have hp := tail_pos t
  have hκ := κ₁_pos
  have hκ4 := κ₄_nonneg
  set e := gaussAvg x with he
  have he0 : 0 ≤ e := gaussAvg_nonneg x
  -- block decomposition by the largest coordinate
  choose J hJ using fun i => exists_coord (x i)
  let c : ι → Fin m → ℝ := fun j i => if J i = j then x i j else 0
  let d : ι → Fin m → ℝ := fun j i => if J i = j then 0 else x i j
  let b : ι → Fin m → ℝ := fun j i => x i j
  have hcd : ∀ j g, lin (b j) g = lin (c j) g + lin (d j) g := by
    intro j g
    simp only [lin, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [b, c, d]; split_ifs <;> ring
  have hdisj : ∀ j i, c j i = 0 ∨ d j i = 0 := by
    intro j i; simp only [c, d]; split_ifs <;> simp
  have hcc : ∀ j k, j ≠ k → ∀ i, c j i = 0 ∨ c k i = 0 := by
    intro j k hjk i
    by_cases h : J i = j
    · right; simp only [c]; rw [if_neg]; rw [h]; exact hjk
    · left; simp only [c]; rw [if_neg h]
  have hsum : ∑ i, ‖x i‖ ^ 2 = ∑ j, len (c j) ^ 2 := by
    simp only [len_sq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (J i)]
    · simp only [c, if_true]; rw [hJ i, sq_abs]
    · intro j _ hj; simp only [c]; rw [if_neg (Ne.symm hj)]; simp
    · simp
  have hlen : ∀ j, len (c j) * κ₁ ≤ e := by
    intro j
    refine le_trans (mul_le_mul_of_nonneg_right (len_sub_le fun i => ?_) hκ.le) (len_coord_le x j)
    simp only [c]; split_ifs <;> simp
  -- trivial case
  rcases he0.eq_or_lt with h0 | hepos
  · have : ∀ j, len (c j) = 0 := by
      intro j
      have h1 := hlen j
      rw [← h0] at h1
      nlinarith [len_nonneg (c j), mul_nonneg (len_nonneg (c j)) hκ.le]
    rw [hsum]; simp [this, ← h0]
  -- the counting variable
  let f : ι → (Fin m → ℝ) → ℝ := fun j g => ind (t * len (c j)) (lin (c j) g)
  let R : (Fin m → ℝ) → ℝ := fun g => ∑ j, f j g
  have hfint : ∀ j, Integrable (f j) (stdGauss m) := fun j =>
    integrable_bdd_lin (c j) _ (measurable_ind _) fun z => by
      rw [abs_of_nonneg (ind_nonneg _ _)]; exact ind_le_one _ _
  have hfmeas : ∀ j, Measurable (f j) := fun j => (measurable_ind _).comp (measurable_lin _)
  have hfL2 : ∀ j, MemLp (f j) 2 (stdGauss m) := fun j =>
    MemLp.of_bound (hfmeas j).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs, abs_of_nonneg (ind_nonneg _ _)]; exact ind_le_one _ _)
  have hRint : Integrable R (stdGauss m) := integrable_finsetSum _ fun j _ => hfint j
  have hR0 : ∀ g, 0 ≤ R g := fun g => Finset.sum_nonneg fun j _ => ind_nonneg _ _
  have hRN : ∀ g, R g ≤ r ^ 4 := by
    intro g
    rw [← hN]
    calc R g ≤ ∑ _j : ι, (1:ℝ) := Finset.sum_le_sum fun j _ => ind_le_one _ _
      _ = _ := by simp
  set a := ∫ g, R g ∂(stdGauss m) with ha
  have ha_le : a ≤ r ^ 4 * tail t := by
    rw [ha, integral_finsetSum _ fun j _ => hfint j, ← hN]
    calc _ ≤ ∑ _j : ι, tail t := Finset.sum_le_sum fun j _ => integral_ind_lin_le (c j) t
      _ = _ := by simp
  have hvar : ∫ g, (R g - a) ^ 2 ∂(stdGauss m) ≤ r ^ 4 := by
    have h1 : Var[R; stdGauss m] = ∫ g, (R g - a) ^ 2 ∂(stdGauss m) :=
      variance_eq_integral hRint.aemeasurable
    rw [← h1]
    have h2 : R = ∑ j, f j := by ext g; simp [R]
    rw [h2, IndepFun.variance_sum (fun j _ => hfL2 j) (fun j _ k _ hjk =>
      (indep_lin (c j) (c k) (hcc j k hjk)).comp (measurable_ind _) (measurable_ind _)), ← hN]
    calc _ ≤ ∑ _j : ι, (1:ℝ) := Finset.sum_le_sum fun j _ => by
            refine (variance_le_expectation_sq (hfmeas j).aestronglyMeasurable).trans ?_
            have : ∀ g, (f j ^ 2) g ≤ 1 := fun g => by
              have h3 := ind_nonneg (t * len (c j)) (lin (c j) g)
              have h4 := ind_le_one (t * len (c j)) (lin (c j) g)
              simp only [Pi.pow_apply, f]; nlinarith
            calc _ ≤ ∫ _g, (1:ℝ) ∂(stdGauss m) := integral_mono (hfL2 j).integrable_sq
                    (integrable_const 1) this
              _ = 1 := by simp
      _ = _ := by simp
  have hVint : Integrable (fun g => (R g - a) ^ 2) (stdGauss m) := by
    have : MemLp R 2 (stdGauss m) := by
      have h2 : R = ∑ j, f j := by ext g; simp [R]
      rw [h2]; exact memLp_finsetSum' _ fun j _ => hfL2 j
    exact (this.sub (memLp_const a)).integrable_sq
  -- lower bound for the pairing
  have hψint : ∀ j k, Integrable (fun g => cut (t * len (c j)) (lin (c j) g) * lin k g) (stdGauss m) := by
    intro j k
    refine (integrable_abs_lin k).mono' ((((measurable_cut _).comp (measurable_lin _)).mul
      (measurable_lin k)).aestronglyMeasurable) (Filter.Eventually.of_forall fun g => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ((abs_cut_le _ _).trans (ind_le_one _ _))
  have hlow : ∀ j, t * tail t * len (c j) ≤
      ∫ g, cut (t * len (c j)) (lin (c j) g) * lin (b j) g ∂(stdGauss m) := by
    intro j
    have h1 : ∫ g, cut (t * len (c j)) (lin (c j) g) * lin (b j) g ∂(stdGauss m) =
        ∫ g, cut (t * len (c j)) (lin (c j) g) * lin (c j) g ∂(stdGauss m) := by
      simp only [hcd j, mul_add]
      rw [integral_add (hψint j (c j)) (hψint j (d j)),
        integral_cross (c j) (d j) (hdisj j) _ (measurable_cut _), add_zero]
    rw [h1]
    calc t * tail t * len (c j) = ∫ g, t * len (c j) * f j g ∂(stdGauss m) := by
          rw [integral_const_mul]
          rcases (len_nonneg (c j)).eq_or_lt with h | h
          · rw [← h]; simp
          · rw [integral_ind_lin (c j) t h]; ring
      _ ≤ _ := integral_mono ((hfint j).const_mul _) (hψint j (c j)) fun g => ind_mul_ge _ _
  -- upper bound for the pairing
  have hup : ∀ g, ∑ j, cut (t * len (c j)) (lin (c j) g) * lin (b j) g ≤ ‖vec x g‖ * R g := by
    intro g
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc _ ≤ |cut (t * len (c j)) (lin (c j) g) * lin (b j) g| := le_abs_self _
      _ = |cut (t * len (c j)) (lin (c j) g)| * |lin (b j) g| := abs_mul _ _
      _ ≤ f j g * ‖vec x g‖ := mul_le_mul (abs_cut_le _ _) (abs_lin_le_norm x g j) (abs_nonneg _)
          (ind_nonneg _ _)
      _ = _ := mul_comm _ _
  -- pointwise arithmetic-geometric mean
  have hpt : ∀ g, ‖vec x g‖ * R g ≤ a * ‖vec x g‖ + (r ^ 3 * e / 2 +
      1 / (8 * r * e ^ 3) * ∑ j, lin (b j) g ^ 4) + e / (2 * r) * (R g - a) ^ 2 := by
    intro g
    have h4 := norm_four_le x g
    set M := ‖vec x g‖
    set V := R g - a with hV
    have hM : M * R g = a * M + M * V := by rw [hV]; ring
    have h5 : 1 / (8 * r * e ^ 3) * M ^ 4 ≤ 1 / (8 * r * e ^ 3) * ∑ j, lin (b j) g ^ 4 :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have h6 : M * V ≤ r / (2 * e) * M ^ 2 + e / (2 * r) * V ^ 2 := by
      have : r / (2 * e) * M ^ 2 + e / (2 * r) * V ^ 2 - M * V = (r * M - e * V) ^ 2 / (2 * e * r) := by
        field_simp; ring
      have h7 : 0 ≤ (r * M - e * V) ^ 2 / (2 * e * r) := by positivity
      linarith
    have h8 : r / (2 * e) * M ^ 2 ≤ r ^ 3 * e / 2 + 1 / (8 * r * e ^ 3) * M ^ 4 := by
      have : r ^ 3 * e / 2 + 1 / (8 * r * e ^ 3) * M ^ 4 - r / (2 * e) * M ^ 2 =
          (2 * r ^ 2 * e ^ 2 - M ^ 2) ^ 2 / (8 * r * e ^ 3) := by
        field_simp; ring
      have h7 : 0 ≤ (2 * r ^ 2 * e ^ 2 - M ^ 2) ^ 2 / (8 * r * e ^ 3) := by positivity
      linarith
    rw [hM]; linarith
  have hb4 : Integrable (fun g => ∑ j, lin (b j) g ^ 4) (stdGauss m) :=
    integrable_finsetSum _ fun j _ => integrable_four_lin (b j)
  have hb4le : ∫ g, ∑ j, lin (b j) g ^ 4 ∂(stdGauss m) ≤ r ^ 4 * ((e / κ₁) ^ 4 * κ₄) := by
    rw [integral_finsetSum _ fun j _ => integrable_four_lin (b j), ← hN]
    calc _ ≤ ∑ _j : ι, (e / κ₁) ^ 4 * κ₄ := Finset.sum_le_sum fun j _ => by
            rw [integral_four_lin]
            refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (len_nonneg _) ?_ 4) hκ4
            rw [le_div_iff₀ hκ]; exact len_coord_le x j
      _ = _ := by simp
  have hI1 : Integrable (fun g => a * ‖vec x g‖) (stdGauss m) := (integrable_norm_vec x).const_mul a
  have hI2 : Integrable (fun g => r ^ 3 * e / 2 + 1 / (8 * r * e ^ 3) * ∑ j, lin (b j) g ^ 4)
      (stdGauss m) := (integrable_const _).add (hb4.const_mul _)
  have hI12 : Integrable (fun g => a * ‖vec x g‖ + (r ^ 3 * e / 2 +
      1 / (8 * r * e ^ 3) * ∑ j, lin (b j) g ^ 4)) (stdGauss m) := hI1.add hI2
  have hI3 : Integrable (fun g => e / (2 * r) * (R g - a) ^ 2) (stdGauss m) := hVint.const_mul _
  have hmain : ∑ j, t * tail t * len (c j) ≤
      e * (r ^ 4 * tail t + r ^ 3 * (1 + κ₄ / (8 * κ₁ ^ 4))) := by
    calc ∑ j, t * tail t * len (c j)
        ≤ ∑ j, ∫ g, cut (t * len (c j)) (lin (c j) g) * lin (b j) g ∂(stdGauss m) :=
          Finset.sum_le_sum fun j _ => hlow j
      _ = ∫ g, ∑ j, cut (t * len (c j)) (lin (c j) g) * lin (b j) g ∂(stdGauss m) :=
          (integral_finsetSum _ fun j _ => hψint j (b j)).symm
      _ ≤ ∫ g, (a * ‖vec x g‖ + (r ^ 3 * e / 2 + 1 / (8 * r * e ^ 3) * ∑ j, lin (b j) g ^ 4) +
            e / (2 * r) * (R g - a) ^ 2) ∂(stdGauss m) :=
          integral_mono (integrable_finsetSum _ fun j _ => hψint j (b j)) (hI12.add hI3)
            fun g => (hup g).trans (hpt g)
      _ = a * e + (r ^ 3 * e / 2 + 1 / (8 * r * e ^ 3) *
            ∫ g, ∑ j, lin (b j) g ^ 4 ∂(stdGauss m)) +
            e / (2 * r) * ∫ g, (R g - a) ^ 2 ∂(stdGauss m) := by
          rw [integral_add hI12 hI3, integral_add hI1 hI2, integral_const_mul,
            integral_add (integrable_const _) (hb4.const_mul _), integral_const_mul,
            integral_const_mul]
          simp [he, gaussAvg]
      _ ≤ (r ^ 4 * tail t) * e + (r ^ 3 * e / 2 + 1 / (8 * r * e ^ 3) *
            (r ^ 4 * ((e / κ₁) ^ 4 * κ₄))) + e / (2 * r) * r ^ 4 := by
          gcongr
      _ = _ := by field_simp; ring
  -- conclusion
  have hS : ∑ j, len (c j) ^ 2 ≤ e / κ₁ * ∑ j, len (c j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : len (c j) ≤ e / κ₁ := by rw [le_div_iff₀ hκ]; exact hlen j
    nlinarith [len_nonneg (c j)]
  rw [← Finset.mul_sum] at hmain
  have htp : 0 < t * tail t := mul_pos ht hp
  have h1 : ∑ j, len (c j) ≤
      e * (r ^ 4 * tail t + r ^ 3 * (1 + κ₄ / (8 * κ₁ ^ 4))) / (t * tail t) := by
    rw [le_div_iff₀ htp]; linarith
  rw [hsum]
  refine hS.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_))
  field_simp

end core

/-! ### Averages and maxima over signs -/

section signs
variable {m : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The real numbers `±1` attached to a choice of signs. -/
def sgn (ε : Fin m → ℤˣ) (i : Fin m) : ℝ := ((ε i : ℤ) : ℝ)

/-- The average `E ‖∑ ε i • x i‖` over all `2 ^ m` choices of signs. -/
noncomputable def signAvg (x : Fin m → X) : ℝ :=
  (∑ ε : Fin m → ℤˣ, ‖∑ i, sgn ε i • x i‖) / 2 ^ m

/-- The maximum of `‖∑ η i • x i‖` over all choices of signs. -/
noncomputable def signMax (x : Fin m → X) : ℝ := ⨆ η : Fin m → ℤˣ, ‖∑ i, sgn η i • x i‖

lemma signAvg_nonneg (x : Fin m → X) : 0 ≤ signAvg x := by unfold signAvg; positivity

lemma le_signMax (x : Fin m → X) (η : Fin m → ℤˣ) : ‖∑ i, sgn η i • x i‖ ≤ signMax x :=
  le_ciSup (f := fun η : Fin m → ℤˣ => ‖∑ i, sgn η i • x i‖) (Set.finite_range _).bddAbove η

lemma signMax_nonneg (x : Fin m → X) : 0 ≤ signMax x := (norm_nonneg _).trans (le_signMax x 1)

lemma card_signs : (Fintype.card (Fin m → ℤˣ) : ℝ) = 2 ^ m := by simp

/-- A linear functional of norm at most one: absolute values sum to at most `signMax`. -/
lemma sum_abs_le_signMax (x : Fin m → X) (φ : X →ₗ[ℝ] ℝ) (hφ : ∀ v, |φ v| ≤ ‖v‖) :
    ∑ i, |φ (x i)| ≤ signMax x := by
  let η : Fin m → ℤˣ := fun i => if 0 ≤ φ (x i) then 1 else -1
  have h : φ (∑ i, sgn η i • x i) = ∑ i, |φ (x i)| := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    simp only [sgn, η]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (not_le.1 h)]
  rw [← h]
  exact (le_abs_self _).trans ((hφ _).trans (le_signMax x η))

lemma sum_exp_signs (c : Fin m → ℝ) (l : ℝ) :
    ∑ ε : Fin m → ℤˣ, Real.exp (l * ∑ i, sgn ε i * c i) = ∏ i, (2 * Real.cosh (l * c i)) := by
  have h1 : ∀ ε : Fin m → ℤˣ, Real.exp (l * ∑ i, sgn ε i * c i) =
      ∏ i, Real.exp (l * (((ε i : ℤˣ) : ℤ) : ℝ) * c i) := by
    intro ε
    rw [← Real.exp_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp only [sgn]; ring
  have h2 : ∀ i, 2 * Real.cosh (l * c i) = ∑ u : ℤˣ, Real.exp (l * ((u : ℤ) : ℝ) * c i) := by
    intro i
    rw [show (Finset.univ : Finset ℤˣ) = {1, -1} by decide, Finset.sum_pair (by decide), Real.cosh_eq]
    simp; ring
  simp only [h1, h2]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

end signs

/-- For a matrix with entries `±1` and `r ^ 4` rows and columns, the largest row sum with random
signs is at most `4 r ^ 3` on average. -/
lemma avg_max_rows {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ} (w : ι → Fin n → ℝ) (r : ℝ)
    (hr : 1 ≤ r) (h1 : (Fintype.card ι : ℝ) = r ^ 4) (h2 : (n : ℝ) = r ^ 4)
    (hw : ∀ a i, w a i ^ 2 = 1) :
    (∑ ε : Fin n → ℤˣ, ‖fun a => ∑ i, sgn ε i * w a i‖) / 2 ^ n ≤ 4 * r ^ 3 := by
  have hr0 : 0 < r := by linarith
  set l : ℝ := 1 / r ^ 2 with hl
  have hl0 : 0 < l := by positivity
  have hpt : ∀ ε : Fin n → ℤˣ, l * ‖fun a => ∑ i, sgn ε i * w a i‖ ≤ 4 * r - 1 +
      Real.exp (-(4 * r)) * ∑ a, (Real.exp (l * ∑ i, sgn ε i * w a i) +
        Real.exp (-l * ∑ i, sgn ε i * w a i)) := by
    intro ε
    obtain ⟨a, ha⟩ := exists_coord (fun a => ∑ i, sgn ε i * w a i)
    rw [ha]
    set s := ∑ i, sgn ε i * w a i with hs
    have h3 : l * |s| ≤ 4 * r - 1 + Real.exp (-(4 * r)) * Real.exp (l * |s|) := by
      rw [← Real.exp_add]
      have := Real.add_one_le_exp (-(4 * r) + l * |s|)
      linarith
    have h4 : Real.exp (l * |s|) ≤ Real.exp (l * s) + Real.exp (-l * s) := by
      rcases abs_cases s with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · linarith [Real.exp_pos (-l * s)]
      · rw [show l * -s = -l * s by ring]; linarith [Real.exp_pos (l * s)]
    have h5 : Real.exp (l * s) + Real.exp (-l * s) ≤ ∑ a, (Real.exp (l * ∑ i, sgn ε i * w a i) +
        Real.exp (-l * ∑ i, sgn ε i * w a i)) :=
      Finset.single_le_sum (f := fun a => Real.exp (l * ∑ i, sgn ε i * w a i) +
        Real.exp (-l * ∑ i, sgn ε i * w a i)) (fun a _ => by positivity) (Finset.mem_univ a)
    have h6 := mul_le_mul_of_nonneg_left (h4.trans h5) (Real.exp_pos (-(4 * r))).le
    linarith
  have hprod : ∀ (a : ι) (l' : ℝ), l' ^ 2 = l ^ 2 →
      ∑ ε : Fin n → ℤˣ, Real.exp (l' * ∑ i, sgn ε i * w a i) ≤ 2 ^ n * Real.exp (1 / 2) := by
    intro a l' hl'
    rw [sum_exp_signs, Finset.prod_mul_distrib]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∏ i, Real.cosh (l' * w a i) ≤ ∏ _i : Fin n, Real.exp (l ^ 2 / 2) :=
          Finset.prod_le_prod₀ (fun i _ => (Real.cosh_pos _).le) fun i _ => by
            refine (Real.cosh_le_exp_half_sq _).trans (le_of_eq ?_)
            rw [mul_pow, hw, hl', mul_one]
      _ = Real.exp (1 / 2) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul, h2, hl]
          congr 1; field_simp
  have hexp : r ^ 4 * (2 * Real.exp (1 / 2)) ≤ Real.exp (4 * r) := by
    have h3 : 2 * r ≤ Real.exp r := by
      have h4 := Real.add_one_le_exp (r - 1)
      have h5 : Real.exp r = Real.exp (r - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
      have h6 := Real.add_one_le_exp (1 : ℝ)
      rw [h5]; nlinarith
    have h4 : (2 * r) ^ 4 ≤ Real.exp (4 * r) := by
      rw [show 4 * r = ((4 : ℕ) : ℝ) * r by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) h3 4
    have h5 : Real.exp (1 / 2) ≤ 3 := by
      have h6 : Real.exp (1 / 2) ≤ Real.exp 1 := Real.exp_le_exp.2 (by norm_num)
      linarith [Real.exp_one_lt_d9]
    have : 0 < r ^ 4 := by positivity
    nlinarith
  have hsum : l * ∑ ε : Fin n → ℤˣ, ‖fun a => ∑ i, sgn ε i * w a i‖ ≤ 2 ^ n * (4 * r) := by
    calc l * ∑ ε : Fin n → ℤˣ, ‖fun a => ∑ i, sgn ε i * w a i‖
        ≤ ∑ ε : Fin n → ℤˣ, (4 * r - 1 + Real.exp (-(4 * r)) * ∑ a,
          (Real.exp (l * ∑ i, sgn ε i * w a i) + Real.exp (-l * ∑ i, sgn ε i * w a i))) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun ε _ => hpt ε
      _ = 2 ^ n * (4 * r - 1) + Real.exp (-(4 * r)) * ∑ a,
          (∑ ε : Fin n → ℤˣ, Real.exp (l * ∑ i, sgn ε i * w a i) +
            ∑ ε : Fin n → ℤˣ, Real.exp (-l * ∑ i, sgn ε i * w a i)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            card_signs]
      _ ≤ 2 ^ n * (4 * r - 1) + Real.exp (-(4 * r)) * ∑ _a : ι,
          (2 ^ n * Real.exp (1 / 2) + 2 ^ n * Real.exp (1 / 2)) := by
          gcongr with a
          · exact hprod a l rfl
          · exact hprod a (-l) (by ring)
      _ = 2 ^ n * (4 * r - 1) + 2 ^ n * (Real.exp (-(4 * r)) * (r ^ 4 * (2 * Real.exp (1 / 2)))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h1]; ring
      _ ≤ 2 ^ n * (4 * r - 1) + 2 ^ n * (Real.exp (-(4 * r)) * Real.exp (4 * r)) := by
          gcongr
      _ = 2 ^ n * (4 * r) := by rw [← Real.exp_add]; simp; ring
  rw [div_le_iff₀ (by positivity)]
  have h3 : l * r ^ 2 = 1 := by rw [hl]; field_simp
  calc _ = (l * ∑ ε : Fin n → ℤˣ, ‖fun a => ∑ i, sgn ε i * w a i‖) * r ^ 2 := by
        rw [mul_right_comm, h3, one_mul]
    _ ≤ (2 ^ n * (4 * r)) * r ^ 2 := by gcongr
    _ = _ := by ring

/-! ### The Walsh matrix -/

/-- Sylvester's matrix with entries `±1`, indexed by the vertices of a cube. -/
def walsh {K : ℕ} (a b : Fin K → Bool) : ℝ := ∏ j, if a j && b j then (-1 : ℝ) else 1

lemma walsh_sq {K : ℕ} (a b : Fin K → Bool) : walsh a b ^ 2 = 1 := by
  unfold walsh
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun j _ => ?_
  split_ifs <;> norm_num

lemma walsh_abs {K : ℕ} (a b : Fin K → Bool) : |walsh a b| = 1 := by
  rcases sq_eq_one_iff.1 (walsh_sq a b) with h | h <;> simp [h]

lemma walsh_orth {K : ℕ} (a b : Fin K → Bool) :
    ∑ c, walsh c a * walsh c b = if a = b then (2 : ℝ) ^ K else 0 := by
  have h1 : ∀ c, walsh c a * walsh c b =
      ∏ j, ((if c j && a j then (-1 : ℝ) else 1) * (if c j && b j then (-1 : ℝ) else 1)) := by
    intro c; unfold walsh; rw [Finset.prod_mul_distrib]
  simp only [h1]
  have h2 := Finset.prod_univ_sum (fun _ : Fin K => (Finset.univ : Finset Bool))
    (fun j (u : Bool) => (if u && a j then (-1 : ℝ) else 1) * (if u && b j then (-1 : ℝ) else 1))
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  have h3 : ∀ j, ∑ u : Bool, (if u && a j then (-1 : ℝ) else 1) * (if u && b j then (-1 : ℝ) else 1) =
      if a j = b j then 2 else 0 := by
    intro j
    cases a j <;> cases b j <;> norm_num [Fintype.sum_bool]
  simp only [h3]
  split_ifs with h
  · subst h; simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-! ### Cotype constants and summing norm of an operator -/

section constants
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- `(∑ ‖U (x i)‖ ^ q) ^ (1 / q)` -/
noncomputable def imageNorm (q : ℝ) (U : X →L[ℝ] Y) {m : ℕ} (x : Fin m → X) : ℝ :=
  (∑ i, ‖U (x i)‖ ^ q) ^ (1 / q)

/-- `A` is admissible in the Gaussian cotype-`q` inequality for `U`. -/
def IsGaussCotype (q : ℝ) (U : X →L[ℝ] Y) (A : ℝ≥0) : Prop :=
  ∀ (m : ℕ) (x : Fin m → X), imageNorm q U x ≤ A * gaussAvg x

/-- `A` is admissible in the Rademacher cotype-`q` inequality for `U`. -/
def IsSignCotype (q : ℝ) (U : X →L[ℝ] Y) (A : ℝ≥0) : Prop :=
  ∀ (m : ℕ) (x : Fin m → X), imageNorm q U x ≤ A * signAvg x

/-- `A` is admissible in the `(q,1)`-summing inequality for `U`. -/
def IsSumming (q : ℝ) (U : X →L[ℝ] Y) (A : ℝ≥0) : Prop :=
  ∀ (m : ℕ) (x : Fin m → X), imageNorm q U x ≤ A * signMax x

/-- The Gaussian cotype-`q` constant `C_q^g(U)` (infinite if no constant is admissible). -/
noncomputable def gaussCotype (q : ℝ) (U : X →L[ℝ] Y) : ℝ≥0∞ :=
  ⨅ (A : ℝ≥0) (_ : IsGaussCotype q U A), (A : ℝ≥0∞)

/-- The Rademacher cotype-`q` constant `C_q^r(U)` (infinite if no constant is admissible). -/
noncomputable def signCotype (q : ℝ) (U : X →L[ℝ] Y) : ℝ≥0∞ :=
  ⨅ (A : ℝ≥0) (_ : IsSignCotype q U A), (A : ℝ≥0∞)

/-- The `(q,1)`-summing norm `‖U‖_{q,1}` (infinite if no constant is admissible). -/
noncomputable def summingNorm (q : ℝ) (U : X →L[ℝ] Y) : ℝ≥0∞ :=
  ⨅ (A : ℝ≥0) (_ : IsSumming q U A), (A : ℝ≥0∞)

end constants

/-! ### The counterexample -/

/-- Vertices of the `K`-dimensional cube. -/
abbrev Cube (K : ℕ) := Fin K → Bool

/-- `v ↦ τ⁻¹ W v` for the Walsh matrix `W`. -/
noncomputable def T (K : ℕ) (τ : ℝ) : (Cube K → ℝ) →ₗ[ℝ] (Cube K → ℝ) where
  toFun v := fun a => τ⁻¹ * ∑ b, walsh a b * v b
  map_add' u v := by
    ext a; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring

/-- The space `X`: vectors `v` with the norm `max (‖v‖_∞, ‖W v‖_∞ / τ)`, realised as the graph of
`v ↦ τ⁻¹ W v` inside `ℓ_∞ × ℓ_∞` with the maximum norm. -/
noncomputable abbrev Sp (K : ℕ) (τ : ℝ) : Submodule ℝ ((Cube K → ℝ) × (Cube K → ℝ)) := LinearMap.graph (T K τ)

/-- The operator `U : X → ℓ_∞`, `v ↦ v`. -/
noncomputable def Un (K : ℕ) (τ : ℝ) : Sp K τ →L[ℝ] (Cube K → ℝ) :=
  (ContinuousLinearMap.fst ℝ (Cube K → ℝ) (Cube K → ℝ)).comp (Sp K τ).subtypeL

section example_
variable {K : ℕ} {τ : ℝ}

lemma Un_apply (p : Sp K τ) : Un K τ p = p.1.1 := rfl

lemma norm_Un_le (p : Sp K τ) : ‖Un K τ p‖ ≤ ‖p‖ := norm_fst_le p.1

lemma recon (hτ : τ ≠ 0) (v : Cube K → ℝ) (b : Cube K) :
    v b = τ / 2 ^ K * ∑ a, walsh a b * T K τ v a := by
  have h1 : ∀ a, walsh a b * T K τ v a = τ⁻¹ * ∑ c, (walsh a b * walsh a c) * v c := by
    intro a
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  simp only [h1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [← Finset.sum_mul, walsh_orth]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  field_simp

lemma norm_Un_le_sum (hτ : 0 < τ) (p : Sp K τ) : ‖Un K τ p‖ ≤ τ / 2 ^ K * ∑ a, |p.1.2 a| := by
  rw [Un_apply]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_
  have hp : p.1.2 = T K τ p.1.1 := (LinearMap.mem_graph_iff _ _).1 p.2
  rw [recon hτ.ne' p.1.1 b, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ τ / 2 ^ K)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun a _ => ?_)) (by positivity)
  rw [abs_mul, walsh_abs, one_mul, hp]

/-- Upper bound for the summing norm. -/
lemma summing_bound (hτ : 0 < τ) (q : ℝ) (hq : 2 ≤ q) :
    IsSumming q (Un K τ) (Real.toNNReal (τ ^ (1 / q))) := by
  intro m x
  rw [Real.coe_toNNReal _ (by positivity)]
  set D := signMax x with hD
  have hD0 : 0 ≤ D := signMax_nonneg x
  have h2 : ∀ a, ∑ i, |(x i).1.2 a| ≤ D := fun a =>
    sum_abs_le_signMax x (((LinearMap.proj a).comp (LinearMap.snd ℝ (Cube K → ℝ) (Cube K → ℝ))).comp
      (Sp K τ).subtype) fun v => (norm_le_pi_norm v.1.2 a).trans (norm_snd_le v.1)
  have h1 : ∀ i, ‖Un K τ (x i)‖ ≤ D := by
    intro i
    obtain ⟨b, hb⟩ := exists_coord (Un K τ (x i))
    rw [hb]
    have h3 := sum_abs_le_signMax x (((LinearMap.proj b).comp
      (LinearMap.fst ℝ (Cube K → ℝ) (Cube K → ℝ))).comp (Sp K τ).subtype) fun v =>
        (norm_le_pi_norm v.1.1 b).trans (norm_fst_le v.1)
    exact (Finset.single_le_sum (f := fun i => |(x i).1.1 b|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)).trans h3
  have h4 : ∑ i, ‖Un K τ (x i)‖ ≤ τ * D := by
    calc ∑ i, ‖Un K τ (x i)‖ ≤ ∑ i, τ / 2 ^ K * ∑ a, |(x i).1.2 a| :=
          Finset.sum_le_sum fun i _ => norm_Un_le_sum hτ (x i)
      _ = τ / 2 ^ K * ∑ a, ∑ i, |(x i).1.2 a| := by rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ τ / 2 ^ K * ∑ _a : Cube K, D := by gcongr with a; exact h2 a
      _ = τ * D := by simp; field_simp
  have h5 : ∑ i, ‖Un K τ (x i)‖ ^ q ≤ τ * D ^ q := by
    have e1 : ∀ y : ℝ, 0 ≤ y → y ^ q = y ^ (q - 1) * y := by
      intro y hy
      have := Real.rpow_add_one' hy (y := q - 1) (by linarith)
      rwa [sub_add_cancel] at this
    calc ∑ i, ‖Un K τ (x i)‖ ^ q ≤ ∑ i, D ^ (q - 1) * ‖Un K τ (x i)‖ :=
          Finset.sum_le_sum fun i _ => by
            rw [e1 _ (norm_nonneg _)]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (norm_nonneg _) (h1 i) (by linarith)) (norm_nonneg _)
      _ = D ^ (q - 1) * ∑ i, ‖Un K τ (x i)‖ := by rw [Finset.mul_sum]
      _ ≤ D ^ (q - 1) * (τ * D) := by gcongr
      _ = τ * D ^ q := by rw [e1 D hD0]; ring
  have hq0 : q ≠ 0 := by linarith
  calc imageNorm q (Un K τ) x ≤ (τ * D ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => by positivity) h5 (by positivity)
    _ = τ ^ (1 / q) * D := by
        rw [Real.mul_rpow hτ.le (by positivity), ← Real.rpow_mul hD0, mul_one_div_cancel hq0,
          Real.rpow_one]

/-- Upper bound for the Gaussian cotype constant, with a free cut-off `t`. -/
lemma gauss_bound (q : ℝ) (hq : 2 ≤ q) (t r : ℝ) (ht : 0 < t) (hr : 0 < r)
    (hN : (2 : ℝ) ^ K = r ^ 4) :
    IsGaussCotype q (Un K τ) (Real.toNNReal (((1 / κ₁) ^ (q - 2) *
      ((r ^ 4 * tail t + r ^ 3 * (1 + κ₄ / (8 * κ₁ ^ 4))) / (κ₁ * (t * tail t)))) ^ (1 / q))) := by
  intro m x
  have hκ := κ₁_pos
  have hκ4 := κ₄_nonneg
  have hp := tail_pos t
  rw [Real.coe_toNNReal _ (by positivity)]
  set Φ := (r ^ 4 * tail t + r ^ 3 * (1 + κ₄ / (8 * κ₁ ^ 4))) / (κ₁ * (t * tail t)) with hΦ
  have hΦ0 : 0 ≤ Φ := by positivity
  let u : Fin m → Cube K → ℝ := fun i => (x i).1.1
  set e := gaussAvg u with he
  have he0 : 0 ≤ e := gaussAvg_nonneg u
  have hle : e ≤ gaussAvg x := by
    refine integral_mono (integrable_norm_vec u) (integrable_norm_vec x) fun g => ?_
    have h : vec u g = Un K τ (vec x g) := by
      simp only [vec, map_sum, map_smul]; rfl
    simp only [h]; exact norm_Un_le _
  have h1 := gauss_core u t r ht hr (by simp [hN])
  have h2 : ∀ i, ‖u i‖ ≤ e / κ₁ := by
    intro i
    obtain ⟨b, hb⟩ := exists_coord (u i)
    rw [hb, le_div_iff₀ hκ]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hκ.le) (len_coord_le u b)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => u i b ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i))
  have e1 : ∀ y : ℝ, 0 ≤ y → y ^ q = y ^ (q - 2) * y ^ 2 := by
    intro y hy
    have := Real.rpow_add_natCast' hy (y := q - 2) (n := 2) (by push_cast; linarith)
    rw [← this]; congr 1; push_cast; ring
  have h3 : ∑ i, ‖Un K τ (x i)‖ ^ q ≤ ((1 / κ₁) ^ (q - 2) * Φ) * e ^ q := by
    calc ∑ i, ‖Un K τ (x i)‖ ^ q ≤ ∑ i, (e / κ₁) ^ (q - 2) * ‖u i‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            rw [e1 _ (norm_nonneg _)]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (norm_nonneg _) (h2 i) (by linarith)) (by positivity)
      _ = (e / κ₁) ^ (q - 2) * ∑ i, ‖u i‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ (e / κ₁) ^ (q - 2) * (e ^ 2 * Φ) := by gcongr
      _ = _ := by
          rw [e1 e he0, div_eq_mul_one_div e κ₁, Real.mul_rpow he0 (by positivity)]; ring
  have hq0 : q ≠ 0 := by linarith
  calc imageNorm q (Un K τ) x ≤ (((1 / κ₁) ^ (q - 2) * Φ) * e ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => by positivity) h3 (by positivity)
    _ = ((1 / κ₁) ^ (q - 2) * Φ) ^ (1 / q) * e := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul he0,
          mul_one_div_cancel hq0, Real.rpow_one]
    _ ≤ _ := by gcongr

lemma norm_unit {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι) :
    ‖(Pi.single b 1 : ι → ℝ)‖ = 1 := by
  have h := Pi.norm_single (G := fun _ : ι => ℝ) (i := b) (1 : ℝ)
  rw [h, norm_one]

/-- Lower bound for the Rademacher cotype constant, from the unit vectors. -/
lemma sign_bound (q : ℝ) (r : ℝ) (hr : 1 ≤ r) (hN : (2 : ℝ) ^ K = r ^ 4)
    (hτ : τ = 4 * r ^ 3) (A : ℝ≥0) (hA : IsSignCotype q (Un K τ) A) :
    (r ^ 4) ^ (1 / q) ≤ 2 * A := by
  classical
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  let n := Fintype.card (Cube K)
  let e : Fin n ≃ Cube K := (Fintype.equivFin (Cube K)).symm
  have hn : (n : ℝ) = r ^ 4 := by rw [← hN]; simp [n]
  let x : Fin n → Sp K τ := fun i =>
    ⟨(Pi.single (e i) 1, T K τ (Pi.single (e i) 1)), (LinearMap.mem_graph_iff _ _).2 rfl⟩
  have hT : ∀ i a, T K τ (Pi.single (e i) 1) a = τ⁻¹ * walsh a (e i) := by
    intro i a
    simp [T, Pi.single_apply]
  have h1 : imageNorm q (Un K τ) x = (r ^ 4) ^ (1 / q) := by
    have : ∀ i, ‖Un K τ (x i)‖ = 1 := by
      intro i
      rw [Un_apply]
      exact norm_unit (e i)
    simp only [imageNorm, this, Real.one_rpow]
    simp [hn]
  have h2 : signAvg x ≤ 2 := by
    have h3 := avg_max_rows (fun a i => walsh a (e i)) r hr (by simp [hN]) hn
      (fun a i => walsh_sq _ _)
    have h4 : ∀ ε : Fin n → ℤˣ, ‖∑ i, sgn ε i • x i‖ ≤
        1 + τ⁻¹ * ‖fun a => ∑ i, sgn ε i * walsh a (e i)‖ := by
      intro ε
      have hc1 : (∑ i, sgn ε i • x i).1.1 = fun b => sgn ε (e.symm b) := by
        ext b
        have : (∑ i, sgn ε i • x i).1.1 b = ∑ i, sgn ε i * (Pi.single (e i) 1 : Cube K → ℝ) b := by
          simp [x, Prod.fst_sum, Finset.sum_apply]
        rw [this, Finset.sum_eq_single (e.symm b)]
        · simp
        · intro i _ hi
          rw [Pi.single_apply, if_neg, mul_zero]
          intro h; exact hi (by rw [h]; simp)
        · simp
      have hc2 : (∑ i, sgn ε i • x i).1.2 = fun a => τ⁻¹ * ∑ i, sgn ε i * walsh a (e i) := by
        ext a
        have : (∑ i, sgn ε i • x i).1.2 a = ∑ i, sgn ε i * T K τ (Pi.single (e i) 1) a := by
          simp [x, Prod.snd_sum, Finset.sum_apply]
        rw [this, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hT]; ring
      have hs : ‖∑ i, sgn ε i • x i‖ =
          max ‖(∑ i, sgn ε i • x i).1.1‖ ‖(∑ i, sgn ε i • x i).1.2‖ := rfl
      rw [hs, hc1, hc2]
      refine max_le ?_ ?_
      · refine le_trans ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun b => ?_)
          (le_add_of_nonneg_right (by positivity))
        rcases Int.units_eq_one_or (ε (e.symm b)) with h | h <;> simp [sgn, h]
      · refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
        rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ τ⁻¹)]
        exact mul_le_mul_of_nonneg_left
          (norm_le_pi_norm (fun a => ∑ i, sgn ε i * walsh a (e i)) a) (by positivity)
    have h5 : ∑ ε : Fin n → ℤˣ, ‖∑ i, sgn ε i • x i‖ ≤
        2 ^ n + τ⁻¹ * ∑ ε : Fin n → ℤˣ, ‖fun a => ∑ i, sgn ε i * walsh a (e i)‖ := by
      refine (Finset.sum_le_sum fun ε _ => h4 ε).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, card_signs, mul_one]
    have h6 : (0:ℝ) < 2 ^ n := by positivity
    rw [div_le_iff₀ h6] at h3
    unfold signAvg
    rw [div_le_iff₀ h6]
    refine h5.trans ?_
    have h7 : τ⁻¹ * ∑ ε : Fin n → ℤˣ, ‖fun a => ∑ i, sgn ε i * walsh a (e i)‖ ≤
        τ⁻¹ * (4 * r ^ 3 * 2 ^ n) := mul_le_mul_of_nonneg_left h3 (by positivity)
    have h8 : τ⁻¹ * (4 * r ^ 3 * 2 ^ n) = 2 ^ n := by
      rw [← hτ, ← mul_assoc, inv_mul_cancel₀ hτ0.ne', one_mul]
    linarith
  have h3 := hA n x
  rw [h1] at h3
  calc _ ≤ A * signAvg x := h3
    _ ≤ A * 2 := by gcongr
    _ = 2 * A := mul_comm _ _

end example_

/-- Quantitative core: for each `q ≥ 2` and each `L` there is an operator between
finite-dimensional spaces with admissible Gaussian and summing constants `B`, `C` such that every
admissible Rademacher constant exceeds `L * max B C`. -/
theorem exists_operator (q : ℝ) (hq : 2 ≤ q) (L : ℝ≥0) :
    ∃ (K : ℕ) (τ : ℝ) (B C : ℝ≥0), IsGaussCotype q (Un K τ) B ∧ IsSumming q (Un K τ) C ∧
      ∃ δ : ℝ≥0, L * max B C < δ ∧ ∀ A, IsSignCotype q (Un K τ) A → δ ≤ A := by
  have hκ := κ₁_pos
  have hκ4 := κ₄_nonneg
  have hq0 : 0 < q := by linarith
  set Q : ℝ := (2 * (L : ℝ) + 1) ^ q with hQ
  have hL : (0 : ℝ) ≤ L := L.2
  have hQ0 : 0 < Q := by positivity
  set k : ℝ := (1 / κ₁) ^ (q - 2) with hk
  have hk0 : 0 < k := by positivity
  set t : ℝ := 2 * Q * k / κ₁ with ht
  have ht0 : 0 < t := by positivity
  have hp := tail_pos t
  set C₂ : ℝ := 1 + κ₄ / (8 * κ₁ ^ 4) with hC₂
  have hC₂0 : 0 < C₂ := by positivity
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt (max (C₂ / tail t) (4 * Q)) (one_lt_two : (1:ℝ) < 2)
  set r : ℝ := 2 ^ s with hr
  have hr1 : 1 ≤ r := one_le_pow₀ one_le_two
  have hr0 : 0 < r := by linarith
  have hrC : C₂ ≤ r * tail t := by
    have := (le_max_left _ _).trans hs.le
    rwa [div_le_iff₀ hp] at this
  have hrQ : 4 * Q ≤ r := (le_max_right _ _).trans hs.le
  have hN : (2 : ℝ) ^ (4 * s) = r ^ 4 := by rw [hr, ← pow_mul, mul_comm]
  set β : ℝ := k * ((r ^ 4 * tail t + r ^ 3 * C₂) / (κ₁ * (t * tail t))) with hβ
  have hβ0 : 0 < β := by positivity
  have hβle : Q * β ≤ r ^ 4 := by
    have h1 : r ^ 3 * C₂ ≤ r ^ 4 * tail t := by
      calc r ^ 3 * C₂ ≤ r ^ 3 * (r * tail t) := by gcongr
        _ = _ := by ring
    calc Q * β ≤ Q * (k * ((r ^ 4 * tail t + r ^ 4 * tail t) / (κ₁ * (t * tail t)))) := by
          rw [hβ]; gcongr
      _ = 2 * Q * k / (κ₁ * t) * r ^ 4 := by field_simp; ring
      _ = r ^ 4 := by
          have h2 : κ₁ * t = 2 * Q * k := by rw [ht]; field_simp
          rw [h2, div_self (by positivity), one_mul]
  have hτ0 : 0 < 4 * r ^ 3 := by positivity
  have hτle : Q * (4 * r ^ 3) ≤ r ^ 4 := by
    calc Q * (4 * r ^ 3) = 4 * Q * r ^ 3 := by ring
      _ ≤ r * r ^ 3 := by gcongr
      _ = r ^ 4 := by ring
  have key : ∀ b : ℝ, 0 < b → Q * b ≤ r ^ 4 → (L : ℝ) * b ^ (1 / q) < (r ^ 4) ^ (1 / q) / 2 := by
    intro b hb hle
    have h1 : (Q * b) ^ (1 / q) ≤ (r ^ 4) ^ (1 / q) :=
      Real.rpow_le_rpow (by positivity) hle (by positivity)
    rw [Real.mul_rpow hQ0.le hb.le, hQ, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hq0.ne', Real.rpow_one] at h1
    have h2 : 0 < b ^ (1 / q) := by positivity
    linarith
  refine ⟨4 * s, 4 * r ^ 3, _, _, gauss_bound q hq t r ht0 hr0 hN, summing_bound hτ0 q hq,
    Real.toNNReal ((r ^ 4) ^ (1 / q) / 2), ?_, ?_⟩
  · rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_max, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
      mul_max_of_nonneg _ _ hL]
    exact max_lt (key β hβ0 hβle) (key _ hτ0 hτle)
  · intro A hA
    have := sign_bound q r hr1 hN rfl A hA
    rw [Real.toNNReal_le_iff_le_coe]
    linarith

/-- **Talagrand's operator cotype problem has a negative answer, for every exponent `q ≥ 2`.**
For every `L` there are finite-dimensional normed spaces `X`, `Y` and an operator `U : X → Y` with
`L * max (C_q^g(U), ‖U‖_{q,1}) < C_q^r(U)`. -/
theorem exists_counterexample (q : ℝ) (hq : 2 ≤ q) (L : ℝ≥0) :
    ∃ (X Y : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : FiniteDimensional ℝ X)
      (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : FiniteDimensional ℝ Y)
      (U : X →L[ℝ] Y), (L : ℝ≥0∞) * max (gaussCotype q U) (summingNorm q U) < signCotype q U := by
  obtain ⟨K, τ, B, C, hB, hC, δ, h1, h2⟩ := exists_operator q hq L
  refine ⟨Sp K τ, Cube K → ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Un K τ, ?_⟩
  have e1 : gaussCotype q (Un K τ) ≤ B := iInf₂_le B hB
  have e2 : summingNorm q (Un K τ) ≤ C := iInf₂_le C hC
  have e3 : (δ : ℝ≥0∞) ≤ signCotype q (Un K τ) :=
    le_iInf₂ fun A hA => ENNReal.coe_le_coe.2 (h2 A hA)
  calc (L : ℝ≥0∞) * max (gaussCotype q (Un K τ)) (summingNorm q (Un K τ))
      ≤ (L : ℝ≥0∞) * max (B : ℝ≥0∞) C := by gcongr
    _ = ((L * max B C : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
    _ < δ := ENNReal.coe_lt_coe.2 h1
    _ ≤ _ := e3

/-- The question itself: for no `q ≥ 2` is there a constant `L` that works for all bounded operators
between Banach spaces. -/
theorem talagrand_operator_cotype (q : ℝ) (hq : 2 ≤ q) :
    ¬ ∃ L : ℝ≥0, ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (U : X →L[ℝ] Y),
      signCotype q U ≤ L * max (gaussCotype q U) (summingNorm q U) := by
  rintro ⟨L, h⟩
  obtain ⟨X, Y, i1, i2, i3, i4, i5, i6, U, hU⟩ := exists_counterexample q hq L
  have : CompleteSpace X := FiniteDimensional.complete ℝ X
  have : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  exact absurd (h X Y U) (not_le.2 hU)

/-- **Kwapień's decomposition problem has a negative answer.** There is no constant `K` such that in
every Banach space every finite sequence splits as `x = y + z` with
`E‖∑ g i • y i‖ ≤ K E‖∑ ε i • x i‖` and `max ‖∑ ± z i‖ ≤ K E‖∑ ε i • x i‖`. -/
theorem kwapien_decomposition :
    ¬ ∃ K : ℝ≥0, ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (m : ℕ) (x : Fin m → X), ∃ y z : Fin m → X, x = y + z ∧
        gaussAvg y ≤ K * signAvg x ∧ signMax z ≤ K * signAvg x := by
  rintro ⟨K, h⟩
  obtain ⟨N, τ, B, C, hB, hC, δ, h1, h2⟩ := exists_operator 2 le_rfl (2 * K)
  have : CompleteSpace (Sp N τ) := FiniteDimensional.complete ℝ _
  have h3 : IsSignCotype 2 (Un N τ) (2 * K * max B C) := by
    intro m x
    obtain ⟨y, z, hx, hy, hz⟩ := h (Sp N τ) m x
    have hS := signAvg_nonneg x
    have h4 : imageNorm 2 (Un N τ) x ≤ imageNorm 2 (Un N τ) y + imageNorm 2 (Un N τ) z := by
      have h5 := Real.Lp_add_le_of_nonneg (s := Finset.univ) (f := fun i => ‖Un N τ (y i)‖)
        (g := fun i => ‖Un N τ (z i)‖) (p := 2) (by norm_num) (fun i _ => norm_nonneg _)
        (fun i _ => norm_nonneg _)
      refine le_trans ?_ h5
      refine Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => by positivity)
        (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num))
        (by norm_num)
      rw [hx, Pi.add_apply, map_add]; exact norm_add_le _ _
    have hB' : (B : ℝ) ≤ max B C := by exact_mod_cast le_max_left B C
    have hC' : (C : ℝ) ≤ max B C := by exact_mod_cast le_max_right B C
    have h6 : (B : ℝ) * gaussAvg y ≤ (max B C : ℝ≥0) * (K * signAvg x) :=
      mul_le_mul (by exact_mod_cast le_max_left B C) hy (gaussAvg_nonneg y) (by positivity)
    have h7 : (C : ℝ) * signMax z ≤ (max B C : ℝ≥0) * (K * signAvg x) :=
      mul_le_mul (by exact_mod_cast le_max_right B C) hz (signMax_nonneg z) (by positivity)
    have h8 := hB m y
    have h9 := hC m z
    push_cast at *
    linarith
  exact absurd (h2 _ h3) (not_le.2 h1)

end OperatorCotype
