module

public import Mathlib

@[expose] public section

/-
Optimal symmetric three-point quadrature for a bounded second derivative (TheoremDB P2518).

`UnitClass` is the set of functions on `[0,1]` that are continuous and have a second weak
derivative `g` on `(0,1)`, tested against smooth compactly supported functions, with `|g| ≤ 1`
almost everywhere. `C a` is the supremum over this class of `|∫₀¹ f - (f(a)+f(1/2)+f(1-a))/3|`.

* `theoremdb_P2518`       the equal-weight problem as posed on TheoremDB
* `C_branch1/2/3`         closed form of `C a` for every `a` in `[0,1/2]`
* `isGreatest_errors`     sharp constant = L¹ norm of the Peano kernel, attained
* `free_weights_optimum`  the same problem when the outer weight may be chosen as well
* `not_bddAbove_of_weights`  weights that do not add up to one give no finite constant
-/

open MeasureTheory Set intervalIntegral
open scoped ContDiff

noncomputable section
namespace ThreePointQuadrature

/-- Smooth test functions with compact support inside the open interval `(0,1)`. -/
def IsTest (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ioo 0 1

/-- `g` is a second weak derivative of `f` on `(0,1)`. -/
def HasWeakSecondDeriv (f g : ℝ → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, IsTest φ →
    ∫ x in (0:ℝ)..1, f x * deriv (deriv φ) x = ∫ x in (0:ℝ)..1, g x * φ x

/-- The unit ball `‖f''‖_∞ ≤ 1` of `W^{2,∞}(0,1)`. -/
def UnitClass : Set (ℝ → ℝ) :=
  {f | ContinuousOn f (Icc 0 1) ∧ ∃ g : ℝ → ℝ,
    AEStronglyMeasurable g (volume.restrict (Ioo 0 1)) ∧
    (∀ᵐ x ∂(volume.restrict (Ioo (0:ℝ) 1)), |g x| ≤ 1) ∧ HasWeakSecondDeriv f g}

/-! ### Test functions and affine functions -/

lemma IsTest.eq_zero {φ : ℝ → ℝ} (h : IsTest φ) {x : ℝ} (hx : x ∉ Ioo (0:ℝ) 1) : φ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h' => hx (h.2.2 h')

lemma IsTest.exists_Icc {φ : ℝ → ℝ} (h : IsTest φ) :
    ∃ a b : ℝ, 0 < a ∧ b < 1 ∧ ∀ x, x ∉ Icc a b → φ x = 0 := by
  obtain ⟨-, hc, hs⟩ := h
  rcases (tsupport φ).eq_empty_or_nonempty with he | hne
  · refine ⟨1/2, 1/2, by norm_num, by norm_num, fun x _ => ?_⟩
    exact image_eq_zero_of_notMem_tsupport (by rw [he]; simp)
  · have hc' : IsCompact (tsupport φ) := hc
    refine ⟨sInf (tsupport φ), sSup (tsupport φ), (hs (hc'.sInf_mem hne)).1,
      (hs (hc'.sSup_mem hne)).2, fun x hx => ?_⟩
    apply image_eq_zero_of_notMem_tsupport
    intro h'
    exact hx ⟨csInf_le hc'.bddBelow h', le_csSup hc'.bddAbove h'⟩

lemma isTest_of_zero {φ : ℝ → ℝ} (h : ContDiff ℝ ∞ φ) {a b : ℝ} (ha : 0 < a) (hb : b < 1)
    (hz : ∀ x, x ∉ Icc a b → φ x = 0) : IsTest φ := by
  have hs : tsupport φ ⊆ Icc a b :=
    closure_minimal (fun x hx => by by_contra h'; exact hx (hz x h')) isClosed_Icc
  exact ⟨h, isCompact_Icc.of_isClosed_subset (isClosed_tsupport φ) hs,
    hs.trans fun x hx => ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩⟩

lemma IsTest.contDiff_deriv {φ : ℝ → ℝ} (h : IsTest φ) : ContDiff ℝ ∞ (deriv φ) :=
  (contDiff_infty_iff_deriv.1 h.1).2

lemma IsTest.hasDerivAt {φ : ℝ → ℝ} (h : IsTest φ) (x : ℝ) : HasDerivAt φ (deriv φ x) x :=
  ((contDiff_infty_iff_deriv.1 h.1).1 x).hasDerivAt

lemma IsTest.deriv' {φ : ℝ → ℝ} (h : IsTest φ) : IsTest (deriv φ) :=
  ⟨h.contDiff_deriv, h.2.1.deriv, tsupport_deriv_subset.trans h.2.2⟩

/-- A test function of integral zero is the derivative of a test function. -/
lemma IsTest.exists_primitive {ψ : ℝ → ℝ} (h : IsTest ψ) (h0 : ∫ x in (0:ℝ)..1, ψ x = 0) :
    ∃ Φ, IsTest Φ ∧ deriv Φ = ψ := by
  obtain ⟨a, b, ha, hb, hz⟩ := h.exists_Icc
  have hcont : Continuous ψ := h.1.continuous
  have hd : ∀ x, HasDerivAt (fun x => ∫ t in (0:ℝ)..x, ψ t) (ψ x) x := fun x =>
    integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
      hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have hder : _root_.deriv (fun x => ∫ t in (0:ℝ)..x, ψ t) = ψ := funext fun x => (hd x).deriv
  refine ⟨fun x => ∫ t in (0:ℝ)..x, ψ t, ?_, hder⟩
  refine isTest_of_zero (a := a) (b := b) ?_ ha hb ?_
  · rw [contDiff_infty_iff_deriv, hder]
    exact ⟨fun x => (hd x).differentiableAt, h.1⟩
  · intro x hx
    rcases lt_or_ge x a with hxa | hxa
    · have : ∫ t in (0:ℝ)..x, ψ t = ∫ t in (0:ℝ)..x, (0:ℝ) := by
        refine integral_congr fun t ht => ?_
        apply hz
        rintro ⟨h1, -⟩
        have : t ≤ max 0 x := ht.2
        have : max 0 x < a := max_lt ha hxa
        linarith
      simpa using this
    · have hxb : b < x := by
        by_contra h'
        exact hx ⟨hxa, not_lt.1 h'⟩
      have h1 : ∫ t in (1:ℝ)..x, ψ t = ∫ t in (1:ℝ)..x, (0:ℝ) := by
        refine integral_congr fun t ht => ?_
        apply hz
        rintro ⟨-, h1⟩
        have : min 1 x ≤ t := ht.1
        have : b < min 1 x := lt_min hb hxb
        linarith
      have h2 := integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) 0 1)
        (hcont.intervalIntegrable 1 x)
      show ∫ t in (0:ℝ)..x, ψ t = 0
      rw [← h2, h0, h1]
      simp

/-- A test function with integral one. -/
lemma exists_test_one : ∃ η : ℝ → ℝ, IsTest η ∧ ∫ x in (0:ℝ)..1, η x = 1 := by
  let β : ContDiffBump (1/2 : ℝ) := ⟨1/8, 1/4, by norm_num, by norm_num⟩
  have hsupp : ∀ x, x ∉ Icc (1/4:ℝ) (3/4) → β.normed volume x = 0 := by
    intro x hx
    have : x ∉ Function.support (β.normed volume) := by
      rw [β.support_normed_eq, Real.ball_eq_Ioo]
      intro h
      apply hx
      have h1 := h.1
      have h2 := h.2
      simp only [β] at h1 h2
      constructor <;> linarith
    simpa using this
  refine ⟨β.normed volume, isTest_of_zero β.contDiff_normed (by norm_num) (by norm_num) hsupp, ?_⟩
  have h1 := β.integral_normed (μ := volume)
  rw [integral_of_le zero_le_one, setIntegral_eq_integral_of_forall_compl_eq_zero, h1]
  intro x hx
  apply hsupp
  intro h
  apply hx
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

lemma ii_mul {h φ : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 1)) (hφ : Continuous φ) :
    IntervalIntegrable (fun x => h x * φ x) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact hh.mul hφ.continuousOn

/-- du Bois-Reymond, order zero. -/
lemma eq_zero_of_test {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 1))
    (H : ∀ φ, IsTest φ → ∫ x in (0:ℝ)..1, h x * φ x = 0) : ∀ x ∈ Icc (0:ℝ) 1, h x = 0 := by
  have h1 : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioo (0:ℝ) 1 → h x = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    · exact (hh.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo
    · intro φ h1 h2 h3
      have ht : IsTest φ := ⟨h1, h2, h3⟩
      rw [← H φ ht, integral_of_le zero_le_one, setIntegral_eq_integral_of_forall_compl_eq_zero]
      · simp [mul_comm]
      · intro x hx
        rw [ht.eq_zero (fun h' => hx ⟨h'.1, h'.2.le⟩), mul_zero]
  have h2 : EqOn h (fun _ => 0) (Ioo 0 1) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo
      (hh.mono Ioo_subset_Icc_self) continuousOn_const
    rwa [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  have h3 : EqOn h (fun _ => 0) (Icc 0 1) :=
    h2.of_subset_closure hh continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo (by norm_num)])
  exact h3

/-- du Bois-Reymond, first order. -/
lemma const_of_test {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 1))
    (H : ∀ φ, IsTest φ → ∫ x in (0:ℝ)..1, h x * deriv φ x = 0) :
    ∃ c, ∀ x ∈ Icc (0:ℝ) 1, h x = c := by
  obtain ⟨η, hη, hη1⟩ := exists_test_one
  set c := ∫ x in (0:ℝ)..1, h x * η x with hc
  refine ⟨c, fun x hx => ?_⟩
  have key := eq_zero_of_test (h := fun x => h x - c) (hh.sub continuousOn_const) ?_ x hx
  · simpa [sub_eq_zero] using key
  intro φ hφ
  set m := ∫ x in (0:ℝ)..1, φ x with hm
  have hψ : IsTest (fun x => φ x - m * η x) := by
    obtain ⟨a, b, ha, hb, hz⟩ := hφ.exists_Icc
    obtain ⟨a', b', ha', hb', hz'⟩ := hη.exists_Icc
    refine isTest_of_zero (a := min a a') (b := max b b') (hφ.1.sub (contDiff_const.mul hη.1))
      (lt_min ha ha') (max_lt hb hb') fun x hx => ?_
    rw [hz x fun h => hx ⟨(min_le_left _ _).trans h.1, h.2.trans (le_max_left _ _)⟩,
      hz' x fun h => hx ⟨(min_le_right _ _).trans h.1, h.2.trans (le_max_right _ _)⟩]
    simp
  have hψ0 : ∫ x in (0:ℝ)..1, (φ x - m * η x) = 0 := by
    rw [integral_sub (hφ.1.continuous.intervalIntegrable _ _)
      ((hη.1.continuous.const_mul m).intervalIntegrable _ _), intervalIntegral.integral_const_mul, hη1]
    simp [hm]
  obtain ⟨Φ, hΦ, hΦd⟩ := hψ.exists_primitive hψ0
  have h1 := H Φ hΦ
  rw [hΦd] at h1
  have h2 : ∫ x in (0:ℝ)..1, h x * (φ x - m * η x)
      = (∫ x in (0:ℝ)..1, h x * φ x) - m * c := by
    rw [hc, ← intervalIntegral.integral_const_mul, ← integral_sub (ii_mul hh hφ.1.continuous)
      ((ii_mul hh hη.1.continuous).const_mul m)]
    exact integral_congr fun x _ => by ring
  have h3 : ∫ x in (0:ℝ)..1, (h x - c) * φ x = (∫ x in (0:ℝ)..1, h x * φ x) - c * m := by
    rw [hm, ← intervalIntegral.integral_const_mul, ← integral_sub (ii_mul hh hφ.1.continuous)
      ((hφ.1.continuous.const_mul c).intervalIntegrable _ _)]
    exact integral_congr fun x _ => by ring
  rw [h3]
  linarith

lemma integral_test_deriv {φ : ℝ → ℝ} (hφ : IsTest φ) :
    ∫ x in (0:ℝ)..1, x * deriv φ x = - ∫ x in (0:ℝ)..1, φ x := by
  have := integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1) (u := fun x : ℝ => x) (u' := fun _ => 1)
    (v := φ) (v' := deriv φ) (fun x _ => hasDerivAt_id x) (fun x _ => hφ.hasDerivAt x)
    (by simp) (hφ.contDiff_deriv.continuous.intervalIntegrable _ _)
  rw [this, hφ.eq_zero (x := 1) (by simp)]
  simp

/-- A continuous function whose second weak derivative vanishes is affine. -/
lemma affine_of_test {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 1))
    (H : ∀ φ, IsTest φ → ∫ x in (0:ℝ)..1, h x * deriv (deriv φ) x = 0) :
    ∃ c d, ∀ x ∈ Icc (0:ℝ) 1, h x = c + d * x := by
  obtain ⟨η, hη, hη1⟩ := exists_test_one
  set c := ∫ x in (0:ℝ)..1, h x * deriv η x with hc
  have hcx : Continuous fun x : ℝ => c * x := by fun_prop
  suffices H1 : ∀ φ, IsTest φ → ∫ x in (0:ℝ)..1, (h x + c * x) * deriv φ x = 0 by
    obtain ⟨e, he⟩ := const_of_test (h := fun x => h x + c * x) (hh.add hcx.continuousOn) H1
    refine ⟨e, -c, fun x hx => ?_⟩
    have := he x hx
    linarith
  intro φ hφ
  set m := ∫ x in (0:ℝ)..1, φ x with hm
  have hψ : IsTest (fun x => φ x - m * η x) := by
    obtain ⟨a, b, ha, hb, hz⟩ := hφ.exists_Icc
    obtain ⟨a', b', ha', hb', hz'⟩ := hη.exists_Icc
    refine isTest_of_zero (a := min a a') (b := max b b') (hφ.1.sub (contDiff_const.mul hη.1))
      (lt_min ha ha') (max_lt hb hb') fun x hx => ?_
    rw [hz x fun h => hx ⟨(min_le_left _ _).trans h.1, h.2.trans (le_max_left _ _)⟩,
      hz' x fun h => hx ⟨(min_le_right _ _).trans h.1, h.2.trans (le_max_right _ _)⟩]
    simp
  have hψ0 : ∫ x in (0:ℝ)..1, (φ x - m * η x) = 0 := by
    rw [integral_sub (hφ.1.continuous.intervalIntegrable _ _)
      ((hη.1.continuous.const_mul m).intervalIntegrable _ _), intervalIntegral.integral_const_mul, hη1]
    simp [hm]
  obtain ⟨Φ, hΦ, hΦd⟩ := hψ.exists_primitive hψ0
  have h1 := H Φ hΦ
  have hdd : deriv (deriv Φ) = fun x => deriv φ x - m * deriv η x := by
    rw [hΦd]
    funext x
    exact ((hφ.hasDerivAt x).sub ((hη.hasDerivAt x).const_mul m)).deriv
  rw [hdd] at h1
  have cφ := hφ.contDiff_deriv.continuous
  have cη := hη.contDiff_deriv.continuous
  have h2 : ∫ x in (0:ℝ)..1, h x * (deriv φ x - m * deriv η x)
      = (∫ x in (0:ℝ)..1, h x * deriv φ x) - m * c := by
    rw [hc, ← intervalIntegral.integral_const_mul, ← integral_sub (ii_mul hh cφ) ((ii_mul hh cη).const_mul m)]
    exact integral_congr fun x _ => by ring
  have h3 : ∫ x in (0:ℝ)..1, (h x + c * x) * deriv φ x
      = (∫ x in (0:ℝ)..1, h x * deriv φ x) + c * ∫ x in (0:ℝ)..1, x * deriv φ x := by
    have hc3 : Continuous fun x => c * (x * deriv φ x) := by fun_prop
    rw [← intervalIntegral.integral_const_mul, ← integral_add (ii_mul hh cφ)
      (hc3.intervalIntegrable _ _)]
    exact integral_congr fun x _ => by ring
  rw [h3, integral_test_deriv hφ]
  have h1' : ∫ x in (0:ℝ)..1, h x * (deriv φ x - m * deriv η x) = 0 := h1
  linarith

/-! ### Second antiderivatives of bounded functions -/

section Prim
variable {g : ℝ → ℝ}

/-- First antiderivative vanishing at `0`. -/
def prim (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, g t

/-- Second antiderivative vanishing to first order at `0`. -/
def prim2 (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ s in (0:ℝ)..x, prim g s

lemma ii_of_bdd (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) (a b : ℝ) :
    IntervalIntegrable g volume a b := by
  refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun hg.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => by simpa using hb x

lemma ii_mul_of_bdd (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) {k : ℝ → ℝ} (hk : Continuous k)
    (a b : ℝ) : IntervalIntegrable (fun x => k x * g x) volume a b :=
  (ii_of_bdd hg hb a b).continuousOn_mul hk.continuousOn

lemma continuous_prim (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) : Continuous (prim g) :=
  continuous_primitive (fun a b => ii_of_bdd hg hb a b) 0

lemma hasDerivAt_prim2 (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) (x : ℝ) :
    HasDerivAt (prim2 g) (prim g x) x := by
  have hc := continuous_prim hg hb
  exact integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

lemma continuous_prim2 (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) : Continuous (prim2 g) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_prim2 hg hb x).continuousAt

/-- Integration by parts against the first antiderivative of a bounded measurable function. -/
lemma prim_by_parts (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) {v v' : ℝ → ℝ}
    (hv : ∀ x, HasDerivAt v (v' x) x) (hv' : Continuous v') (b : ℝ) :
    ∫ x in (0:ℝ)..b, prim g x * v' x = prim g b * v b - ∫ x in (0:ℝ)..b, v x * g x := by
  have hd : deriv v = v' := funext fun x => (hv x).deriv
  have hvC : ContDiff ℝ 1 v :=
    contDiff_one_iff_deriv.2 ⟨fun x => (hv x).differentiableAt, by rwa [hd]⟩
  have hac : AbsolutelyContinuousOnInterval (prim g) 0 b :=
    (ii_of_bdd hg hb 0 b).absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hacv : AbsolutelyContinuousOnInterval v 0 b :=
    hvC.contDiffOn.absolutelyContinuousOnInterval
  have h := hac.integral_mul_deriv_eq_deriv_mul hacv
  rw [hd] at h
  rw [h]
  have h0 : prim g 0 = 0 := by simp [prim]
  have h1 : ∫ x in (0:ℝ)..b, deriv (prim g) x * v x = ∫ x in (0:ℝ)..b, v x * g x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(ii_of_bdd hg hb 0 b).ae_hasDerivAt_integral] with x hx hx'
    have h2 : HasDerivAt (prim g) (g x) x := hx (uIoc_subset_uIcc hx') 0 (by simp)
    rw [h2.deriv, mul_comm]
  rw [h0, h1]
  ring

/-- `prim2 g` has second weak derivative `g`. -/
lemma prim2_weak (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) : HasWeakSecondDeriv (prim2 g) g := by
  intro φ hφ
  have hφ' := hφ.deriv'
  have h1 := integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1) (u := prim2 g) (u' := prim g)
    (v := deriv φ) (v' := deriv (deriv φ)) (fun x _ => hasDerivAt_prim2 hg hb x)
    (fun x _ => hφ'.hasDerivAt x) ((continuous_prim hg hb).intervalIntegrable _ _)
    (hφ'.contDiff_deriv.continuous.intervalIntegrable _ _)
  have h2 := prim_by_parts hg hb hφ.hasDerivAt hφ.contDiff_deriv.continuous 1
  rw [h1, h2, hφ'.eq_zero (x := 1) (by simp), hφ'.eq_zero (x := 0) (by simp),
    hφ.eq_zero (x := 1) (by simp)]
  simp [mul_comm]

lemma prim2_mem (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) : prim2 g ∈ UnitClass :=
  ⟨(continuous_prim2 hg hb).continuousOn, g, hg.aestronglyMeasurable,
    Filter.Eventually.of_forall hb, prim2_weak hg hb⟩

/-- Point values of the second antiderivative. -/
lemma prim2_eq (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) :
    prim2 g c = ∫ t in (0:ℝ)..1, max (c - t) 0 * g t := by
  have h := prim_by_parts hg hb (v := fun x => x - c) (v' := fun _ => 1)
    (fun x => (hasDerivAt_id x).sub_const c) continuous_const c
  have h1 : prim2 g c = ∫ t in (0:ℝ)..c, max (c - t) 0 * g t := by
    have : prim2 g c = ∫ x in (0:ℝ)..c, prim g x * 1 := by simp [prim2]
    rw [this, h, sub_self, mul_zero, zero_sub, ← intervalIntegral.integral_neg]
    refine integral_congr fun t ht => ?_
    rw [uIcc_of_le hc.1] at ht
    rw [max_eq_left (by linarith [ht.2])]
    ring
  have hk : Continuous fun t : ℝ => max (c - t) 0 := by fun_prop
  have h2 : ∫ t in c..1, max (c - t) 0 * g t = 0 := by
    have : ∫ t in c..1, max (c - t) 0 * g t = ∫ t in c..1, (0:ℝ) := by
      refine integral_congr fun t ht => ?_
      rw [uIcc_of_le hc.2] at ht
      rw [max_eq_right (by linarith [ht.1]), zero_mul]
    rw [this]; simp
  rw [h1, ← integral_add_adjacent_intervals (ii_mul_of_bdd hg hb hk 0 c)
    (ii_mul_of_bdd hg hb hk c 1), h2, add_zero]

lemma integral_prim2 (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) :
    ∫ x in (0:ℝ)..1, prim2 g x = ∫ t in (0:ℝ)..1, (1 - t)^2/2 * g t := by
  have h1 := integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1) (u := prim2 g) (u' := prim g)
    (v := fun x => x - 1) (v' := fun _ => 1) (fun x _ => hasDerivAt_prim2 hg hb x)
    (fun x _ => (hasDerivAt_id x).sub_const 1) ((continuous_prim hg hb).intervalIntegrable _ _)
    (by simp)
  have h2 := prim_by_parts hg hb (v := fun x => (1 - x)^2/2) (v' := fun x => x - 1)
    (fun x => by
      have := (((hasDerivAt_id x).const_sub 1).pow 2).div_const 2
      refine this.congr_deriv ?_
      simp only [id]
      norm_num
      ring) (by fun_prop) 1
  have h0 : prim2 g 0 = 0 := by simp [prim2]
  simp only [mul_one] at h1
  rw [h1, h2, h0]
  simp

end Prim

/-- Every function of the class is an affine function plus the second antiderivative of a
measurable function bounded by one. -/
lemma UnitClass.exists_repr {f : ℝ → ℝ} (hf : f ∈ UnitClass) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ x, |g x| ≤ 1) ∧
      ∃ c d, ∀ x ∈ Icc (0:ℝ) 1, f x = prim2 g x + (c + d * x) := by
  obtain ⟨hc, g₀, hm, hb, hw⟩ := hf
  set g : ℝ → ℝ := fun x => max (-1) (min 1 (hm.mk g₀ x)) with hgdef
  have hg : Measurable g := measurable_const.max (measurable_const.min hm.stronglyMeasurable_mk.measurable)
  have hgb : ∀ x, |g x| ≤ 1 := fun x =>
    abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hae : ∀ᵐ x ∂(volume.restrict (Ioo (0:ℝ) 1)), g₀ x = g x := by
    filter_upwards [hm.ae_eq_mk, hb] with x h1 h2
    obtain ⟨h3, h4⟩ := abs_le.1 h2
    simp only [hgdef]
    rw [← h1, min_eq_right h4, max_eq_right h3]
  refine ⟨g, hg, hgb, ?_⟩
  have hh : ContinuousOn (fun x => f x - prim2 g x) (Icc 0 1) :=
    hc.sub (continuous_prim2 hg hgb).continuousOn
  suffices H : ∀ φ, IsTest φ →
      ∫ x in (0:ℝ)..1, (f x - prim2 g x) * deriv (deriv φ) x = 0 by
    obtain ⟨c, d, hcd⟩ := affine_of_test hh H
    exact ⟨c, d, fun x hx => by linarith [hcd x hx]⟩
  · intro φ hφ
    have cφ := hφ.deriv'.contDiff_deriv.continuous
    have h1 : ∫ x in (0:ℝ)..1, (f x - prim2 g x) * deriv (deriv φ) x
        = (∫ x in (0:ℝ)..1, f x * deriv (deriv φ) x)
          - ∫ x in (0:ℝ)..1, prim2 g x * deriv (deriv φ) x := by
      rw [← integral_sub (ii_mul hc cφ) (ii_mul (continuous_prim2 hg hgb).continuousOn cφ)]
      exact integral_congr fun x _ => by ring
    have h2 : ∫ x in (0:ℝ)..1, g₀ x * φ x = ∫ x in (0:ℝ)..1, g x * φ x := by
      rw [integral_of_le zero_le_one, integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      apply MeasureTheory.integral_congr_ae
      filter_upwards [hae] with x hx
      rw [hx]
    rw [h1, hw φ hφ, prim2_weak hg hgb φ hφ, h2, sub_self]

/-! ### Symmetric three-point rules and their Peano kernels -/

/-- The symmetric rule with nodes `a`, `1/2`, `1-a` and weights `w`, `1-2w`, `w`. -/
def rule (w a : ℝ) (f : ℝ → ℝ) : ℝ := w * f a + (1 - 2*w) * f (1/2) + w * f (1 - a)

/-- The equal-weight rule of TheoremDB problem P2518. -/
def Q (a : ℝ) (f : ℝ → ℝ) : ℝ := (f a + f (1/2) + f (1 - a)) / 3

/-- The set of absolute errors over the class. -/
def errors (R : (ℝ → ℝ) → ℝ) : Set ℝ :=
  (fun f : ℝ → ℝ => |(∫ x in (0:ℝ)..1, f x) - R f|) '' UnitClass

/-- The Peano kernel. -/
def K (w a t : ℝ) : ℝ :=
  (1 - t)^2/2 - (w * max (a - t) 0 + (1 - 2*w) * max (1/2 - t) 0 + w * max (1 - a - t) 0)

lemma continuous_K (w a : ℝ) : Continuous (K w a) := by unfold K; fun_prop

/-- Peano kernel representation of the error. -/
lemma error_eq {g : ℝ → ℝ} (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) (w : ℝ) {a : ℝ}
    (ha : a ∈ Icc (0:ℝ) (1/2)) {f : ℝ → ℝ} {c d : ℝ}
    (hf : ∀ x ∈ Icc (0:ℝ) 1, f x = prim2 g x + (c + d * x)) :
    (∫ x in (0:ℝ)..1, f x) - rule w a f = ∫ t in (0:ℝ)..1, K w a t * g t := by
  have ha1 : a ∈ Icc (0:ℝ) 1 := ⟨ha.1, by linarith [ha.2]⟩
  have ha2 : 1 - a ∈ Icc (0:ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hm : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have h1 : ∫ x in (0:ℝ)..1, f x = (∫ x in (0:ℝ)..1, prim2 g x) + (c + d/2) := by
    have : ∫ x in (0:ℝ)..1, f x = ∫ x in (0:ℝ)..1, (prim2 g x + (c + d * x)) :=
      integral_congr fun x hx => hf x (by rwa [uIcc_of_le zero_le_one] at hx)
    have hcd : Continuous fun x : ℝ => d * x := by fun_prop
    have hcd' : Continuous fun x : ℝ => c + d * x := by fun_prop
    rw [this, integral_add ((continuous_prim2 hg hb).intervalIntegrable _ _)
      (hcd'.intervalIntegrable _ _),
      integral_add (by simp) (hcd.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      integral_id]
    simp
    ring
  have i0 := ii_mul_of_bdd hg hb (k := fun t : ℝ => (1 - t)^2/2) (by fun_prop) 0 1
  have i1 := (ii_mul_of_bdd hg hb (k := fun t : ℝ => max (a - t) 0) (by fun_prop) 0 1).const_mul w
  have i2 := (ii_mul_of_bdd hg hb (k := fun t : ℝ => max (1/2 - t) 0) (by fun_prop) 0 1).const_mul
    (1 - 2*w)
  have i3 := (ii_mul_of_bdd hg hb (k := fun t : ℝ => max (1 - a - t) 0) (by fun_prop) 0 1).const_mul
    w
  have h2 : ∫ t in (0:ℝ)..1, K w a t * g t
      = (∫ t in (0:ℝ)..1, (1 - t)^2/2 * g t) - (w * (∫ t in (0:ℝ)..1, max (a - t) 0 * g t)
        + (1 - 2*w) * (∫ t in (0:ℝ)..1, max (1/2 - t) 0 * g t)
        + w * ∫ t in (0:ℝ)..1, max (1 - a - t) 0 * g t) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← integral_add i1 i2, ← integral_add (i1.add i2) i3,
      ← integral_sub i0 ((i1.add i2).add i3)]
    exact integral_congr fun t _ => by simp only [K]; ring
  rw [h1, h2, ← prim2_eq hg hb ha1, ← prim2_eq hg hb ha2, ← prim2_eq hg hb hm,
    ← integral_prim2 hg hb]
  unfold rule
  rw [hf a ha1, hf _ ha2, hf _ hm]
  ring

/-- The sharp constant is the `L¹` norm of the Peano kernel, and it is attained. -/
theorem isGreatest_errors (w : ℝ) {a : ℝ} (ha : a ∈ Icc (0:ℝ) (1/2)) :
    IsGreatest (errors (rule w a)) (∫ t in (0:ℝ)..1, |K w a t|) := by
  constructor
  · set s : ℝ → ℝ := fun x => if 0 ≤ K w a x then 1 else -1 with hsdef
    have hs : Measurable s :=
      Measurable.ite (measurableSet_le measurable_const (continuous_K w a).measurable)
        measurable_const measurable_const
    have hsb : ∀ x, |s x| ≤ 1 := fun x => by
      simp only [hsdef]
      split_ifs <;> norm_num
    refine ⟨prim2 s, prim2_mem hs hsb, ?_⟩
    simp only
    rw [error_eq hs hsb w ha (c := 0) (d := 0) (fun x _ => by ring)]
    have : ∫ t in (0:ℝ)..1, K w a t * s t = ∫ t in (0:ℝ)..1, |K w a t| :=
      integral_congr fun t _ => by
        simp only [hsdef]
        split_ifs with h
        · rw [abs_of_nonneg h, mul_one]
        · rw [abs_of_neg (not_le.1 h)]; ring
    rw [this, abs_of_nonneg]
    exact integral_nonneg zero_le_one fun t _ => abs_nonneg _
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨g, hg, hb, c, d, hr⟩ := UnitClass.exists_repr hf
    simp only
    rw [error_eq hg hb w ha hr]
    refine (abs_integral_le_integral_abs zero_le_one).trans ?_
    refine integral_mono_on zero_le_one
      (ii_mul_of_bdd hg hb (continuous_K w a) 0 1).abs
      ((continuous_K w a).abs.intervalIntegrable _ _) fun t _ => ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb t)

lemma Q_eq_rule (a : ℝ) : Q a = rule (1/3) a := by
  funext f; unfold Q rule; ring

/-! ### The `L¹` norm of the kernel -/

lemma K_symm (w a t : ℝ) : K w a (1 - t) = K w a t := by
  have h : ∀ x : ℝ, max x 0 = x + max (-x) 0 := fun x => by
    rcases le_total x 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  unfold K
  have h1 := h (a - (1 - t))
  have h2 := h (1/2 - (1 - t))
  have h3 := h (1 - a - (1 - t))
  rw [show -(a - (1 - t)) = 1 - a - t by ring] at h1
  rw [show -(1/2 - (1 - t)) = 1/2 - t by ring] at h2
  rw [show -(1 - a - (1 - t)) = a - t by ring] at h3
  rw [h1, h2, h3]
  ring

/-- The quadratic to which the kernel reduces between `a` and `1/2`. -/
def q (w a t : ℝ) : ℝ := t^2/2 - w * (t - a)

lemma continuous_q (w a : ℝ) : Continuous (q w a) := by unfold q; fun_prop

lemma norm_K (w : ℝ) {a : ℝ} (ha : a ∈ Icc (0:ℝ) (1/2)) :
    ∫ t in (0:ℝ)..1, |K w a t| = a^3/3 + 2 * ∫ t in a..(1/2:ℝ), |q w a t| := by
  have hc : Continuous fun t => |K w a t| := (continuous_K w a).abs
  have h1 : ∫ t in (1/2:ℝ)..1, |K w a t| = ∫ t in (0:ℝ)..(1/2), |K w a t| := by
    have := integral_comp_sub_left (a := 0) (b := 1/2) (fun t => |K w a t|) 1
    simp only [K_symm] at this
    rw [this]
    norm_num
  have h2 : ∫ t in (0:ℝ)..a, |K w a t| = a^3/6 := by
    have : ∫ t in (0:ℝ)..a, |K w a t| = ∫ t in (0:ℝ)..a, t^2/2 := by
      refine integral_congr fun t ht => ?_
      rw [uIcc_of_le ha.1] at ht
      have e : K w a t = t^2/2 := by
        unfold K
        rw [max_eq_left (by linarith [ht.2]), max_eq_left (by linarith [ht.2, ha.2]),
          max_eq_left (by linarith [ht.2, ha.2])]
        ring
      simp only [e]
      exact abs_of_nonneg (by positivity)
    rw [this, intervalIntegral.integral_div, integral_pow]
    norm_num
    ring
  have h3 : ∫ t in a..(1/2:ℝ), |K w a t| = ∫ t in a..(1/2:ℝ), |q w a t| := by
    refine integral_congr fun t ht => ?_
    rw [uIcc_of_le ha.2] at ht
    have e : K w a t = q w a t := by
      unfold K q
      rw [max_eq_right (by linarith [ht.1]), max_eq_left (by linarith [ht.2]),
        max_eq_left (by linarith [ht.2, ha.2])]
      ring
    simp only [e]
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1/2))
    (hc.intervalIntegrable (1/2) 1), h1,
    ← integral_add_adjacent_intervals (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a (1/2)),
    h2, h3]
  ring

/-- Exact integral of the quadratic. -/
lemma integral_q (w a x y : ℝ) :
    ∫ t in x..y, q w a t = (y^3 - x^3)/6 - w * ((y^2 - x^2)/2 - a * (y - x)) := by
  have hd : ∀ t, HasDerivAt (fun t => t^3/6 - w * (t^2/2 - a * t)) (q w a t) t := fun t => by
    have h1 := ((hasDerivAt_id t).pow 3).div_const 6
    have h2 := ((((hasDerivAt_id t).pow 2).div_const 2).sub ((hasDerivAt_id t).const_mul a)).const_mul w
    refine (h1.sub h2).congr_deriv ?_
    unfold q
    simp only [id]
    norm_num
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hd t) ((continuous_q w a).intervalIntegrable _ _)]
  ring

lemma integral_abs_q_pos {w a x y : ℝ} (hxy : x ≤ y) (h : ∀ t ∈ Icc x y, 0 ≤ q w a t) :
    ∫ t in x..y, |q w a t| = ∫ t in x..y, q w a t :=
  integral_congr fun t ht => abs_of_nonneg (h t (by rwa [uIcc_of_le hxy] at ht))

lemma integral_abs_q_neg {w a x y : ℝ} (hxy : x ≤ y) (h : ∀ t ∈ Icc x y, q w a t ≤ 0) :
    ∫ t in x..y, |q w a t| = -∫ t in x..y, q w a t := by
  rw [← intervalIntegral.integral_neg]
  exact integral_congr fun t ht => abs_of_nonpos (h t (by rwa [uIcc_of_le hxy] at ht))

lemma abs_q_split (w a x y z : ℝ) :
    ∫ t in x..z, |q w a t| = (∫ t in x..y, |q w a t|) + ∫ t in y..z, |q w a t| :=
  (integral_add_adjacent_intervals ((continuous_q w a).abs.intervalIntegrable _ _)
    ((continuous_q w a).abs.intervalIntegrable _ _)).symm

/-! ### Equal weights: closed form of the sharp constant -/

/-- The sharp constant of the equal-weight rule with outer node `a`. -/
def C (a : ℝ) : ℝ := sSup (errors (Q a))

lemma isGreatest_Q {a : ℝ} (ha : a ∈ Icc (0:ℝ) (1/2)) : IsGreatest (errors (Q a)) (C a) := by
  have h := isGreatest_errors (1/3) ha
  rw [← Q_eq_rule] at h
  unfold C
  rwa [h.csSup_eq]

lemma C_eq {a : ℝ} (ha : a ∈ Icc (0:ℝ) (1/2)) :
    C a = a^3/3 + 2 * ∫ t in a..(1/2:ℝ), |q (1/3) a t| := by
  have h := isGreatest_errors (1/3) ha
  rw [← Q_eq_rule] at h
  unfold C
  rw [h.csSup_eq, norm_K _ ha]

lemma q_third (a t : ℝ) : q (1/3) a t = (3*t^2 - 2*t + 2*a)/6 := by unfold q; ring

/-- First branch, `0 ≤ a ≤ 1/8`. -/
theorem C_branch1 {a u : ℝ} (hu : 1/2 ≤ u) (hu1 : u ≤ 1) (hau : a = (1 - u^2)/6) :
    C a = (1 + 32*u^3 - 6*u^4)/648 := by
  have ha : a ∈ Icc (0:ℝ) (1/2) := by constructor <;> nlinarith
  have hf : ∀ t, q (1/3) a t = (t - (1-u)/3) * (t - (1+u)/3) / 2 := fun t => by
    rw [q_third, hau]; ring
  have h1 : a ≤ (1-u)/3 := by nlinarith
  have h2 : (1-u)/3 ≤ 1/2 := by linarith
  rw [C_eq ha, abs_q_split _ _ a ((1-u)/3) (1/2), integral_abs_q_pos h1, integral_abs_q_neg h2,
    integral_q, integral_q, hau]
  · ring
  · intro t ht
    rw [hf]
    nlinarith [mul_nonneg (sub_nonneg.2 ht.1) (show (0:ℝ) ≤ (1+u)/3 - t by linarith [ht.2])]
  · intro t ht
    rw [hf]
    nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (show (0:ℝ) ≤ (1+u)/3 - t by linarith [ht.2])]

/-- Second branch, `1/8 ≤ a ≤ 1/6`. -/
theorem C_branch2 {a u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1/2) (hau : a = (1 - u^2)/6) :
    C a = (3 - 24*u^2 + 64*u^3 - 6*u^4)/648 := by
  have ha : a ∈ Icc (0:ℝ) (1/2) := by constructor <;> nlinarith
  have hf : ∀ t, q (1/3) a t = (t - (1-u)/3) * (t - (1+u)/3) / 2 := fun t => by
    rw [q_third, hau]; ring
  have h1 : a ≤ (1-u)/3 := by nlinarith
  have h2 : (1-u)/3 ≤ (1+u)/3 := by linarith
  have h3 : (1+u)/3 ≤ 1/2 := by linarith
  rw [C_eq ha, abs_q_split _ _ a ((1-u)/3) (1/2), abs_q_split _ _ ((1-u)/3) ((1+u)/3) (1/2),
    integral_abs_q_pos h1, integral_abs_q_neg h2, integral_abs_q_pos h3,
    integral_q, integral_q, integral_q, hau]
  · ring
  · intro t ht
    rw [hf]
    nlinarith [mul_nonneg (sub_nonneg.2 ht.1) (show (0:ℝ) ≤ t - (1-u)/3 by linarith [ht.1])]
  · intro t ht
    rw [hf]
    nlinarith [mul_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 ht.2)]
  · intro t ht
    rw [hf]
    nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (show (0:ℝ) ≤ (1+u)/3 - t by linarith [ht.2])]

/-- Third branch, `1/6 ≤ a ≤ 1/2`. -/
theorem C_branch3 {a : ℝ} (ha6 : 1/6 ≤ a) (ha2 : a ≤ 1/2) :
    C a = (-8*a^2 + 8*a - 1)/24 := by
  rw [C_eq ⟨by linarith, ha2⟩, integral_abs_q_pos ha2, integral_q]
  · ring
  · intro t _
    rw [q_third]
    nlinarith [sq_nonneg (t - 1/3)]

/-- The optimal outer node. -/
def aStar : ℝ := (8 * √14 - 29)/6

/-- The optimal sharp constant. -/
def CStar : ℝ := (3355 - 896 * √14)/648

lemma sqrt14 : √14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)
lemma sqrt14_gt : (3.7416:ℝ) < √14 := Real.lt_sqrt_of_sq_lt (by norm_num)
lemma sqrt14_lt : √14 < 3.7417 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

lemma aStar_eq : aStar = (1 - (4 - √14)^2)/6 := by
  unfold aStar; linear_combination (1/6) * sqrt14

theorem aStar_bounds : (0.1554:ℝ) < aStar ∧ aStar < 0.1557 := by
  unfold aStar; constructor <;> linarith [sqrt14_gt, sqrt14_lt]

theorem C_aStar : C aStar = CStar := by
  have h1 := sqrt14_gt
  have h2 := sqrt14_lt
  rw [C_branch2 (u := 4 - √14) (by linarith) (by linarith) aStar_eq]
  unfold CStar
  have h3 : √14 ^ 3 = 14 * √14 := by rw [pow_succ, sqrt14]
  have h4 : √14 ^ 4 = 196 := by
    rw [show √14 ^ 4 = (√14 ^ 2)^2 by ring, sqrt14]; norm_num
  ring_nf
  rw [h3, h4, sqrt14]
  ring

/-- `aStar` is the unique minimizer over all admissible nodes. -/
theorem CStar_lt {a : ℝ} (ha : a ∈ Icc (0:ℝ) (1/2)) (hne : a ≠ aStar) : CStar < C a := by
  have h1 := sqrt14_gt
  have h2 := sqrt14_lt
  have h0 := sqrt14
  rcases le_total (1/6) a with h6 | h6
  · rw [C_branch3 h6 ha.2]
    unfold CStar
    nlinarith [mul_nonneg (sub_nonneg.2 h6) (sub_nonneg.2 ha.2)]
  · have hs : 0 ≤ 1 - 6*a := by linarith
    set u := √(1 - 6*a) with hu
    have hu0 : 0 ≤ u := Real.sqrt_nonneg _
    have hu2 : u^2 = 1 - 6*a := Real.sq_sqrt hs
    have hau : a = (1 - u^2)/6 := by linarith
    have hu1 : u ≤ 1 := by nlinarith [ha.1]
    rcases le_total (1/2) u with h | h
    · rw [C_branch1 h hu1 hau]
      unfold CStar
      have h3 : 1/4 ≤ u^2 := by nlinarith
      have h4 : 1/8 ≤ u^3 := by nlinarith
      nlinarith [mul_nonneg (show 0 ≤ u^3 by positivity) (sub_nonneg.2 hu1)]
    · rw [C_branch2 hu0 h hau]
      have hne' : u - (4 - √14) ≠ 0 := by
        intro h'
        apply hne
        rw [hau, aStar_eq, sub_eq_zero.1 h']
      have key : (3 - 24*u^2 + 64*u^3 - 6*u^4)/648 - CStar
          = (u - (4 - √14))^2 * ((-6*u^2 + (16 + 12*√14)*u + (16*√14 - 52))/648) := by
        unfold CStar
        have h3 : √14 ^ 3 = 14 * √14 := by rw [pow_succ, sqrt14]
        ring_nf
        simp only [h3, h0]
        ring
      have hpos : 0 < (-6*u^2 + (16 + 12*√14)*u + (16*√14 - 52))/648 := by
        have : 0 ≤ u * √14 := by positivity
        nlinarith [mul_nonneg hu0 (sub_nonneg.2 h)]
      have := mul_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne'))) hpos
      linarith

/-- **TheoremDB P2518.** Among the equal-weight symmetric three-point rules, the node
`(8√14 - 29)/6` is the unique minimizer of the sharp constant, and the minimum is
`(3355 - 896√14)/648`. In every case the sharp constant is attained by a function of the class. -/
theorem theoremdb_P2518 :
    aStar ∈ Icc (0:ℝ) (1/2) ∧ C aStar = CStar ∧
    (∀ a ∈ Icc (0:ℝ) (1/2), IsGreatest (errors (Q a)) (C a)) ∧
    (∀ a ∈ Icc (0:ℝ) (1/2), CStar ≤ C a ∧ (C a = CStar → a = aStar)) := by
  refine ⟨⟨by linarith [aStar_bounds.1], by linarith [aStar_bounds.2]⟩, C_aStar,
    fun a ha => isGreatest_Q ha, fun a ha => ?_⟩
  by_cases h : a = aStar
  · subst h; exact ⟨C_aStar.ge, fun _ => rfl⟩
  · have := CStar_lt ha h
    exact ⟨this.le, fun h' => absurd h' this.ne'⟩

/-! ### Free weights

The statement on the STEMularity map does not say that the three weights are equal. If the weight
`w` of the two outer nodes may be chosen as well, the optimum is a different one. -/

/-- The sharp constant of the rule with weights `w`, `1-2w`, `w` and outer node `a`. -/
def Cw (w a : ℝ) : ℝ := sSup (errors (rule w a))

lemma isGreatest_Cw (w : ℝ) {a : ℝ} (ha : a ∈ Icc (0:ℝ) (1/2)) :
    IsGreatest (errors (rule w a)) (Cw w a) := by
  have h := isGreatest_errors w ha
  unfold Cw
  rwa [h.csSup_eq]

lemma Cw_eq (w : ℝ) {a : ℝ} (ha : a ∈ Icc (0:ℝ) (1/2)) :
    Cw w a = a^3/3 + 2 * ∫ t in a..(1/2:ℝ), |q w a t| := by
  unfold Cw
  rw [(isGreatest_errors w ha).csSup_eq, norm_K _ ha]

/-- The optimal outer node for free weights. -/
def aFree : ℝ := (4 * √3 - 3)/26
/-- The optimal outer weight. -/
def wFree : ℝ := (5 + 2 * √3)/26
/-- The optimal constant for free weights. -/
def CFree : ℝ := (19 - 8 * √3)/1352

lemma sqrt3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
lemma sqrt3_gt : (1.732:ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
lemma sqrt3_lt : √3 < 1.7321 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

/-- Chebyshev's sign pattern on `[a,1/2]` removes the weight from the lower bound. -/
lemma signed_integral (w a : ℝ) :
    (∫ t in a..(a + (1/2 - a)/4), q w a t) - (∫ t in (a + (1/2 - a)/4)..(a + 3*(1/2 - a)/4), q w a t)
      + (∫ t in (a + 3*(1/2 - a)/4)..(1/2:ℝ), q w a t) = (1/2 - a)^3/32 := by
  rw [integral_q, integral_q, integral_q]; ring

lemma lower_integral (w : ℝ) {a : ℝ} (ha : a ≤ 1/2) :
    (1/2 - a)^3/32 ≤ ∫ t in a..(1/2:ℝ), |q w a t| ∧
    ((∫ t in a..(1/2:ℝ), |q w a t|) = (1/2 - a)^3/32 → a < 1/2 → q w a (a + (1/2 - a)/4) = 0) := by
  set p := a + (1/2 - a)/4 with hp
  set r := a + 3*(1/2 - a)/4 with hr
  have hap : a ≤ p := by linarith
  have hpr : p ≤ r := by linarith
  have hrh : r ≤ 1/2 := by linarith
  have cq := continuous_q w a
  have hs := signed_integral w a
  rw [← hp, ← hr] at hs
  have i : ∀ x y, IntervalIntegrable (q w a) volume x y := fun x y => cq.intervalIntegrable x y
  have ia : ∀ x y, IntervalIntegrable (fun t => |q w a t|) volume x y :=
    fun x y => cq.abs.intervalIntegrable x y
  have e1 : 0 ≤ ∫ t in a..p, (|q w a t| - q w a t) :=
    integral_nonneg hap fun t _ => sub_nonneg.2 (le_abs_self _)
  have e2 : 0 ≤ ∫ t in p..r, (|q w a t| + q w a t) :=
    integral_nonneg hpr fun t _ => by linarith [neg_abs_le (q w a t)]
  have e3 : 0 ≤ ∫ t in r..(1/2), (|q w a t| - q w a t) :=
    integral_nonneg hrh fun t _ => sub_nonneg.2 (le_abs_self _)
  have f1 := integral_sub (ia a p) (i a p)
  have f2 := integral_add (ia p r) (i p r)
  have f3 := integral_sub (ia r (1/2)) (i r (1/2))
  have hsplit : ∫ t in a..(1/2:ℝ), |q w a t|
      = (∫ t in a..p, |q w a t|) + ((∫ t in p..r, |q w a t|) + ∫ t in r..(1/2), |q w a t|) := by
    rw [abs_q_split w a a p (1/2), abs_q_split w a p r (1/2)]
  constructor
  · linarith
  · intro heq hlt
    by_contra hne
    have hap' : a < p := by linarith
    have hpr' : p < r := by linarith
    rcases lt_or_gt_of_ne hne with h | h
    · have : 0 < ∫ t in a..p, (|q w a t| - q w a t) :=
        integral_pos hap' (cq.abs.sub cq).continuousOn
          (fun t _ => sub_nonneg.2 (le_abs_self _))
          ⟨p, ⟨hap, le_refl p⟩, by linarith [abs_pos.2 hne]⟩
      linarith
    · have : 0 < ∫ t in p..r, (|q w a t| + q w a t) :=
        integral_pos hpr' (cq.abs.add cq).continuousOn
          (fun t _ => by linarith [neg_abs_le (q w a t)])
          ⟨p, ⟨le_refl p, hpr⟩, by linarith [abs_pos.2 hne]⟩
      linarith

lemma cubic_identity (a : ℝ) : a^3/3 + 2 * ((1/2 - a)^3/32) - CFree
    = (a - aFree)^2 * (13/48 * (a + (3 + 8 * √3)/26)) := by
  unfold CFree aFree
  have h3 : √3 ^ 3 = 3 * √3 := by rw [pow_succ, sqrt3]
  ring_nf
  simp only [h3, sqrt3]
  ring

theorem Cw_free : Cw wFree aFree = CFree := by
  have h1 := sqrt3_gt
  have h2 := sqrt3_lt
  have h0 := sqrt3
  have ha : aFree ∈ Icc (0:ℝ) (1/2) := by unfold aFree; constructor <;> linarith
  have hf : ∀ t, q wFree aFree t
      = (t - (aFree + (1/2 - aFree)/4)) * (t - (aFree + 3*(1/2 - aFree)/4)) / 2 := fun t => by
    unfold q wFree aFree
    ring_nf
    simp only [h0]
    ring
  have hs := signed_integral wFree aFree
  set p := aFree + (1/2 - aFree)/4 with hp
  set r := aFree + 3*(1/2 - aFree)/4 with hr
  have hah := ha.2
  have hap : aFree ≤ p := by linarith
  have hpr : p ≤ r := by linarith
  have hrh : r ≤ 1/2 := by linarith
  have hi := cubic_identity aFree
  rw [sub_self] at hi
  rw [Cw_eq _ ha, abs_q_split _ _ aFree p (1/2), abs_q_split _ _ p r (1/2),
    integral_abs_q_pos hap, integral_abs_q_neg hpr, integral_abs_q_pos hrh]
  · linarith
  · intro t ht
    rw [hf]
    nlinarith [mul_nonneg (sub_nonneg.2 ht.1) (show (0:ℝ) ≤ t - p by linarith [ht.1])]
  · intro t ht
    rw [hf]
    nlinarith [mul_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 ht.2)]
  · intro t ht
    rw [hf]
    nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (show (0:ℝ) ≤ r - t by linarith [ht.2])]

/-- **Free weights.** Among all symmetric three-point rules with weights `w`, `1-2w`, `w` the unique
best rule has outer node `(4√3 - 3)/26` and outer weight `(5 + 2√3)/26`; its sharp constant is
`(19 - 8√3)/1352`. -/
theorem free_weights_optimum :
    aFree ∈ Icc (0:ℝ) (1/2) ∧ Cw wFree aFree = CFree ∧
    (∀ w, ∀ a ∈ Icc (0:ℝ) (1/2), IsGreatest (errors (rule w a)) (Cw w a)) ∧
    (∀ w, ∀ a ∈ Icc (0:ℝ) (1/2), CFree ≤ Cw w a ∧ (Cw w a = CFree → a = aFree ∧ w = wFree)) := by
  have h1 := sqrt3_gt
  have h2 := sqrt3_lt
  have haF : aFree ∈ Icc (0:ℝ) (1/2) := by unfold aFree; constructor <;> linarith
  refine ⟨haF, Cw_free, fun w a ha => isGreatest_Cw w ha, fun w a ha => ?_⟩
  obtain ⟨l1, l2⟩ := lower_integral w ha.2
  have hi := cubic_identity a
  have hpos : 0 < 13/48 * (a + (3 + 8 * √3)/26) := by nlinarith [ha.1]
  have hnn : 0 ≤ (a - aFree)^2 * (13/48 * (a + (3 + 8 * √3)/26)) :=
    mul_nonneg (sq_nonneg _) hpos.le
  rw [Cw_eq w ha]
  refine ⟨by linarith, fun heq => ?_⟩
  have h3 : (a - aFree)^2 * (13/48 * (a + (3 + 8 * √3)/26)) = 0 := by linarith
  have ha' : a = aFree := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 h)
    · exact absurd h hpos.ne'
  refine ⟨ha', ?_⟩
  have hlt : a < 1/2 := by rw [ha']; unfold aFree; linarith
  have hz := l2 (by linarith) hlt
  rw [ha'] at hz
  unfold q at hz
  have hne : (1/2 - aFree)/4 ≠ 0 := by unfold aFree; intro h; linarith
  have hw : (w - wFree) * ((1/2 - aFree)/4) = 0 := by
    have hF : (aFree + (1/2 - aFree)/4)^2/2 = wFree * ((1/2 - aFree)/4) := by
      unfold aFree wFree
      linear_combination (1/104) * sqrt3
    linarith
  rcases mul_eq_zero.1 hw with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h hne

/-- The best rule with free weights is strictly better than the best equal-weight rule. -/
theorem CFree_lt_CStar : CFree < CStar := by
  have h1 : (1.73205:ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √14 < 3.741658 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold CFree CStar; linarith

/-- Constant functions belong to the class. -/
lemma const_mem (c : ℝ) : (fun _ : ℝ => c) ∈ UnitClass := by
  refine ⟨continuousOn_const, fun _ => 0, aestronglyMeasurable_const,
    Filter.Eventually.of_forall fun _ => by simp, fun φ hφ => ?_⟩
  have h' := hφ.deriv'
  rw [intervalIntegral.integral_const_mul, integral_eq_sub_of_hasDerivAt
    (fun x _ => h'.hasDerivAt x) (h'.contDiff_deriv.continuous.intervalIntegrable _ _),
    h'.eq_zero (x := 1) (by simp), h'.eq_zero (x := 0) (by simp)]
  simp

/-- If the three weights do not add up to one, no finite constant exists. So fixing the middle
weight as `1 - 2w` loses nothing. -/
theorem not_bddAbove_of_weights {w v a : ℝ} (h : 2*w + v ≠ 1) :
    ¬ BddAbove (errors fun f => w * f a + v * f (1/2) + w * f (1 - a)) := by
  rintro ⟨B, hB⟩
  have h0 : 0 < |1 - (2*w + v)| := abs_pos.2 (sub_ne_zero.2 (Ne.symm h))
  set c := (|B| + 1) / |1 - (2*w + v)| with hc
  have hc0 : 0 ≤ c := by positivity
  have := hB ⟨_, const_mem c, rfl⟩
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at this
  rw [show c - (w * c + v * c + w * c) = c * (1 - (2*w + v)) by ring, abs_mul, abs_of_nonneg hc0,
    hc, div_mul_cancel₀ _ h0.ne'] at this
  linarith [le_abs_self B]

end ThreePointQuadrature
