/-
Arnold's Problems, item 1997-3 (A. A. Agrachev, M. Ya. Zhitomirskii).

A 1-form on the plane is a map from points to linear functionals. The file refutes the
statement "if alpha does not vanish on the boundary circle, is zero on the vectors tangent to
the circle, and d alpha = alpha ∧ beta on the closed unit disk, then d beta vanishes somewhere
in the disk", in the real-analytic (hence also the smooth) category.
-/
module

public import Mathlib

@[expose] public section

namespace Arnold1997_3

/-- The plane, with coordinates `p.1 = x` and `p.2 = y`. -/
abbrev Plane := ℝ × ℝ

/-- A differential 1-form on the plane. -/
abbrev OneForm := Plane → (Plane →L[ℝ] ℝ)

/-- The exterior derivative of a 1-form, evaluated on two constant vectors. -/
noncomputable def d (α : OneForm) (p u v : Plane) : ℝ :=
  fderiv ℝ α p u v - fderiv ℝ α p v u

/-- The wedge product of two 1-forms, evaluated on two vectors. -/
def wedge (α β : OneForm) (p u v : Plane) : ℝ := α p u * β p v - α p v * β p u

/-- The closed unit disk. -/
def disk : Set Plane := {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1}

/-- The unit circle, the boundary of the disk. -/
def circle : Set Plane := {p | p.1 ^ 2 + p.2 ^ 2 = 1}

/-- The vector tangent to the circle at `p` (rotation of `p` by a quarter turn). -/
def tangent (p : Plane) : Plane := (-p.2, p.1)

/-- The claim for the disk for forms of class `C^n` (`n = ∞`: smooth, `n = ⊤`: real-analytic),
main reading: `α ≠ 0` at every boundary point and `α` is zero on the vectors tangent to the
boundary. -/
def DiskClaim (n : WithTop ℕ∞) : Prop :=
  ∀ α β : OneForm, ContDiff ℝ n α → ContDiff ℝ n β →
    (∀ p ∈ circle, α p ≠ 0) → (∀ p ∈ circle, α p (tangent p) = 0) →
    (∀ p ∈ disk, ∀ u v, d α p u v = wedge α β p u v) →
    ∃ p ∈ disk, ∀ u v, d β p u v = 0

/-- The other reading of "nondegenerate on the boundary": the restriction of `α` to the boundary
circle does not vanish. -/
def DiskClaimTransverse (n : WithTop ℕ∞) : Prop :=
  ∀ α β : OneForm, ContDiff ℝ n α → ContDiff ℝ n β →
    (∀ p ∈ circle, α p (tangent p) ≠ 0) →
    (∀ p ∈ disk, ∀ u v, d α p u v = wedge α β p u v) →
    ∃ p ∈ disk, ∀ u v, d β p u v = 0

/-- The 1-form `f dx + g dy`. -/
noncomputable def mk (f g : Plane → ℝ) : OneForm := fun p =>
  f p • ContinuousLinearMap.fst ℝ ℝ ℝ + g p • ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp] lemma mk_apply (f g : Plane → ℝ) (p u : Plane) :
    mk f g p u = f p * u.1 + g p * u.2 := by simp [mk]

lemma contDiff_mk {f g : Plane → ℝ} (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) :
    ContDiff ℝ ⊤ (mk f g) :=
  (hf.smul contDiff_const).add (hg.smul contDiff_const)

/-- `d (f dx + g dy) = (g_x - f_y) dx ∧ dy`. -/
lemma d_mk {f g : Plane → ℝ} {fx fy gx gy : ℝ} {p : Plane}
    (hf : HasFDerivAt f (fx • ContinuousLinearMap.fst ℝ ℝ ℝ + fy • ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    (hg : HasFDerivAt g (gx • ContinuousLinearMap.fst ℝ ℝ ℝ + gy • ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    (u v : Plane) : d (mk f g) p u v = (gx - fy) * (u.1 * v.2 - u.2 * v.1) := by
  have h := (hf.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
    (hg.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have h' : fderiv ℝ (mk f g) p = _ := h.fderiv
  simp only [d, h']
  simp
  ring

lemma hx (p : Plane) : HasFDerivAt (fun q : Plane => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
  hasFDerivAt_fst
lemma hy (p : Plane) : HasFDerivAt (fun q : Plane => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
  hasFDerivAt_snd

/-! ### The counterexample

With `s = x² + y²`:
`α = (s - 1/2)(x dx + y dy) - s (1 - s²)/8 (x dy - y dx)` and
`β = - 8/(1 + s) (x dx + y dy) + (x dy - y dx)`. -/

noncomputable def A₁ (p : Plane) : ℝ :=
  (p.1 ^ 2 + p.2 ^ 2 - 1 / 2) * p.1 + (p.1 ^ 2 + p.2 ^ 2) * (1 - (p.1 ^ 2 + p.2 ^ 2) ^ 2) / 8 * p.2
noncomputable def A₂ (p : Plane) : ℝ :=
  (p.1 ^ 2 + p.2 ^ 2 - 1 / 2) * p.2 - (p.1 ^ 2 + p.2 ^ 2) * (1 - (p.1 ^ 2 + p.2 ^ 2) ^ 2) / 8 * p.1
noncomputable def B₁ (p : Plane) : ℝ := -8 * p.1 / (1 + (p.1 ^ 2 + p.2 ^ 2)) - p.2
noncomputable def B₂ (p : Plane) : ℝ := -8 * p.2 / (1 + (p.1 ^ 2 + p.2 ^ 2)) + p.1

noncomputable def α₀ : OneForm := mk A₁ A₂
noncomputable def β₀ : OneForm := mk B₁ B₂

lemma den_ne (p : Plane) : (1 + (p.1 ^ 2 + p.2 ^ 2)) ≠ 0 := by positivity

lemma smooth_α₀ : ContDiff ℝ ⊤ α₀ := by
  refine contDiff_mk ?_ ?_
  · unfold A₁; fun_prop
  · unfold A₂; fun_prop

lemma smooth_β₀ : ContDiff ℝ ⊤ β₀ := by
  refine contDiff_mk ?_ ?_
  · unfold B₁
    exact ((contDiff_const.mul contDiff_fst).div (by fun_prop) den_ne).sub contDiff_snd
  · unfold B₂
    exact ((contDiff_const.mul contDiff_snd).div (by fun_prop) den_ne).add contDiff_fst

/-- `s = x² + y²` and its derivative. -/
lemma hs (p : Plane) : HasFDerivAt (fun q : Plane => q.1 ^ 2 + q.2 ^ 2)
    ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h := ((hx p).pow 2).add ((hy p).pow 2)
  exact h.congr_fderiv (by ext <;> simp)

lemma dA₁ (p : Plane) : HasFDerivAt A₁
    ((2 * p.1 * p.1 + (p.1 ^ 2 + p.2 ^ 2 - 1 / 2)
        + (1 - 3 * (p.1 ^ 2 + p.2 ^ 2) ^ 2) / 8 * (2 * p.1) * p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ
      + (2 * p.2 * p.1 + (1 - 3 * (p.1 ^ 2 + p.2 ^ 2) ^ 2) / 8 * (2 * p.2) * p.2
        + (p.1 ^ 2 + p.2 ^ 2) * (1 - (p.1 ^ 2 + p.2 ^ 2) ^ 2) / 8) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h := (((hs p).sub_const (1 / 2)).mul (hx p)).add
    ((((hs p).mul (((hs p).pow 2).const_sub 1)).mul_const (1 / 8)).mul (hy p))
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
  · ext <;> simp <;> ring
  · simp only [Pi.add_apply, Pi.mul_apply, A₁]; ring

lemma dA₂ (p : Plane) : HasFDerivAt A₂
    ((2 * p.1 * p.2 - (1 - 3 * (p.1 ^ 2 + p.2 ^ 2) ^ 2) / 8 * (2 * p.1) * p.1
        - (p.1 ^ 2 + p.2 ^ 2) * (1 - (p.1 ^ 2 + p.2 ^ 2) ^ 2) / 8) • ContinuousLinearMap.fst ℝ ℝ ℝ
      + (2 * p.2 * p.2 + (p.1 ^ 2 + p.2 ^ 2 - 1 / 2)
        - (1 - 3 * (p.1 ^ 2 + p.2 ^ 2) ^ 2) / 8 * (2 * p.2) * p.1) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h := (((hs p).sub_const (1 / 2)).mul (hy p)).sub
    ((((hs p).mul (((hs p).pow 2).const_sub 1)).mul_const (1 / 8)).mul (hx p))
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
  · ext <;> simp <;> ring
  · simp only [Pi.sub_apply, Pi.mul_apply, A₂]; ring

lemma hinv {c : ℝ} (p : Plane) (hc : c + (p.1 ^ 2 + p.2 ^ 2) ≠ 0) :
    HasFDerivAt (fun q : Plane => (c + (q.1 ^ 2 + q.2 ^ 2))⁻¹)
    ((-(2 * p.1) / (c + (p.1 ^ 2 + p.2 ^ 2)) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ
      + (-(2 * p.2) / (c + (p.1 ^ 2 + p.2 ^ 2)) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h := (hasDerivAt_inv hc).comp_hasFDerivAt p ((hs p).const_add c)
  refine h.congr_fderiv ?_
  ext <;> simp <;> ring

lemma dB₁ (p : Plane) : HasFDerivAt B₁
    ((16 * p.1 * p.1 / (1 + (p.1 ^ 2 + p.2 ^ 2)) ^ 2 - 8 * (1 + (p.1 ^ 2 + p.2 ^ 2))⁻¹) •
        ContinuousLinearMap.fst ℝ ℝ ℝ
      + (16 * p.1 * p.2 / (1 + (p.1 ^ 2 + p.2 ^ 2)) ^ 2 - 1) •
        ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h := (((hx p).const_mul (-8)).mul (hinv p (den_ne p))).sub (hy p)
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
  · ext <;> simp <;> ring
  · simp only [Pi.sub_apply, Pi.mul_apply, B₁]; ring

lemma dB₂ (p : Plane) : HasFDerivAt B₂
    ((16 * p.1 * p.2 / (1 + (p.1 ^ 2 + p.2 ^ 2)) ^ 2 + 1) • ContinuousLinearMap.fst ℝ ℝ ℝ
      + (16 * p.2 * p.2 / (1 + (p.1 ^ 2 + p.2 ^ 2)) ^ 2 - 8 * (1 + (p.1 ^ 2 + p.2 ^ 2))⁻¹) •
        ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h := (((hy p).const_mul (-8)).mul (hinv p (den_ne p))).add (hx p)
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
  · ext <;> simp <;> ring
  · simp only [Pi.add_apply, Pi.mul_apply, B₂]; ring

/-- `dβ₀ = 2 dx ∧ dy` everywhere. -/
theorem d_β₀ (p u v : Plane) : d β₀ p u v = 2 * (u.1 * v.2 - u.2 * v.1) := by
  rw [β₀, d_mk (dB₁ p) (dB₂ p)]; ring

/-- `dα₀ = α₀ ∧ β₀` on the whole plane. -/
theorem d_α₀ (p u v : Plane) : d α₀ p u v = wedge α₀ β₀ p u v := by
  rw [α₀, d_mk (dA₁ p) (dA₂ p)]
  have h := den_ne p
  simp only [wedge, β₀, mk_apply, A₁, A₂, B₁, B₂]
  field_simp
  ring

/-- `α₀` is zero on the vectors tangent to the unit circle. -/
theorem α₀_tangent (p : Plane) (hp : p ∈ circle) : α₀ p (tangent p) = 0 := by
  have h : p.1 ^ 2 + p.2 ^ 2 = 1 := hp
  simp only [α₀, mk_apply, tangent, A₁, A₂, h]; ring

/-- On the outward normal of the unit circle `α₀` takes the value `1/2`. -/
theorem α₀_radial (p : Plane) (hp : p ∈ circle) : α₀ p p = 1 / 2 := by
  have h : p.1 ^ 2 + p.2 ^ 2 = 1 := hp
  simp only [α₀, mk_apply, A₁, A₂, h]; linear_combination (1 / 2) * h

/-- In the whole disk `α₀` is zero at the centre only. -/
theorem α₀_zero (p : Plane) (hp : p ∈ disk) : α₀ p = 0 ↔ p = 0 := by
  have hs1 : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hp
  constructor
  · intro h0
    have h1 : α₀ p p = 0 := by rw [h0]; rfl
    have h2 : α₀ p (tangent p) = 0 := by rw [h0]; rfl
    simp only [α₀, mk_apply, tangent, A₁, A₂] at h1 h2
    have h1' : (p.1 ^ 2 + p.2 ^ 2) * (p.1 ^ 2 + p.2 ^ 2 - 1 / 2) = 0 := by linear_combination h1
    have h2' : (p.1 ^ 2 + p.2 ^ 2) ^ 2 * (1 - (p.1 ^ 2 + p.2 ^ 2) ^ 2) = 0 := by
      linear_combination (-8) * h2
    have hs0 : p.1 ^ 2 + p.2 ^ 2 = 0 := by
      rcases mul_eq_zero.mp h1' with h | h
      · exact h
      · have h3 : p.1 ^ 2 + p.2 ^ 2 = 1 / 2 := by linarith
        rw [h3] at h2'; norm_num at h2'
    have hx0 : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    have hy0 : p.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    exact Prod.ext hx0 hy0
  · rintro rfl
    ext <;> simp [α₀, A₁, A₂]

/-- **The claim for the disk is false**, in every smoothness class, analytic forms included. -/
theorem not_diskClaim (n : WithTop ℕ∞) : ¬ DiskClaim n := by
  intro H
  obtain ⟨p, -, hp⟩ := H α₀ β₀ (smooth_α₀.of_le le_top) (smooth_β₀.of_le le_top)
    (fun p hp h0 => by have := α₀_radial p hp; simp [h0] at this)
    α₀_tangent (fun p _ u v => d_α₀ p u v)
  have := hp (1, 0) (0, 1)
  rw [d_β₀] at this
  norm_num at this

/-! ### The other reading: `α = x dx + y dy + (s/4)(x dy - y dx)`, `β = x dy - y dx` -/

noncomputable def α₁ : OneForm :=
  mk (fun p => p.1 - (p.1 ^ 2 + p.2 ^ 2) / 4 * p.2) (fun p => p.2 + (p.1 ^ 2 + p.2 ^ 2) / 4 * p.1)
noncomputable def β₁ : OneForm := mk (fun p => -p.2) (fun p => p.1)

theorem d_β₁ (p u v : Plane) : d β₁ p u v = 2 * (u.1 * v.2 - u.2 * v.1) := by
  have h1 : HasFDerivAt (fun q : Plane => -q.2) ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ
      + (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := (hy p).neg.congr_fderiv (by ext <;> simp)
  have h2 : HasFDerivAt (fun q : Plane => q.1) ((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ
      + (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := (hx p).congr_fderiv (by ext <;> simp)
  rw [β₁, d_mk h1 h2]; ring

theorem d_α₁ (p u v : Plane) : d α₁ p u v = wedge α₁ β₁ p u v := by
  have h1 : HasFDerivAt (fun q : Plane => q.1 - (q.1 ^ 2 + q.2 ^ 2) / 4 * q.2)
      ((1 - p.1 * p.2 / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ
      + (-(p.2 * p.2 / 2) - (p.1 ^ 2 + p.2 ^ 2) / 4) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h := (hx p).sub (((hs p).mul_const (1 / 4)).mul (hy p))
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
    · ext <;> simp <;> ring
    · simp only [Pi.sub_apply, Pi.mul_apply]; ring
  have h2 : HasFDerivAt (fun q : Plane => q.2 + (q.1 ^ 2 + q.2 ^ 2) / 4 * q.1)
      ((p.1 * p.1 / 2 + (p.1 ^ 2 + p.2 ^ 2) / 4) • ContinuousLinearMap.fst ℝ ℝ ℝ
      + (1 + p.1 * p.2 / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h := (hy p).add (((hs p).mul_const (1 / 4)).mul (hx p))
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
    · ext <;> simp <;> ring
    · simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [α₁, d_mk h1 h2]
  simp only [wedge, β₁, mk_apply]
  ring

/-- The claim is also false when "nondegenerate on the boundary" means that the restriction of
`α` to the boundary circle has no zeros. -/
theorem not_diskClaimTransverse (n : WithTop ℕ∞) : ¬ DiskClaimTransverse n := by
  intro H
  obtain ⟨p, -, hp⟩ := H α₁ β₁ ((contDiff_mk (by fun_prop) (by fun_prop)).of_le le_top)
    ((contDiff_mk (by fun_prop) (by fun_prop)).of_le le_top)
    (fun p hp => by
      have h : p.1 ^ 2 + p.2 ^ 2 = 1 := hp
      have : α₁ p (tangent p) = 1 / 4 := by
        simp only [α₁, mk_apply, tangent, h]; linear_combination (1 / 4) * h
      rw [this]; norm_num)
    (fun p _ u v => d_α₁ p u v)
  have := hp (1, 0) (0, 1)
  rw [d_β₁] at this
  norm_num at this

/-! ### An annulus, `1 ≤ x² + y² ≤ 2`

`α = (6 - 4 s)(x dx + y dy) + (s - 1)(2 - s)(x dy - y dx)`,
`β = -(2/s)(x dx + y dy) + (x dy - y dx)`. -/

noncomputable def α₂ : OneForm := mk
  (fun p => (6 - 4 * (p.1 ^ 2 + p.2 ^ 2)) * p.1
    - (p.1 ^ 2 + p.2 ^ 2 - 1) * (2 - (p.1 ^ 2 + p.2 ^ 2)) * p.2)
  (fun p => (6 - 4 * (p.1 ^ 2 + p.2 ^ 2)) * p.2
    + (p.1 ^ 2 + p.2 ^ 2 - 1) * (2 - (p.1 ^ 2 + p.2 ^ 2)) * p.1)
noncomputable def β₂ : OneForm := mk
  (fun p => -2 * p.1 * (0 + (p.1 ^ 2 + p.2 ^ 2))⁻¹ - p.2)
  (fun p => -2 * p.2 * (0 + (p.1 ^ 2 + p.2 ^ 2))⁻¹ + p.1)

lemma d_β₂ (p u v : Plane) (hp : 0 + (p.1 ^ 2 + p.2 ^ 2) ≠ 0) :
    d β₂ p u v = 2 * (u.1 * v.2 - u.2 * v.1) := by
  have h1 := (((hx p).const_mul (-2)).mul (hinv p hp)).sub (hy p)
  have h2 := (((hy p).const_mul (-2)).mul (hinv p hp)).add (hx p)
  have h1' : HasFDerivAt (fun q : Plane => -2 * q.1 * (0 + (q.1 ^ 2 + q.2 ^ 2))⁻¹ - q.2)
      ((4 * p.1 * p.1 / (0 + (p.1 ^ 2 + p.2 ^ 2)) ^ 2 - 2 * (0 + (p.1 ^ 2 + p.2 ^ 2))⁻¹) •
        ContinuousLinearMap.fst ℝ ℝ ℝ
      + (4 * p.1 * p.2 / (0 + (p.1 ^ 2 + p.2 ^ 2)) ^ 2 - 1) •
        ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    h1.congr_fderiv (by ext <;> simp <;> ring)
  have h2' : HasFDerivAt (fun q : Plane => -2 * q.2 * (0 + (q.1 ^ 2 + q.2 ^ 2))⁻¹ + q.1)
      ((4 * p.1 * p.2 / (0 + (p.1 ^ 2 + p.2 ^ 2)) ^ 2 + 1) • ContinuousLinearMap.fst ℝ ℝ ℝ
      + (4 * p.2 * p.2 / (0 + (p.1 ^ 2 + p.2 ^ 2)) ^ 2 - 2 * (0 + (p.1 ^ 2 + p.2 ^ 2))⁻¹) •
        ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    h2.congr_fderiv (by ext <;> simp <;> ring)
  rw [β₂, d_mk h1' h2']; ring

lemma d_α₂ (p u v : Plane) (hp : 0 + (p.1 ^ 2 + p.2 ^ 2) ≠ 0) :
    d α₂ p u v = wedge α₂ β₂ p u v := by
  have hA := ((hs p).const_mul 4).const_sub 6
  have hB := ((hs p).sub_const 1).mul ((hs p).const_sub 2)
  have h1 : HasFDerivAt (fun q : Plane => (6 - 4 * (q.1 ^ 2 + q.2 ^ 2)) * q.1
        - (q.1 ^ 2 + q.2 ^ 2 - 1) * (2 - (q.1 ^ 2 + q.2 ^ 2)) * q.2)
      ((-(8 * p.1 * p.1) + (6 - 4 * (p.1 ^ 2 + p.2 ^ 2))
          - (3 - 2 * (p.1 ^ 2 + p.2 ^ 2)) * (2 * p.1) * p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ
        + (-(8 * p.2 * p.1) - (3 - 2 * (p.1 ^ 2 + p.2 ^ 2)) * (2 * p.2) * p.2
          - (p.1 ^ 2 + p.2 ^ 2 - 1) * (2 - (p.1 ^ 2 + p.2 ^ 2))) •
            ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    ((hA.mul (hx p)).sub (hB.mul (hy p))).congr_fderiv (by ext <;> simp <;> ring)
  have h2 : HasFDerivAt (fun q : Plane => (6 - 4 * (q.1 ^ 2 + q.2 ^ 2)) * q.2
        + (q.1 ^ 2 + q.2 ^ 2 - 1) * (2 - (q.1 ^ 2 + q.2 ^ 2)) * q.1)
      ((-(8 * p.1 * p.2) + (3 - 2 * (p.1 ^ 2 + p.2 ^ 2)) * (2 * p.1) * p.1
          + (p.1 ^ 2 + p.2 ^ 2 - 1) * (2 - (p.1 ^ 2 + p.2 ^ 2))) • ContinuousLinearMap.fst ℝ ℝ ℝ
        + (-(8 * p.2 * p.2) + (6 - 4 * (p.1 ^ 2 + p.2 ^ 2))
          + (3 - 2 * (p.1 ^ 2 + p.2 ^ 2)) * (2 * p.2) * p.1) •
            ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    ((hA.mul (hy p)).add (hB.mul (hx p))).congr_fderiv (by ext <;> simp <;> ring)
  rw [α₂, d_mk h1 h2]
  simp only [wedge, β₂, mk_apply]
  field_simp
  ring

/-- On the annulus `1 ≤ x² + y² ≤ 2` there are analytic forms with all the required properties
and with `dβ = 2 dx ∧ dy`, so the statement also fails there. -/
theorem annulus_example : ∃ α β : OneForm,
    ContDiffOn ℝ ⊤ α {p | p ≠ 0} ∧ ContDiffOn ℝ ⊤ β {p | p ≠ 0} ∧
    (∀ p : Plane, p.1 ^ 2 + p.2 ^ 2 = 1 ∨ p.1 ^ 2 + p.2 ^ 2 = 2 →
      α p ≠ 0 ∧ α p (tangent p) = 0) ∧
    (∀ p : Plane, 1 ≤ p.1 ^ 2 + p.2 ^ 2 → p.1 ^ 2 + p.2 ^ 2 ≤ 2 → ∀ u v,
      d α p u v = wedge α β p u v ∧ d β p u v = 2 * (u.1 * v.2 - u.2 * v.1)) := by
  have hne : ∀ p ∈ {p : Plane | p ≠ 0}, 0 + (p.1 ^ 2 + p.2 ^ 2) ≠ 0 := by
    intro p hp h
    apply hp
    have h1 : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    have h2 : p.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    exact Prod.ext h1 h2
  refine ⟨α₂, β₂, (contDiff_mk (by fun_prop) (by fun_prop)).contDiffOn, ?_, ?_, ?_⟩
  · have hi : ContDiffOn ℝ ⊤ (fun p : Plane => (0 + (p.1 ^ 2 + p.2 ^ 2))⁻¹) {p | p ≠ 0} :=
      ContDiffOn.inv (by fun_prop) hne
    have h1 : ContDiffOn ℝ ⊤ (fun p : Plane => -2 * p.1 * (0 + (p.1 ^ 2 + p.2 ^ 2))⁻¹ - p.2)
        {p | p ≠ 0} := (ContDiffOn.mul (by fun_prop) hi).sub (by fun_prop)
    have h2 : ContDiffOn ℝ ⊤ (fun p : Plane => -2 * p.2 * (0 + (p.1 ^ 2 + p.2 ^ 2))⁻¹ + p.1)
        {p | p ≠ 0} := (ContDiffOn.mul (by fun_prop) hi).add (by fun_prop)
    exact (h1.smul contDiffOn_const).add (h2.smul contDiffOn_const)
  · rintro p hp
    constructor
    · intro h0
      have h1 : α₂ p p = 0 := by rw [h0]; rfl
      simp only [α₂, mk_apply] at h1
      have h2 : (6 - 4 * (p.1 ^ 2 + p.2 ^ 2)) * (p.1 ^ 2 + p.2 ^ 2) = 0 := by
        linear_combination h1
      rcases hp with h | h <;> rw [h] at h2 <;> norm_num at h2
    · have h2 : α₂ p (tangent p) = (p.1 ^ 2 + p.2 ^ 2 - 1) * (2 - (p.1 ^ 2 + p.2 ^ 2))
          * (p.1 ^ 2 + p.2 ^ 2) := by
        simp only [α₂, mk_apply, tangent]; ring
      rw [h2]
      rcases hp with h | h <;> rw [h] <;> norm_num
  · intro p h1 _ u v
    have hp : 0 + (p.1 ^ 2 + p.2 ^ 2) ≠ 0 := by linarith
    exact ⟨d_α₂ p u v hp, d_β₂ p u v hp⟩

end Arnold1997_3
