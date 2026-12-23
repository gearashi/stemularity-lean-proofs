module

public import Kourovka1994.Defs

@[expose] public section

/-!
# The divisibility obstruction in the ring of Laurent polynomials in two variables
-/

namespace Kourovka1994

/-- A commutative domain with two units `X`, `Y`, enough evaluations to `ℚ`, and an augmentation
to `ℤ`. Laurent polynomials in two variables over `ℤ` are the intended example. -/
structure TwoUnits (R : Type) [CommRing R] [IsDomain R] where
  X : Rˣ
  Y : Rˣ
  ev : ℚˣ → ℚˣ → R →+* ℚ
  ev_X : ∀ x y, ev x y X = x
  ev_Y : ∀ x y, ev x y Y = y
  ε : R →+* ℤ
  ε_X : ε X = 1
  ε_Y : ε Y = 1

open LaurentPolynomial in
/-- Laurent polynomials in two variables over the integers. -/
noncomputable def laurentTwoUnits : TwoUnits (LaurentPolynomial (LaurentPolynomial ℤ)) where
  X := Units.map (C : LaurentPolynomial ℤ →+* _).toMonoidHom
    ⟨T 1, T (-1), by rw [← T_add]; simp, by rw [← T_add]; simp⟩
  Y := ⟨T 1, T (-1), by rw [← T_add]; simp, by rw [← T_add]; simp⟩
  ev x y := eval₂ (eval₂ (Int.castRingHom ℚ) x) y
  ev_X x y := by
    change eval₂ (eval₂ (Int.castRingHom ℚ) x) y (C (T 1)) = x
    rw [eval₂_C, eval₂_T]; simp
  ev_Y x y := by
    change eval₂ (eval₂ (Int.castRingHom ℚ) x) y (T 1) = y
    rw [eval₂_T]; simp
  ε := eval₂ (eval₂ (RingHom.id ℤ) 1) 1
  ε_X := by
    change eval₂ (eval₂ (RingHom.id ℤ) 1) 1 (C (T 1)) = 1
    rw [eval₂_C, eval₂_T]; simp
  ε_Y := by
    change eval₂ (eval₂ (RingHom.id ℤ) 1) 1 (T 1) = 1
    rw [eval₂_T]; simp

namespace TwoUnits

variable {R : Type} [CommRing R] [IsDomain R] (L : TwoUnits R)

/-- The monomial `X ^ i * Y ^ j`. -/
def mon (i j : ℤ) : Rˣ := L.X ^ i * L.Y ^ j

theorem ev_mon (x y : ℚˣ) (i j : ℤ) : L.ev x y (L.mon i j) = ((x ^ i * y ^ j : ℚˣ) : ℚ) := by
  have hX : Units.map (L.ev x y).toMonoidHom L.X = x := Units.ext (L.ev_X x y)
  have hY : Units.map (L.ev x y).toMonoidHom L.Y = y := Units.ext (L.ev_Y x y)
  have : Units.map (L.ev x y).toMonoidHom (L.mon i j) = x ^ i * y ^ j := by
    rw [mon, map_mul, map_zpow, map_zpow, hX, hY]
  exact congrArg Units.val this

theorem ε_mon (i j : ℤ) : L.ε (L.mon i j) = 1 := by
  have hX : Units.map L.ε.toMonoidHom L.X = 1 := Units.ext L.ε_X
  have hY : Units.map L.ε.toMonoidHom L.Y = 1 := Units.ext L.ε_Y
  have : Units.map L.ε.toMonoidHom (L.mon i j) = 1 := by
    rw [mon, map_mul, map_zpow, map_zpow, hX, hY]; simp
  exact congrArg Units.val this

theorem mon_mul (i j k l : ℤ) : L.mon (i + k) (j + l) = L.mon i j * L.mon k l := by
  simp only [mon, zpow_add]; exact mul_mul_mul_comm _ _ _ _

theorem mon_zero : L.mon 0 0 = 1 := by simp [mon]

/-- `z ^ i - 1` is a multiple of `z - 1`, with a cofactor of augmentation `i`. -/
theorem exists_factor (a b i : ℤ) : ∃ E : R,
    ((L.mon (i * a) (i * b) : Rˣ) : R) - 1 = ((L.mon a b : Rˣ) - 1) * E ∧ L.ε E = i := by
  induction i using Int.induction_on with
  | zero => exact ⟨0, by simp [mon_zero], by simp⟩
  | succ n ih =>
    obtain ⟨E, h1, h2⟩ := ih
    refine ⟨E + L.mon (n * a) (n * b), ?_, by rw [map_add, h2, ε_mon]⟩
    have : ((n : ℤ) + 1) * a = n * a + a := by ring
    rw [this, show ((n : ℤ) + 1) * b = n * b + b by ring, mon_mul]
    push_cast
    linear_combination h1
  | pred n ih =>
    obtain ⟨E, h1, h2⟩ := ih
    refine ⟨E - L.mon ((-n - 1) * a) ((-n - 1) * b), ?_, by rw [map_sub, h2, ε_mon]⟩
    have h3 : L.mon (-n * a) (-n * b) = L.mon ((-n - 1) * a) ((-n - 1) * b) * L.mon a b := by
      rw [← mon_mul]; congr 1 <;> ring
    rw [h3] at h1
    push_cast at h1
    linear_combination h1

theorem two_zpow_ne_one {n : ℤ} (h : ((2 : ℚ) ^ n) = 1) : n = 0 := by
  exact (zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).1 h

/-- The unit `2` of `ℚ`. -/
def two : ℚˣ := Units.mk0 2 (by norm_num)

theorem ev_mon_two (r s i j : ℤ) :
    L.ev (two ^ r) (two ^ s) (L.mon i j) = (2 : ℚ) ^ (r * i + s * j) := by
  rw [ev_mon, ← zpow_mul, ← zpow_mul, ← zpow_add]; simp [two]

/-- If `X^i Y^j - 1` divides `(X - 1)(X²Y⁷ - 1)`, then `(i,j)` is parallel to `(1,0)` or `(2,7)`. -/
theorem direction {i j : ℤ} {q : R}
    (h : ((L.mon i j : Rˣ) - 1 : R) * q = ((L.mon 1 0 : Rˣ) - 1) * ((L.mon 2 7 : Rˣ) - 1)) :
    j = 0 ∨ 2 * j = 7 * i := by
  have h1 := congrArg (L.ev (two ^ j) (two ^ (-i))) h
  simp only [map_mul, map_sub, map_one, ev_mon_two] at h1
  rw [show j * i + -i * j = 0 by ring, zpow_zero, sub_self, zero_mul, eq_comm, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · left
    have := two_zpow_ne_one (sub_eq_zero.1 h1)
    omega
  · right
    have := two_zpow_ne_one (sub_eq_zero.1 h1)
    omega

theorem mon_sub_one_ne_zero {i j : ℤ} (h : i ≠ 0 ∨ j ≠ 0) : ((L.mon i j : Rˣ) - 1 : R) ≠ 0 := by
  intro h0
  have h1 := congrArg (L.ev (two ^ (1 : ℤ)) (two ^ (0 : ℤ))) h0
  have h2 := congrArg (L.ev (two ^ (0 : ℤ)) (two ^ (1 : ℤ))) h0
  simp only [map_sub, map_one, map_zero, ev_mon_two] at h1 h2
  have := two_zpow_ne_one (sub_eq_zero.1 h1)
  have := two_zpow_ne_one (sub_eq_zero.1 h2)
  omega

/-- The obstruction: `(X - 1)(X²Y⁷ - 1)` is not a multiple of `(M - 1)(M N⁷ - 1)` for any two
monomials `M = X^i Y^j` and `N = X^k Y^l`. -/
theorem no_divisor (i j k l : ℤ) (q : R)
    (h : ((L.mon i j : Rˣ) - 1 : R) * ((L.mon (i + 7 * k) (j + 7 * l) : Rˣ) - 1) * q =
      ((L.mon 1 0 : Rˣ) - 1) * ((L.mon 2 7 : Rˣ) - 1)) : False := by
  have d1 := L.direction (i := i) (j := j) (q := ((L.mon (i + 7 * k) (j + 7 * l) : Rˣ) - 1) * q)
    (by rw [← h]; ring)
  have d2 := L.direction (i := i + 7 * k) (j := j + 7 * l) (q := ((L.mon i j : Rˣ) - 1) * q)
    (by rw [← h]; ring)
  have nX := L.mon_sub_one_ne_zero (i := 1) (j := 0) (by omega)
  have nZ := L.mon_sub_one_ne_zero (i := 2) (j := 7) (by omega)
  have unit : ∀ {a b : ℤ} {E F : R}, L.ε E = a → L.ε F = b → E * F * q = 1 →
      (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) := by
    intro a b E F hE hF h1
    have h2 := congrArg L.ε h1
    rw [map_mul, map_mul, hE, hF, map_one] at h2
    constructor
    · exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one (b * L.ε q) (by rw [← h2]; ring))
    · exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one (a * L.ε q) (by rw [← h2]; ring))
  rcases d1 with d1 | d1 <;> rcases d2 with d2 | d2
  · -- both parallel to `(1,0)`
    obtain ⟨E, hE, -⟩ := L.exists_factor 1 0 i
    obtain ⟨F, hF, -⟩ := L.exists_factor 1 0 (i + 7 * k)
    rw [mul_one, mul_zero] at hE hF
    rw [d1] at h
    rw [show (0 : ℤ) + 7 * l = 0 by omega, hE, hF] at h
    have h1 : ((L.mon 1 0 : Rˣ) - 1 : R) * (E * F * q) = (L.mon 2 7 : Rˣ) - 1 := by
      apply mul_left_cancel₀ nX
      rw [← h]; ring
    have h2 := congrArg (L.ev (two ^ (0 : ℤ)) (two ^ (1 : ℤ))) h1
    simp only [map_mul, map_sub, map_one, ev_mon_two] at h2
    norm_num at h2
  · -- `(1,0)` and `(2,7)`
    obtain ⟨b, hb⟩ : ∃ b, i + 7 * k = 2 * b := ⟨(i + 7 * k) / 2, by omega⟩
    obtain ⟨E, hE, hE'⟩ := L.exists_factor 1 0 i
    obtain ⟨F, hF, hF'⟩ := L.exists_factor 2 7 b
    rw [mul_one, mul_zero] at hE
    rw [show i + 7 * k = b * 2 by omega, show j + 7 * l = b * 7 by omega, d1, hE, hF] at h
    have h1 : E * F * q = 1 := by
      apply mul_left_cancel₀ (mul_ne_zero nX nZ)
      linear_combination h
    have := unit hE' hF' h1
    omega
  · -- `(2,7)` and `(1,0)`
    obtain ⟨a, ha⟩ : ∃ a, i = 2 * a := ⟨i / 2, by omega⟩
    obtain ⟨E, hE, hE'⟩ := L.exists_factor 2 7 a
    obtain ⟨F, hF, hF'⟩ := L.exists_factor 1 0 (i + 7 * k)
    rw [mul_one, mul_zero] at hF
    rw [d2, hF, show i = a * 2 by omega, show j = a * 7 by omega, hE] at h
    have h1 : E * F * q = 1 := by
      apply mul_left_cancel₀ (mul_ne_zero nX nZ)
      linear_combination h
    have := unit hE' hF' h1
    omega
  · -- both parallel to `(2,7)`
    obtain ⟨a, ha⟩ : ∃ a, i = 2 * a := ⟨i / 2, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, i + 7 * k = 2 * b := ⟨(i + 7 * k) / 2, by omega⟩
    obtain ⟨E, hE, -⟩ := L.exists_factor 2 7 a
    obtain ⟨F, hF, -⟩ := L.exists_factor 2 7 b
    rw [show i + 7 * k = b * 2 by omega, show j + 7 * l = b * 7 by omega, hF,
      show i = a * 2 by omega, show j = a * 7 by omega, hE] at h
    have h1 : ((L.mon 2 7 : Rˣ) - 1 : R) * (E * F * q) = (L.mon 1 0 : Rˣ) - 1 := by
      apply mul_left_cancel₀ nZ
      rw [mul_comm ((L.mon 2 7 : Rˣ) - 1 : R) ((L.mon 1 0 : Rˣ) - 1), ← h]; ring
    have h2 := congrArg (L.ev (two ^ (7 : ℤ)) (two ^ (-2 : ℤ))) h1
    simp only [map_mul, map_sub, map_one, ev_mon_two] at h2
    norm_num at h2

end TwoUnits

end Kourovka1994
