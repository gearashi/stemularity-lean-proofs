module

public import Kourovka1994.Laurent

@[expose] public section

/-!
# No endomorphism carries the first word to the second

The free metabelian group is mapped to a group of triples `(X^i Y^j; a, b)` (a form of the Magnus
embedding, with Fox derivatives `a`, `b`) satisfying `(X - 1) a + (Y - 1) b = X^i Y^j - 1`.
-/

namespace Kourovka1994

variable {R : Type} [CommRing R] [IsDomain R]

/-- The Magnus group. -/
@[ext] structure Mag (L : TwoUnits R) where
  i : ℤ
  j : ℤ
  a : R
  b : R
  rel : ((L.X : R) - 1) * a + ((L.Y : R) - 1) * b = (L.mon i j : Rˣ) - 1

namespace Mag

variable {L : TwoUnits R}

/-- The monomial of an element. -/
def m (x : Mag L) : R := (L.mon x.i x.j : Rˣ)

instance : Mul (Mag L) where
  mul x y := ⟨x.i + y.i, x.j + y.j, x.a * y.m + y.a, x.b * y.m + y.b, by
    rw [L.mon_mul, Units.val_mul]
    have h1 := x.rel
    have h2 := y.rel
    simp only [m]
    linear_combination ((L.mon y.i y.j : Rˣ) : R) * h1 + h2⟩

instance : One (Mag L) where
  one := ⟨0, 0, 0, 0, by simp [L.mon_zero]⟩

theorem mon_neg_mul (i j : ℤ) : ((L.mon i j : Rˣ) : R) * (L.mon (-i) (-j) : Rˣ) = 1 := by
  rw [← Units.val_mul, ← L.mon_mul]; simp [L.mon_zero]

instance : Inv (Mag L) where
  inv x := ⟨-x.i, -x.j, -x.a * (L.mon (-x.i) (-x.j) : Rˣ), -x.b * (L.mon (-x.i) (-x.j) : Rˣ), by
    have h1 := x.rel
    have h2 := mon_neg_mul (L := L) x.i x.j
    linear_combination -((L.mon (-x.i) (-x.j) : Rˣ) : R) * h1 - h2⟩

@[simp] theorem mul_i (x y : Mag L) : (x * y).i = x.i + y.i := rfl
@[simp] theorem mul_j (x y : Mag L) : (x * y).j = x.j + y.j := rfl
theorem mul_a (x y : Mag L) : (x * y).a = x.a * y.m + y.a := rfl
theorem mul_b (x y : Mag L) : (x * y).b = x.b * y.m + y.b := rfl
@[simp] theorem one_i : (1 : Mag L).i = 0 := rfl
@[simp] theorem one_j : (1 : Mag L).j = 0 := rfl
@[simp] theorem one_a : (1 : Mag L).a = 0 := rfl
@[simp] theorem one_b : (1 : Mag L).b = 0 := rfl
@[simp] theorem inv_i (x : Mag L) : x⁻¹.i = -x.i := rfl
@[simp] theorem inv_j (x : Mag L) : x⁻¹.j = -x.j := rfl
theorem inv_a (x : Mag L) : x⁻¹.a = -x.a * (L.mon (-x.i) (-x.j) : Rˣ) := rfl
theorem inv_b (x : Mag L) : x⁻¹.b = -x.b * (L.mon (-x.i) (-x.j) : Rˣ) := rfl
theorem m_mul (x y : Mag L) : (x * y).m = x.m * y.m := by
  simp [m, L.mon_mul]
@[simp] theorem m_one : (1 : Mag L).m = 1 := by simp [m, L.mon_zero]
theorem m_mul_inv (x : Mag L) : x.m * x⁻¹.m = 1 := mon_neg_mul x.i x.j
theorem inv_a' (x : Mag L) : x⁻¹.a = -x.a * x⁻¹.m := rfl
theorem inv_b' (x : Mag L) : x⁻¹.b = -x.b * x⁻¹.m := rfl

instance : Group (Mag L) :=
  Group.ofLeftAxioms
    (by
      intro x y z
      ext
      · simp [add_assoc]
      · simp [add_assoc]
      · simp only [mul_a, m_mul]; ring
      · simp only [mul_b, m_mul]; ring)
    (by
      intro x
      ext
      · simp
      · simp
      · simp [mul_a]
      · simp [mul_b])
    (by
      intro x
      have h := m_mul_inv x
      ext
      · simp
      · simp
      · rw [mul_a, inv_a', one_a]; linear_combination -x.a * h
      · rw [mul_b, inv_b', one_b]; linear_combination -x.b * h)

theorem rel' (x : Mag L) : ((L.X : R) - 1) * x.a + ((L.Y : R) - 1) * x.b = x.m - 1 := x.rel

/-- The exponent pair, as a homomorphism to an abelian group. -/
def expo (L : TwoUnits R) : Mag L →* Multiplicative (ℤ × ℤ) where
  toFun x := Multiplicative.ofAdd (x.i, x.j)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem isMetabelian (L : TwoUnits R) : IsMetabelian (Mag L) := by
  have h1 : Subgroup.derivedSeries (Mag L) 1 ≤ (expo L).ker := by
    rw [Subgroup.derivedSeries_one]
    exact Group.Abelianization.commutator_le_ker _
  have h0 : ∀ x ∈ Subgroup.derivedSeries (Mag L) 1, x.i = 0 ∧ x.j = 0 := by
    intro x hx
    have h2 : Multiplicative.ofAdd (x.i, x.j) = Multiplicative.ofAdd ((0 : ℤ), (0 : ℤ)) := h1 hx
    have h3 := Multiplicative.ofAdd.injective h2
    exact ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩
  rw [IsMetabelian, Subgroup.derivedSeries_succ, eq_bot_iff, Subgroup.commutator_le]
  intro x hx y hy
  obtain ⟨hxi, hxj⟩ := h0 x hx
  obtain ⟨hyi, hyj⟩ := h0 y hy
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
  have hmx : x.m = 1 := by simp [m, hxi, hxj, L.mon_zero]
  have hmy : y.m = 1 := by simp [m, hyi, hyj, L.mon_zero]
  ext
  · simp [add_comm]
  · simp [add_comm]
  · rw [mul_a, mul_a, hmx, hmy]; ring
  · rw [mul_b, mul_b, hmx, hmy]; ring

/-- The image of `x`. -/
def gX (L : TwoUnits R) : Mag L := ⟨1, 0, 1, 0, by simp [TwoUnits.mon]⟩

/-- The image of `y`. -/
def gY (L : TwoUnits R) : Mag L := ⟨0, 1, 0, 1, by simp [TwoUnits.mon]⟩

/-- The commutator of two elements has first coordinate `(Y - 1)` times the Jacobian. -/
theorem comm_a (x y : Mag L) :
    (x⁻¹ * y⁻¹ * x * y).a = ((L.Y : R) - 1) * (x.a * y.b - x.b * y.a) := by
  have hx := x.rel'
  have hy := y.rel'
  have h1 := m_mul_inv x
  have h2 := m_mul_inv y
  simp only [mul_a, inv_a']
  linear_combination (-x.a * (y.m * y⁻¹.m)) * h1 + (-x.a - y.a * x.m) * h2 + y.a * hx - x.a * hy

theorem m_pow (x : Mag L) (n : ℕ) : (x ^ n).m = x.m ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, m_mul, ih, pow_succ]

theorem comm_m (x y : Mag L) : (x⁻¹ * y⁻¹ * x * y).m = 1 := by
  simp only [m_mul]
  have h1 := m_mul_inv x
  have h2 := m_mul_inv y
  linear_combination y.m * y⁻¹.m * h1 + h2

theorem conj_a (z c : Mag L) (hc : c.m = 1) : (z⁻¹ * c * z).a = c.a * z.m ∧ (z⁻¹ * c * z).m = 1 := by
  have h := m_mul_inv z
  constructor
  · simp only [mul_a, inv_a', hc]; linear_combination -z.a * h
  · simp only [m_mul, hc]; linear_combination h

theorem inv_a_of_m (c : Mag L) (hc : c.m = 1) : c⁻¹.a = -c.a ∧ c⁻¹.m = 1 := by
  have h := m_mul_inv c
  rw [hc, one_mul] at h
  exact ⟨by rw [inv_a', h]; ring, h⟩

theorem word_a (k : ℕ) (x y : Mag L) :
    (word k x y).a = (x.m - 1) * (x.m ^ k * y.m ^ 7 - 1) *
      (((L.Y : R) - 1) * (x.a * y.b - x.b * y.a)) := by
  have hc := comm_m x y
  rw [← comm_a]
  rw [word]
  set c := x⁻¹ * y⁻¹ * x * y with hcdef
  obtain ⟨a1, m1⟩ := conj_a (x ^ (k + 1) * y ^ 7) c hc
  obtain ⟨a2, m2⟩ := conj_a x c hc
  obtain ⟨a3, m3⟩ := conj_a (x ^ k * y ^ 7) c hc
  obtain ⟨a2', m2'⟩ := inv_a_of_m _ m2
  obtain ⟨a3', m3'⟩ := inv_a_of_m _ m3
  rw [mul_a, mul_a, mul_a, hc, m2', m3', a1, a2', a3', a2, a3, m_mul, m_mul, m_pow, m_pow, m_pow]
  ring

end Mag

theorem no_endomorphism_aux (L : TwoUnits R) {n : ℕ} {i₀ i₁ : Fin n} (h01 : i₀ ≠ i₁)
    (φ : FreeMetabelianGroup n →* FreeMetabelianGroup n)
    (h : φ (word 1 (gen i₀) (gen i₁)) = word 2 (gen i₀) (gen i₁)) : False := by
  let f : Fin n → Mag L := fun i => if i = i₀ then Mag.gX L else if i = i₁ then Mag.gY L else 1
  have hx : eval (Mag.isMetabelian L) f (gen i₀) = Mag.gX L := by simp [f]
  have hy : eval (Mag.isMetabelian L) f (gen i₁) = Mag.gY L := by simp [f, h01.symm]
  have h1 := congrArg (eval (Mag.isMetabelian L) f) h
  rw [map_word, map_word, map_word, hx, hy] at h1
  have h2 := congrArg Mag.a h1
  rw [Mag.word_a, Mag.word_a] at h2
  generalize eval (Mag.isMetabelian L) f (φ (gen i₀)) = A at h2
  generalize eval (Mag.isMetabelian L) f (φ (gen i₁)) = B at h2
  have hX : (Mag.gX L).m = (L.mon 1 0 : Rˣ) := rfl
  have hY : (Mag.gY L).m = (L.mon 0 1 : Rˣ) := rfl
  have hpow : ∀ (x y : Mag L) (k : ℕ),
      x.m ^ k * y.m ^ 7 = (L.mon (k * x.i + 7 * y.i) (k * x.j + 7 * y.j) : Rˣ) := by
    intro x y k
    rw [Mag.m, Mag.m, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    simp only [TwoUnits.mon, mul_pow, zpow_add, mul_comm (k : ℤ), mul_comm (7 : ℤ), zpow_mul,
      zpow_natCast]
    rw [zpow_ofNat, zpow_ofNat]
    exact mul_mul_mul_comm _ _ _ _
  have hY1 : ((L.Y : R) - 1) ≠ 0 := by
    have := L.mon_sub_one_ne_zero (i := 0) (j := 1) (by omega)
    simpa [TwoUnits.mon] using this
  refine L.no_divisor A.i A.j B.i B.j (A.a * B.b - A.b * B.a) ?_
  apply mul_left_cancel₀ hY1
  rw [hpow, hpow] at h2
  have e1 : (Mag.gX L).a = 1 := rfl
  have e2 : (Mag.gX L).b = 0 := rfl
  have e3 : (Mag.gY L).a = 0 := rfl
  have e4 : (Mag.gY L).b = 1 := rfl
  have e5 : (Mag.gX L).i = 1 := rfl
  have e6 : (Mag.gX L).j = 0 := rfl
  have e7 : (Mag.gY L).i = 0 := rfl
  have e8 : (Mag.gY L).j = 1 := rfl
  rw [e1, e2, e3, e4, e5, e6, e7, e8, hX] at h2
  have hA : A.m = (L.mon A.i A.j : Rˣ) := rfl
  rw [hA] at h2
  have n1 : ((1 : ℕ) : ℤ) * A.i + 7 * B.i = A.i + 7 * B.i := by push_cast; ring
  have n2 : ((1 : ℕ) : ℤ) * A.j + 7 * B.j = A.j + 7 * B.j := by push_cast; ring
  have n3 : ((2 : ℕ) : ℤ) * 1 + 7 * 0 = 2 := by norm_num
  have n4 : ((2 : ℕ) : ℤ) * 0 + 7 * 1 = 7 := by norm_num
  rw [n1, n2, n3, n4] at h2
  linear_combination h2

/-- For `i₀ ≠ i₁` no endomorphism of the free metabelian group sends `g₁ = word 1 x y` to
`g₂ = word 2 x y`, where `x`, `y` are the basis elements with indices `i₀`, `i₁`. -/
theorem no_endomorphism {n : ℕ} {i₀ i₁ : Fin n} (h01 : i₀ ≠ i₁)
    (φ : FreeMetabelianGroup n →* FreeMetabelianGroup n)
    (h : φ (word 1 (gen i₀) (gen i₁)) = word 2 (gen i₀) (gen i₁)) : False :=
  no_endomorphism_aux laurentTwoUnits h01 φ h

end Kourovka1994
