module

public import Kourovka1994.SamePair

@[expose] public section

/-!
# The two substitutions, for a group acting on an abelian normal subgroup
-/

namespace Kourovka1994

open Multiplicative (ofAdd)

/-- An extension of an `S`-module `B` (written additively) whose quotient is abelian: `j` embeds
`B` in `G`, conjugation acts through `ρ : G →* S`, and `κ g h` is the commutator `g⁻¹h⁻¹gh`. -/
structure ActionData (G S B : Type*) [Group G] [CommRing S] [AddCommGroup B] [Module S B] where
  ι : Multiplicative B →* G
  inj : Function.Injective ι
  ρ : G →* S
  conj : ∀ (g : G) (b : B), g⁻¹ * ι (ofAdd b) * g = ι (ofAdd (ρ g • b))
  triv : ∀ b : B, ρ (ι (ofAdd b)) = 1
  κ : G → G → B
  comm : ∀ g h : G, g⁻¹ * h⁻¹ * g * h = ι (ofAdd (κ g h))

namespace ActionData

variable {G S B : Type*} [Group G] [CommRing S] [AddCommGroup B] [Module S B]
  (d : ActionData G S B)

/-- The embedding of the additive group `B`. -/
def j (b : B) : G := d.ι (ofAdd b)

theorem j_inj {a b : B} (h : d.j a = d.j b) : a = b := Multiplicative.ofAdd.injective (d.inj h)

theorem j_add (a b : B) : d.j (a + b) = d.j a * d.j b := by simp [j]

theorem j_neg (a : B) : d.j (-a) = (d.j a)⁻¹ := by simp [j]

theorem j_conj (g : G) (b : B) : g⁻¹ * d.j b * g = d.j (d.ρ g • b) := d.conj g b

theorem ρ_j (b : B) : d.ρ (d.j b) = 1 := d.triv b

theorem j_κ (g h : G) : g⁻¹ * h⁻¹ * g * h = d.j (d.κ g h) := d.comm g h

theorem κ_mul_left (x z y : G) : d.κ (x * z) y = d.ρ z • d.κ x y + d.κ z y := by
  apply d.j_inj
  rw [j_add, ← j_conj, ← j_κ, ← j_κ, ← j_κ]
  group

theorem κ_mul_right (x y z : G) : d.κ x (y * z) = d.κ x z + d.ρ z • d.κ x y := by
  apply d.j_inj
  rw [j_add, ← j_conj, ← j_κ, ← j_κ, ← j_κ]
  group

theorem κ_one_left (y : G) : d.κ 1 y = 0 := by
  apply d.j_inj; rw [← j_κ]; simp [j]

theorem κ_one_right (y : G) : d.κ y 1 = 0 := by
  apply d.j_inj; rw [← j_κ]; simp [j]

theorem κ_self (x : G) : d.κ x x = 0 := by
  apply d.j_inj; rw [← j_κ]; simp [j]

theorem κ_self_pow (x : G) (m : ℕ) : d.κ x (x ^ m) = 0 := by
  induction m with
  | zero => simp [κ_one_right]
  | succ m ih => rw [pow_succ, κ_mul_right, ih, κ_self]; simp

theorem κ_pow_left (x y : G) (m : ℕ) : d.κ (x ^ m) y = D m (d.ρ x) • d.κ x y := by
  induction m with
  | zero => simp [κ_one_left]
  | succ m ih => rw [pow_succ', κ_mul_left, ih, D_succ, map_pow, add_smul, add_comm]

theorem κ_pow_right (x y : G) (m : ℕ) : d.κ x (y ^ m) = D m (d.ρ y) • d.κ x y := by
  induction m with
  | zero => simp [κ_one_right]
  | succ m ih => rw [pow_succ', κ_mul_right, ih, D_succ, map_pow, add_smul]

theorem κ_j_left (b : B) (y : G) : d.κ (d.j b) y = (d.ρ y - 1) • b := by
  apply d.j_inj
  rw [← j_κ, sub_smul, one_smul, sub_eq_neg_add, j_add, j_neg, ← j_conj]
  group

theorem κ_j_right (x : G) (b : B) : d.κ x (d.j b) = (1 - d.ρ x) • b := by
  apply d.j_inj
  rw [← j_κ, sub_smul, one_smul, sub_eq_neg_add, j_add, j_neg, ← j_conj]
  group

theorem κ_twist (x y : G) (b c : B) :
    d.κ (x * d.j b) (y * d.j c) = d.κ x y + (d.ρ y - 1) • b + (1 - d.ρ x) • c := by
  rw [κ_mul_left, κ_mul_right, κ_j_left, κ_j_right, ρ_j, map_mul, ρ_j]
  simp only [one_smul, mul_one]
  abel

theorem word_eq (k : ℕ) (x y : G) :
    word k x y = d.j (((d.ρ x - 1) * (d.ρ x ^ k * d.ρ y ^ 7 - 1)) • d.κ x y) := by
  have h : ((d.ρ x - 1) * (d.ρ x ^ k * d.ρ y ^ 7 - 1)) • d.κ x y =
      d.ρ (x ^ (k + 1) * y ^ 7) • d.κ x y + -(d.ρ x • d.κ x y)
        + -(d.ρ (x ^ k * y ^ 7) • d.κ x y) + d.κ x y := by
    simp only [map_mul, map_pow]
    module
  rw [h, j_add, j_add, j_add, j_neg, j_neg, ← j_conj, ← j_conj, ← j_conj, ← j_κ, word]

/-- The two substitutions. -/
theorem exists_substitutions (d : ActionData G S B) (e : ℕ) (he0 : 0 < e)
    (hG : ∀ g : G, g ^ e = 1) (he : (e : S) = 0) :
    ∃ Φ Ψ : G × G → G × G, Function.Injective Φ ∧ Function.Injective Ψ ∧
      ∀ p, word 1 (Φ p).1 (Φ p).2 = word 2 (Ψ p).1 (Ψ p).2 := by
  obtain ⟨u, v, m, t, huv, hm⟩ := exists_exponents e he0
  have hvu : v * u = 1 + e * (e * t) := by rw [mul_comm, huv]
  choose P Q hPQ using fun X Y : S => mult_sub_one (S := S) he huv X Y
  have hρ : ∀ g : G, d.ρ g ^ e = 1 := fun g => by rw [← map_pow, hG, map_one]
  refine ⟨fun p => (p.1 ^ u, p.1 ^ m * p.2 ^ v),
    fun p => (p.1 * d.j (Q (d.ρ p.1) (d.ρ p.2) • d.κ p.1 p.2),
      p.2 * d.j (-P (d.ρ p.1) (d.ρ p.2) • d.κ p.1 p.2)), ?_, ?_, ?_⟩
  · -- injectivity of the power substitution
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have cancel : ∀ (g : G) (r s : ℕ), r * s = 1 + e * (e * t) → (g ^ r) ^ s = g := by
      intro g r s hrs
      rw [← pow_mul, hrs, pow_add, pow_mul, hG]; simp
    have ha : a = a' := by rw [← cancel a u v huv, h1, cancel a' u v huv]
    subst ha
    have h3 := mul_left_cancel h2
    have hb : b = b' := by rw [← cancel b v u hvu, h3, cancel b' v u hvu]
    rw [hb]
  · -- injectivity of the correction
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have ha : d.ρ a = d.ρ a' := by
      have := congrArg d.ρ h1
      simpa [map_mul, ρ_j] using this
    have hb : d.ρ b = d.ρ b' := by
      have := congrArg d.ρ h2
      simpa [map_mul, ρ_j] using this
    have key : ∀ x y : G, d.κ (x * d.j (Q (d.ρ x) (d.ρ y) • d.κ x y))
        (y * d.j (-P (d.ρ x) (d.ρ y) • d.κ x y)) = mult u v (d.ρ x) (d.ρ y) • d.κ x y := by
      intro x y
      rw [κ_twist, show mult u v (d.ρ x) (d.ρ y) = 1 + (P (d.ρ x) (d.ρ y) * (d.ρ x - 1)
        + Q (d.ρ x) (d.ρ y) * (d.ρ y - 1)) by rw [hPQ]; ring]
      module
    have hκ : d.κ a b = d.κ a' b' := by
      have h3 : mult u v (d.ρ a) (d.ρ b) • d.κ a b = mult u v (d.ρ a) (d.ρ b) • d.κ a' b' := by
        rw [← key a b, h1, h2, key a' b', ha, hb]
      exact (isUnit_mult he huv (hρ a) (hρ b)).smul_left_cancel.1 h3
    rw [hκ, ha, hb] at h1 h2
    rw [mul_right_cancel h1, mul_right_cancel h2]
  · rintro ⟨a, b⟩
    simp only
    rw [d.word_eq, d.word_eq, κ_twist]
    congr 1
    simp only [map_mul, map_pow, ρ_j, mul_one]
    rw [κ_mul_right, κ_pow_left, κ_pow_right, κ_pow_left, κ_self_pow]
    have h1 : d.κ a b + (d.ρ b - 1) • Q (d.ρ a) (d.ρ b) • d.κ a b
        + (1 - d.ρ a) • -P (d.ρ a) (d.ρ b) • d.κ a b = mult u v (d.ρ a) (d.ρ b) • d.κ a b := by
      rw [show mult u v (d.ρ a) (d.ρ b) = 1 + (P (d.ρ a) (d.ρ b) * (d.ρ a - 1)
        + Q (d.ρ a) (d.ρ b) * (d.ρ b - 1)) by rw [hPQ]; ring]
      module
    rw [h1]
    simp only [smul_zero, add_zero, smul_smul]
    congr 1
    generalize d.ρ a = X
    generalize d.ρ b = Y
    have h2 : X ^ u - 1 = D u X * (X - 1) := (D_mul_sub u X).symm
    have h3 : (X ^ u) ^ 1 * (X ^ m * Y ^ v) ^ 7 - 1 = D v (X ^ 2 * Y ^ 7) * (X ^ 2 * Y ^ 7 - 1) := by
      rw [D_mul_sub]
      have : (X ^ u) ^ 1 * (X ^ m * Y ^ v) ^ 7 = X ^ (u + 7 * m) * Y ^ (7 * v) := by ring
      rw [this, ← hm]; ring
    rw [h2, h3, mult]; ring

end ActionData

end Kourovka1994
