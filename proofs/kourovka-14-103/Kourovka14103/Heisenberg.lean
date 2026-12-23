module

public import Kourovka14103.General

@[expose] public section

/-!
# The case `p = 2` of the Russian version

`G = N ⋊ Fˣ`, `N` the Heisenberg group over `F = ℤ/r`, `r ≡ 1 (mod 2q)`; `u ∈ Fˣ` acts by
`(x, y, z) ↦ (u x, u y, u² z)`; `a = -1`, `b = s` of order `q`, `H = Z(N) ⋊ Fˣ`.
The union of the kernels of the Frobenius subgroups with complement `⟨a⟩` is not a subgroup.
-/

namespace Kourovka14103

open Subgroup

/-- The group `N ⋊ Fˣ` in symmetric coordinates. -/
@[ext]
structure Hei (F : Type) [Field F] where
  x : F
  y : F
  z : F
  u : Fˣ

namespace Hei

variable {F : Type} [Field F]

instance : Mul (Hei F) := ⟨fun g h =>
  ⟨g.x + g.u * h.x, g.y + g.u * h.y,
    g.z + g.u * g.u * h.z + g.x * (g.u * h.y) - g.y * (g.u * h.x), g.u * h.u⟩⟩
instance : One (Hei F) := ⟨⟨0, 0, 0, 1⟩⟩
instance : Inv (Hei F) := ⟨fun g =>
  ⟨-((g.u⁻¹ : Fˣ) * g.x), -((g.u⁻¹ : Fˣ) * g.y), -((g.u⁻¹ : Fˣ) * (g.u⁻¹ : Fˣ) * g.z), g.u⁻¹⟩⟩

@[simp] theorem mul_x (g h : Hei F) : (g * h).x = g.x + g.u * h.x := rfl
@[simp] theorem mul_y (g h : Hei F) : (g * h).y = g.y + g.u * h.y := rfl
@[simp] theorem mul_z (g h : Hei F) :
    (g * h).z = g.z + g.u * g.u * h.z + g.x * (g.u * h.y) - g.y * (g.u * h.x) := rfl
@[simp] theorem mul_u (g h : Hei F) : (g * h).u = g.u * h.u := rfl
@[simp] theorem one_x : (1 : Hei F).x = 0 := rfl
@[simp] theorem one_y : (1 : Hei F).y = 0 := rfl
@[simp] theorem one_z : (1 : Hei F).z = 0 := rfl
@[simp] theorem one_u : (1 : Hei F).u = 1 := rfl
@[simp] theorem inv_x (g : Hei F) : (g⁻¹).x = -((g.u⁻¹ : Fˣ) * g.x) := rfl
@[simp] theorem inv_y (g : Hei F) : (g⁻¹).y = -((g.u⁻¹ : Fˣ) * g.y) := rfl
@[simp] theorem inv_z (g : Hei F) : (g⁻¹).z = -((g.u⁻¹ : Fˣ) * (g.u⁻¹ : Fˣ) * g.z) := rfl
@[simp] theorem inv_u (g : Hei F) : (g⁻¹).u = g.u⁻¹ := rfl

instance : Group (Hei F) :=
  Group.ofLeftAxioms
    (by
      intro g h k
      ext1
      · simp only [mul_x, mul_u, Units.val_mul]; ring
      · simp only [mul_y, mul_u, Units.val_mul]; ring
      · simp only [mul_x, mul_y, mul_z, mul_u, Units.val_mul]; ring
      · simp only [mul_u, mul_assoc])
    (by intro g; ext1 <;> simp)
    (by
      intro g
      ext1
      · simp
      · simp
      · simp only [mul_z, inv_x, inv_y, inv_z, inv_u, one_z]; ring
      · simp)

/-- The torus `Fˣ`. -/
def tor : Fˣ →* Hei F where
  toFun u := ⟨0, 0, 0, u⟩
  map_one' := rfl
  map_mul' u v := by ext1 <;> simp

@[simp] theorem tor_x (u : Fˣ) : (tor u : Hei F).x = 0 := rfl
@[simp] theorem tor_y (u : Fˣ) : (tor u : Hei F).y = 0 := rfl
@[simp] theorem tor_z (u : Fˣ) : (tor u : Hei F).z = 0 := rfl
@[simp] theorem tor_u (u : Fˣ) : (tor u : Hei F).u = u := rfl

/-- The projection to the torus. -/
def pr : Hei F →* Fˣ where
  toFun := u
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem pr_apply (g : Hei F) : pr g = g.u := rfl

theorem tor_injective : Function.Injective (tor : Fˣ →* Hei F) := fun _ _ h => congrArg u h

/-- `H = Z(N) ⋊ Fˣ`. -/
def stab (F : Type) [Field F] : Subgroup (Hei F) where
  carrier := {g | g.x = 0 ∧ g.y = 0}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' := by
    rintro g h ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by simp [h1, h3], by simp [h2, h4]⟩
  inv_mem' := by
    rintro g ⟨h1, h2⟩
    exact ⟨by simp [h1], by simp [h2]⟩

theorem mem_stab {g : Hei F} : g ∈ stab F ↔ g.x = 0 ∧ g.y = 0 := Iff.rfl

/-- The one-parameter subgroup through `(X, Y, 0)`. -/
def line (X Y : F) : Multiplicative F →* Hei F where
  toFun l := ⟨l.toAdd * X, l.toAdd * Y, 0, 1⟩
  map_one' := by ext1 <;> simp
  map_mul' l m := by
    ext1
    · simp [add_mul]
    · simp [add_mul]
    · simp; ring
    · simp

theorem finite [Finite F] : Finite (Hei F) :=
  Finite.of_injective (fun g : Hei F => (g.x, g.y, g.z, g.u)) (by
    intro g h hgh
    simp only [Prod.mk.injEq] at hgh
    exact Hei.ext hgh.1 hgh.2.1 hgh.2.2.1 hgh.2.2.2)

/-- The hypothesis of the problem for `g ∉ H`, `p = 2`. -/
theorem frobenius_of_not_mem [Finite F] (h2 : (2 : F) ≠ 0) {s : Fˣ} {q : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hs : orderOf s = q) {g : Hei F} (hg : g ∉ stab F) :
    (closure {tor (-1), g⁻¹ * tor s * g} : Set (Hei F)).Finite ∧
      ∃ K C : Subgroup (Hei F),
        IsFrobenius (closure {tor (-1), g⁻¹ * tor s * g}) K C ∧ Nat.card C = 2 * q := by
  have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).2 hq2.symm
  have hs1 : s ≠ 1 := by rintro rfl; rw [orderOf_one] at hs; exact hq.one_lt.ne hs
  have hm1 : orderOf (-1 : Fˣ) = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine orderOf_eq_prime (by simp) ?_
    intro h
    have h3 : (-1 : F) = 1 := by simpa using congrArg Units.val h
    exact h2 (by linear_combination -h3)
  have ho : orderOf (-1 * s) = 2 * q := by
    rw [(Commute.all (-1) s).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [hm1, hs]; exact hcop), hm1, hs]
  set β := g⁻¹ * tor s * g with hβ
  have hu : β.u = s := by simp [hβ, mul_comm]
  have hβx : β.x = ((s : F) - 1) * ((g.u⁻¹ : Fˣ) * g.x) := by simp [hβ]; ring
  have hβy : β.y = ((s : F) - 1) * ((g.u⁻¹ : Fˣ) * g.y) := by simp [hβ]; ring
  have hs1' : (s : F) - 1 ≠ 0 := sub_ne_zero.2 fun h => hs1 (Units.ext h)
  have hne : ¬ (β.x = 0 ∧ β.y = 0) := by
    rintro ⟨h3, h4⟩
    apply hg
    rw [hβx] at h3
    rw [hβy] at h4
    exact ⟨by simpa [hs1'] using h3, by simpa [hs1'] using h4⟩
  have : Finite (Multiplicative F) := ‹Finite F›
  have : Finite (line β.x β.y).range := Set.finite_range (line β.x β.y)
  refine frobenius_pair (N := (line β.x β.y).range) hcop one_lt_two hq.one_lt ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← map_pow]; simp
  · have h3 : β = g⁻¹ * tor s * g⁻¹⁻¹ := by rw [inv_inv]
    rw [h3, conj_pow, ← map_pow, ← hs, pow_orderOf_eq_one, map_one]; group
  · rintro k ⟨l, rfl⟩
    refine ⟨Multiplicative.ofAdd (-l.toAdd), ?_⟩
    ext1 <;> simp [line]
  · rintro k ⟨l, rfl⟩
    refine ⟨Multiplicative.ofAdd ((s : F) * l.toAdd), ?_⟩
    ext1
    · simp [line, hu]; ring
    · simp [line, hu]; ring
    · simp [line, hu]; field_simp; ring
    · simp [line, hu]
  · refine ⟨Multiplicative.ofAdd (2 * ((s⁻¹ : Fˣ) : F)), ?_⟩
    ext1
    · simp [line, hu]; ring
    · simp [line, hu]; ring
    · simp [line, hu]; ring
    · simp [line, hu]
  · intro h
    apply hne
    have h3 := congrArg x h
    have h4 := congrArg y h
    simp only [mul_x, mul_y, tor_x, tor_y, tor_u, mul_zero, add_zero, zero_add, Units.val_neg,
      Units.val_one] at h3 h4
    constructor
    · have : (2 : F) * β.x = 0 := by linear_combination -h3
      exact (mul_eq_zero.1 this).resolve_left h2
    · have : (2 : F) * β.y = 0 := by linear_combination -h4
      exact (mul_eq_zero.1 this).resolve_left h2
  · rintro n hn k ⟨l, rfl⟩ hcom
    set e := (tor (-1) * β) ^ n with he
    have heu : e.u = (-1 * s) ^ n := by
      rw [he, ← pr_apply, map_zpow, pr_apply, mul_u, tor_u, hu]
    have hv : ((e.u : Fˣ) : F) - 1 ≠ 0 := by
      rw [sub_ne_zero]
      intro h
      apply hn
      rw [← ho, orderOf_dvd_iff_zpow_eq_one, ← heu]
      exact Units.ext h
    have h3 := congrArg x hcom
    have h4 := congrArg y hcom
    simp only [mul_x, mul_y] at h3 h4
    have h5 : (line β.x β.y l).u = 1 := rfl
    rw [h5, Units.val_one] at h3 h4
    ext1
    · have : ((e.u : Fˣ) - 1 : F) * (line β.x β.y l).x = 0 := by linear_combination h3
      exact (mul_eq_zero.1 this).resolve_left hv
    · have : ((e.u : Fˣ) - 1 : F) * (line β.x β.y l).y = 0 := by linear_combination h4
      exact (mul_eq_zero.1 this).resolve_left hv
    · rfl
    · rfl

/-- Each line `F (X, Y, 0)` is a kernel of a Frobenius group with complement `⟨a⟩`. -/
theorem line_mem [Finite F] (h2 : (2 : F) ≠ 0) (X Y : F) (hXY : ¬ (X = 0 ∧ Y = 0)) :
    (⟨X, Y, 0, 1⟩ : Hei F) ∈ kernelUnion (tor (-1) : Hei F) := by
  have : Finite (Multiplicative F) := ‹Finite F›
  have : Finite (line X Y).range := Set.finite_range (line X Y)
  have hmem : (⟨X, Y, 0, 1⟩ : Hei F) ∈ (line X Y).range :=
    ⟨Multiplicative.ofAdd 1, by ext1 <;> simp [line]⟩
  have hm : (-1 : Fˣ) ≠ 1 := by
    intro h
    have h3 : (-1 : F) = 1 := by simpa using congrArg Units.val h
    exact h2 (by linear_combination -h3)
  refine ⟨_, _, isFrobenius_of_free ?_ ?_ ?_ ?_, hmem⟩
  · intro h
    rw [h, mem_bot] at hmem
    exact hXY ⟨congrArg x hmem, congrArg y hmem⟩
  · intro h
    exact hm (tor_injective ((zpowers_eq_bot.1 h).trans (map_one tor).symm))
  · rintro c hc k ⟨l, rfl⟩
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.1 hc
    rw [← map_zpow]
    refine ⟨Multiplicative.ofAdd ((((-1 : Fˣ) ^ j : Fˣ) : F) * l.toAdd), ?_⟩
    generalize (-1 : Fˣ) ^ j = v
    ext1
    · simp [line]; ring
    · simp [line]; ring
    · simp [line]
    · simp [line]
  · rintro c hc hc1 k ⟨l, rfl⟩ hcom
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.1 hc
    rw [← map_zpow] at hc1 hcom
    generalize (-1 : Fˣ) ^ j = v at hc1 hcom
    have hv : (v : F) - 1 ≠ 0 := by
      rw [sub_ne_zero]
      intro h
      apply hc1
      rw [show v = 1 from Units.ext h, map_one]
    have h3 := congrArg x hcom
    have h4 := congrArg y hcom
    have h5 : (line X Y l).u = 1 := rfl
    simp only [mul_x, mul_y, tor_x, tor_y, tor_u, h5, zero_add, add_zero, mul_zero] at h3 h4
    ext1
    · have : ((v : F) - 1) * (line X Y l).x = 0 := by linear_combination h3
      exact (mul_eq_zero.1 this).resolve_left hv
    · have : ((v : F) - 1) * (line X Y l).y = 0 := by linear_combination h4
      exact (mul_eq_zero.1 this).resolve_left hv
    · rfl
    · rfl

theorem kernelUnion_not_subgroup [Finite F] (h2 : (2 : F) ≠ 0) :
    ¬ ∃ S : Subgroup (Hei F), (S : Set (Hei F)) = kernelUnion (tor (-1) : Hei F) := by
  rintro ⟨S, hS⟩
  have h1 : (⟨1, 0, 0, 1⟩ : Hei F) ∈ S := by
    rw [← SetLike.mem_coe, hS]; exact line_mem h2 1 0 (by simp)
  have h3 : (⟨0, 1, 0, 1⟩ : Hei F) ∈ S := by
    rw [← SetLike.mem_coe, hS]; exact line_mem h2 0 1 (by simp)
  have h4 : (⟨0, 0, 2, 1⟩ : Hei F) ∈ S := by
    have : (⟨0, 0, 2, 1⟩ : Hei F) =
        ⟨1, 0, 0, 1⟩⁻¹ * ⟨0, 1, 0, 1⟩⁻¹ * ⟨1, 0, 0, 1⟩ * ⟨0, 1, 0, 1⟩ := by
      ext1 <;> simp <;> norm_num
    rw [this]
    exact mul_mem (mul_mem (mul_mem (inv_mem h1) (inv_mem h3)) h1) h3
  rw [← SetLike.mem_coe, hS] at h4
  obtain ⟨E, K, hE, hK⟩ := h4
  have hne : (tor (-1) : Hei F) ≠ 1 := fun h => hE.compl_ne_bot (by rw [h, zpowers_one_eq_bot])
  have h5 := hE.eq_one_of_commute hK (mem_zpowers _) hne (by ext1 <;> simp)
  exact h2 (congrArg z h5)

end Hei

/-- **Counterexample to the Russian version for `p = 2` and every odd prime `q`.** -/
theorem counterexample_two {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (H : Subgroup G) (a b : G),
      Hypotheses H a b 2 q ∧ ¬ ∃ S : Subgroup G, (S : Set G) = kernelUnion a := by
  obtain ⟨r, hr, hr2, -, s, hs⟩ := exists_prime_units Nat.prime_two hq
  have hs1 : s ≠ 1 := by rintro rfl; rw [orderOf_one] at hs; exact hq.one_lt.ne hs
  have h2 : (2 : ZMod r) ≠ 0 := by
    have : Fact (2 < r) := ⟨hr2⟩
    intro h
    have h3 : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).1 (by exact_mod_cast h)
    exact absurd (Nat.le_of_dvd two_pos h3) (not_le.2 hr2)
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨Hei (ZMod r), inferInstance, Hei.finite, Hei.stab (ZMod r), Hei.tor (-1), Hei.tor s,
    ⟨?_, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, Nat.prime_two, hq, hq2.symm, ?_, ?_, ?_⟩,
    Hei.kernelUnion_not_subgroup h2⟩
  · intro h
    have h1 : (⟨1, 0, 0, 1⟩ : Hei (ZMod r)) ∈ Hei.stab (ZMod r) := by rw [h]; trivial
    exact one_ne_zero h1.1
  · refine orderOf_eq_prime (by rw [← map_pow]; simp) ?_
    intro h
    have h3 : (-1 : (ZMod r)ˣ) = 1 := Hei.tor_injective (h.trans (map_one Hei.tor).symm)
    have h4 : (-1 : ZMod r) = 1 := by simpa using congrArg Units.val h3
    exact h2 (by linear_combination -h4)
  · refine orderOf_eq_prime (by rw [← map_pow, ← hs, pow_orderOf_eq_one, map_one]) ?_
    intro h
    exact hs1 (Hei.tor_injective (h.trans (map_one Hei.tor).symm))
  · intro g hg
    exact Hei.frobenius_of_not_mem h2 hq hq2 hs hg

end Kourovka14103
