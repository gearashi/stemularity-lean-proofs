module

public import Mathlib

@[expose] public section

/-!
# Kourovka Notebook, Problem 20.27 (I. B. Gorshkov): the answer is no, for every prime

"Let G be a finite group, p a prime number, and let |x^G|_p denote the maximum power of p that
divides the class size of an element x ∈ G. Suppose that there exists a p-element g ∈ G such that
|g^G|_p = max_{x ∈ G} |x^G|_p. Is it true that G has a normal p-complement?"

* `kourovka_20_27`: the negation of the question exactly as asked.
* `kourovka_20_27_every_prime`: for every prime `p` there is a counterexample.

For odd `p` the example is the group of order `2 * p ^ 4` of all maps
`(z, w) ↦ (e * z + b, w + r * z ^ 2 + s * z + t)` of the plane over `ZMod p`, with `e = 1` or `-1`.
For `p = 2` it is `C₈ ⋊ S₄` (order 192), where a permutation acts by its sign.
In both cases some power `p ^ k` divides the order of every centralizer, and is equal to the order
of the centralizer of a `p`-element.
-/

namespace Kourovka2027

/-- `G` has a normal `p`-complement: a normal subgroup of order prime to `p` whose index is a
power of `p`. -/
def HasNormalPComplement (p : ℕ) (G : Type*) [Group G] : Prop :=
  ∃ N : Subgroup G, N.Normal ∧ (Nat.card N).Coprime p ∧ ∃ k : ℕ, N.index = p ^ k

/-- `|x^G|_p`, the largest power of `p` that divides the size of the conjugacy class of `x`. -/
noncomputable def classPPart (p : ℕ) {G : Type*} [Group G] (x : G) : ℕ :=
  p ^ (Nat.card (conjugatesOf x)).factorization p

/-- The question of Problem 20.27 for one prime `p`. -/
def Question (p : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (g : G), (∃ k : ℕ, orderOf g = p ^ k) →
    (∀ x : G, classPPart p x ≤ classPPart p g) → HasNormalPComplement p G

/-! ### Checks of the definitions -/

/-- `classPPart` is what the Notebook says: the largest power of `p` dividing the class size. -/
theorem classPPart_isGreatest {p : ℕ} (hp : p.Prime) {G : Type*} [Group G] [Finite G] (x : G) :
    IsGreatest {m : ℕ | (∃ k, m = p ^ k) ∧ m ∣ Nat.card (conjugatesOf x)} (classPPart p x) := by
  have h0 : Nat.card (conjugatesOf x) ≠ 0 := by
    have : Nonempty (conjugatesOf x) := ⟨⟨x, mem_conjugatesOf_self⟩⟩
    exact Nat.card_pos.ne'
  refine ⟨⟨⟨_, rfl⟩, Nat.ordProj_dvd _ _⟩, ?_⟩
  rintro m ⟨⟨k, rfl⟩, hk⟩
  exact Nat.pow_le_pow_right hp.pos ((hp.pow_dvd_iff_le_factorization h0).1 hk)

/-- The definition of a normal `p`-complement agrees with the other usual one: a normal subgroup
that is a complement of a Sylow `p`-subgroup. -/
theorem hasNormalPComplement_iff {p : ℕ} (hp : p.Prime) {G : Type*} [Group G] [Finite G] :
    HasNormalPComplement p G ↔
      ∃ (N : Subgroup G) (P : Sylow p G), N.Normal ∧ N.IsComplement' (P : Subgroup G) := by
  have := Fact.mk hp
  constructor
  · rintro ⟨N, hN, hc, k, hk⟩
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    refine ⟨N, P, hN, ?_⟩
    have hG : Nat.card N * p ^ k = Nat.card G := by rw [← hk, N.card_mul_index]
    have hP : Nat.card P = p ^ k := by
      rw [P.card_eq_multiplicity, ← hG, Nat.factorization_mul_apply_of_coprime (hc.pow_right k),
        Nat.factorization_eq_zero_of_not_dvd ((hp.coprime_iff_not_dvd).1 hc.symm),
        Nat.factorization_pow_self hp, zero_add]
    exact Subgroup.isComplement'_of_coprime (by rw [hP, hG]) (by rw [hP]; exact hc.pow_right k)
  · rintro ⟨N, P, hN, hc⟩
    have hi : N.index = Nat.card P := hc.symm.index_eq_card
    refine ⟨N, hN, ?_, ?_⟩
    · have : (P : Subgroup G).index = Nat.card N := hc.index_eq_card
      rw [← this]
      exact ((hp.coprime_iff_not_dvd).2 P.not_dvd_index).symm
    · rw [hi]
      exact (IsPGroup.iff_card).1 P.isPGroup

/-! ### Two general lemmas -/

/-- If `p ^ k` divides the order of every centralizer and `g` has a centralizer of order `p ^ k`,
then the class size of `g` has the largest `p`-part. -/
theorem classPPart_le {p k : ℕ} (hp : p.Prime) {G : Type*} [Group G] [Finite G] {g : G}
    (hall : ∀ x : G, p ^ k ∣ Nat.card (Subgroup.centralizer {x}))
    (hg : Nat.card (Subgroup.centralizer {g}) = p ^ k) (x : G) :
    classPPart p x ≤ classPPart p g := by
  have key : ∀ y : G, (Nat.card (Subgroup.centralizer {y})).factorization p +
      (Nat.card (conjugatesOf y)).factorization p = (Nat.card G).factorization p := by
    intro y
    have h : Nat.card (Subgroup.centralizer {y}) * Nat.card (conjugatesOf y) = Nat.card G := by
      rw [← (Subgroup.centralizer {y}).card_mul_index, Subgroup.index_centralizer_eq_ncard]
      rfl
    have h1 : Nat.card (Subgroup.centralizer {y}) ≠ 0 := Nat.card_pos.ne'
    have h2 : Nat.card (conjugatesOf y) ≠ 0 := by
      rintro h0
      rw [h0, mul_zero] at h
      exact Nat.card_pos.ne h
    rw [← h, Nat.factorization_mul h1 h2, Finsupp.add_apply]
  have hx := key x
  have hg' := key g
  rw [hg, Nat.factorization_pow_self hp] at hg'
  have hk : k ≤ (Nat.card (Subgroup.centralizer {x})).factorization p :=
    (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').1 (hall x)
  exact Nat.pow_le_pow_right hp.pos (by omega)

/-- A normal `p`-complement contains every element whose order is prime to `p`. -/
theorem mem_of_pow_eq_one {p k m : ℕ} {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    (hi : N.index = p ^ k) (hm : m.Coprime p) {x : G} (hx : x ^ m = 1) : x ∈ N := by
  rw [← QuotientGroup.eq_one_iff]
  have h1 : (x : G ⧸ N) ^ m = 1 := by rw [← QuotientGroup.mk_pow, hx, QuotientGroup.mk_one]
  have h2 : (x : G ⧸ N) ^ p ^ k = 1 := by
    rw [← hi, Subgroup.index_eq_card]
    exact pow_card_eq_one'
  exact (pow_eq_one_iff_of_coprime (hm.pow_right k)).1 ⟨h1, h2⟩

/-- A normal `p`-complement contains no nontrivial `p`-element. -/
theorem eq_one_of_mem {p j : ℕ} {G : Type*} [Group G] {N : Subgroup G}
    (hc : (Nat.card N).Coprime p) {x : G} (hxN : x ∈ N) (hx : x ^ p ^ j = 1) : x = 1 := by
  have h1 : x ^ Nat.card N = 1 :=
    congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hxN⟩ : N)))
  rw [← orderOf_eq_one_iff]
  exact Nat.eq_one_of_dvd_coprimes (hc.pow_right j) (orderOf_dvd_of_pow_eq_one h1)
    (orderOf_dvd_of_pow_eq_one hx)

/-! ### Odd primes: a group of order `2 * p ^ 4` -/

/-- The map `(z, w) ↦ (e * z + b, w + r * z ^ 2 + s * z + t)` of the plane over `ZMod p`. -/
@[ext] structure PlaneMap (p : ℕ) where
  /-- the sign -/
  e : ℤˣ
  /-- the shift -/
  b : ZMod p
  /-- coefficient of `z ^ 2` -/
  r : ZMod p
  /-- coefficient of `z` -/
  s : ZMod p
  /-- constant coefficient -/
  t : ZMod p

namespace PlaneMap

variable {p : ℕ}

/-- The sign as an element of `ZMod p`. -/
def sg (p : ℕ) (e : ℤˣ) : ZMod p := ((e : ℤ) : ZMod p)

@[simp] lemma sg_one : sg p 1 = 1 := by simp [sg]
@[simp] lemma sg_neg_one : sg p (-1) = -1 := by simp [sg]
lemma sg_mul (e f : ℤˣ) : sg p (e * f) = sg p e * sg p f := by simp [sg]
lemma sg_sq (e : ℤˣ) : sg p e ^ 2 = 1 := by
  rcases Int.units_eq_one_or e with h | h <;> simp [h]

/-- The map itself. -/
def toFun (x : PlaneMap p) (v : ZMod p × ZMod p) : ZMod p × ZMod p :=
  (sg p x.e * v.1 + x.b, v.2 + x.r * v.1 ^ 2 + x.s * v.1 + x.t)

instance : Mul (PlaneMap p) :=
  ⟨fun x y => ⟨x.e * y.e, sg p x.e * y.b + x.b, x.r + y.r,
    y.s + 2 * x.r * sg p y.e * y.b + x.s * sg p y.e, y.t + x.r * y.b ^ 2 + x.s * y.b + x.t⟩⟩
instance : One (PlaneMap p) := ⟨⟨1, 0, 0, 0, 0⟩⟩
instance : Inv (PlaneMap p) :=
  ⟨fun x => ⟨x.e, -(sg p x.e * x.b), -x.r, 2 * x.r * x.b - x.s * sg p x.e,
    -(x.r * x.b ^ 2) + x.s * sg p x.e * x.b - x.t⟩⟩

@[simp] lemma mul_e (x y : PlaneMap p) : (x * y).e = x.e * y.e := rfl
@[simp] lemma mul_b (x y : PlaneMap p) : (x * y).b = sg p x.e * y.b + x.b := rfl
@[simp] lemma mul_r (x y : PlaneMap p) : (x * y).r = x.r + y.r := rfl
@[simp] lemma mul_s (x y : PlaneMap p) :
    (x * y).s = y.s + 2 * x.r * sg p y.e * y.b + x.s * sg p y.e := rfl
@[simp] lemma mul_t (x y : PlaneMap p) :
    (x * y).t = y.t + x.r * y.b ^ 2 + x.s * y.b + x.t := rfl
@[simp] lemma one_e : (1 : PlaneMap p).e = 1 := rfl
@[simp] lemma one_b : (1 : PlaneMap p).b = 0 := rfl
@[simp] lemma one_r : (1 : PlaneMap p).r = 0 := rfl
@[simp] lemma one_s : (1 : PlaneMap p).s = 0 := rfl
@[simp] lemma one_t : (1 : PlaneMap p).t = 0 := rfl
@[simp] lemma inv_e (x : PlaneMap p) : (x⁻¹).e = x.e := rfl
@[simp] lemma inv_b (x : PlaneMap p) : (x⁻¹).b = -(sg p x.e * x.b) := rfl
@[simp] lemma inv_r (x : PlaneMap p) : (x⁻¹).r = -x.r := rfl
@[simp] lemma inv_s (x : PlaneMap p) : (x⁻¹).s = 2 * x.r * x.b - x.s * sg p x.e := rfl
@[simp] lemma inv_t (x : PlaneMap p) :
    (x⁻¹).t = -(x.r * x.b ^ 2) + x.s * sg p x.e * x.b - x.t := rfl

/-- The multiplication is composition of maps. -/
theorem toFun_mul (x y : PlaneMap p) (v : ZMod p × ZMod p) :
    (x * y).toFun v = x.toFun (y.toFun v) := by
  have h := sg_sq (p := p) y.e
  ext
  · simp only [toFun, mul_e, mul_b, sg_mul]; ring
  · simp only [toFun, mul_r, mul_s, mul_t]
    linear_combination (-(x.r * v.1 ^ 2)) * h

instance : Group (PlaneMap p) :=
  Group.ofLeftAxioms
    (by
      intro x y z
      have hy := sg_sq (p := p) y.e
      ext
      · simp [mul_assoc]
      · simp only [mul_b, mul_e, sg_mul]; ring
      · simp only [mul_r]; ring
      · simp only [mul_s, mul_r, mul_e, mul_b, sg_mul]
        linear_combination (-2 * x.r * sg p z.e * z.b) * hy
      · simp only [mul_s, mul_r, mul_t, mul_b]
        linear_combination (-x.r * z.b ^ 2) * hy)
    (by intro x; ext <;> simp)
    (by
      intro x
      have hx := sg_sq (p := p) x.e
      ext
      · simp
      · simp
      · simp
      · simp only [mul_s, inv_r, inv_s, one_s]
        linear_combination (-x.s) * hx
      · simp only [mul_t, inv_r, inv_s, inv_t, one_t]
        ring)

/-- A plane map is given by its five coefficients. -/
def equivProd (p : ℕ) : PlaneMap p ≃ ℤˣ × ZMod p × ZMod p × ZMod p × ZMod p where
  toFun x := (x.e, x.b, x.r, x.s, x.t)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [NeZero p] : Finite (PlaneMap p) := Finite.of_equiv _ (equivProd p).symm

/-- The order of the group is `2 * p ^ 4`. -/
theorem card_eq (p : ℕ) : Nat.card (PlaneMap p) = 2 * p ^ 4 := by
  rw [Nat.card_congr (equivProd p)]
  simp only [Nat.card_prod, Nat.card_zmod]
  rw [Nat.card_eq_fintype_card, Fintype.card_units_int]
  ring

/-- The maps with sign `1`; a Sylow `p`-subgroup when `p` is odd. -/
def plus (p : ℕ) : Subgroup (PlaneMap p) where
  carrier := {x | x.e = 1}
  one_mem' := rfl
  mul_mem' {x y} hx hy := by
    change x.e * y.e = 1
    rw [show x.e = 1 from hx, show y.e = 1 from hy, one_mul]
  inv_mem' {x} hx := hx

lemma mem_plus {x : PlaneMap p} : x ∈ plus p ↔ x.e = 1 := Iff.rfl

theorem card_plus (p : ℕ) : Nat.card (plus p) = p ^ 4 := by
  let f : plus p ≃ ZMod p × ZMod p × ZMod p × ZMod p :=
    { toFun := fun x => (x.1.b, x.1.r, x.1.s, x.1.t)
      invFun := fun v => ⟨⟨1, v.1, v.2.1, v.2.2.1, v.2.2.2⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨e, b, r, s, t⟩, h⟩
        have h' : e = 1 := h
        subst h'
        rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr f]
  simp only [Nat.card_prod, Nat.card_zmod]
  ring

theorem pow_eq_one_of_mem_plus {x : PlaneMap p} (hx : x ∈ plus p) : x ^ p ^ 4 = 1 := by
  have h := pow_card_eq_one' (x := (⟨x, hx⟩ : plus p))
  rw [card_plus] at h
  exact congrArg Subtype.val h

lemma mem_centralizer {x y : PlaneMap p} : y ∈ Subgroup.centralizer {x} ↔ y * x = x * y :=
  Subgroup.mem_centralizer_singleton_iff

/-- Every centralizer has order divisible by `p ^ 2`. -/
theorem sq_dvd_card_centralizer (hp : p.Prime) (hp2 : p ≠ 2) (x : PlaneMap p) :
    p ^ 2 ∣ Nat.card (Subgroup.centralizer {x}) := by
  have := Fact.mk hp
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
  -- it is enough to find `p ^ 2` elements with sign `1` in the centralizer
  suffices h : ∃ f : ZMod p × ZMod p → PlaneMap p, Function.Injective f ∧
      ∀ v, f v ∈ Subgroup.centralizer {x} ⊓ plus p by
    obtain ⟨f, hf, hmem⟩ := h
    have hle : p ^ 2 ≤ Nat.card (Subgroup.centralizer {x} ⊓ plus p : Subgroup (PlaneMap p)) := by
      have := Nat.card_le_card_of_injective
        (fun v => (⟨f v, hmem v⟩ : (Subgroup.centralizer {x} ⊓ plus p : Subgroup (PlaneMap p))))
        (fun v w h => hf (congrArg Subtype.val h))
      simpa [Nat.card_prod, Nat.card_zmod, sq] using this
    have hdvd : Nat.card (Subgroup.centralizer {x} ⊓ plus p : Subgroup (PlaneMap p)) ∣ p ^ 4 := by
      rw [← card_plus]
      exact Subgroup.card_dvd_of_le inf_le_right
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 hdvd
    rw [hj] at hle
    have h2j : 2 ≤ j := (Nat.pow_le_pow_iff_right hp.one_lt).1 hle
    exact ((pow_dvd_pow p h2j).trans (dvd_of_eq hj.symm)).trans
      (Subgroup.card_dvd_of_le inf_le_left)
  rcases Int.units_eq_one_or x.e with he | he
  · by_cases hb : x.b = 0
    · -- all maps `w ↦ w + s z + t` commute with `x`
      refine ⟨fun v => ⟨1, 0, 0, v.1, v.2⟩, ?_, ?_⟩
      · rintro ⟨a, b⟩ ⟨c, d⟩ h
        simp only [PlaneMap.mk.injEq] at h
        simp [h.2.2.2.1, h.2.2.2.2]
      · intro v
        refine Subgroup.mem_inf.2 ⟨mem_centralizer.2 ?_, rfl⟩
        ext <;> simp [he, hb, add_comm]
    · -- solve the equation of commuting maps for every shift `v.1`
      refine ⟨fun v => ⟨1, v.1, x.r * v.1 / x.b,
        (x.r * v.1 ^ 2 + x.s * v.1 - x.r * v.1 * x.b) / x.b, v.2⟩, ?_, ?_⟩
      · rintro ⟨a, b⟩ ⟨c, d⟩ h
        simp only [PlaneMap.mk.injEq] at h
        simp [h.2.1, h.2.2.2.2]
      · intro v
        refine Subgroup.mem_inf.2 ⟨mem_centralizer.2 ?_, rfl⟩
        ext
        · simp [he]
        · simp [he, add_comm]
        · simp [add_comm]
        · simp only [mul_s, he, sg_one]
          field_simp
          ring
        · simp only [mul_t]
          field_simp
          ring
  · -- the maps `w ↦ w + u (z - b / 2) ^ 2 + v` commute with `x`
    refine ⟨fun v => ⟨1, 0, v.1, -(v.1 * x.b), v.2⟩, ?_, ?_⟩
    · rintro ⟨a, b⟩ ⟨c, d⟩ h
      simp only [PlaneMap.mk.injEq] at h
      simp [h.2.2.1, h.2.2.2.2]
    · intro v
      refine Subgroup.mem_inf.2 ⟨mem_centralizer.2 ?_, rfl⟩
      ext
      · simp [he]
      · simp [he]
      · simp [add_comm]
      · simp only [mul_s, he, sg_neg_one, sg_one]
        ring
      · simp only [mul_t]
        ring

/-- The shift `(z, w) ↦ (z + 1, w)`. -/
def shift (p : ℕ) : PlaneMap p := ⟨1, 1, 0, 0, 0⟩

/-- The reflection `(z, w) ↦ (-z, w)`. -/
def refl (p : ℕ) : PlaneMap p := ⟨-1, 0, 0, 0, 0⟩

/-- The centralizer of the shift has order exactly `p ^ 2`. -/
theorem card_centralizer_shift (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card (Subgroup.centralizer {shift p}) = p ^ 2 := by
  have := Fact.mk hp
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
  refine le_antisymm ?_ (Nat.le_of_dvd Nat.card_pos (sq_dvd_card_centralizer hp hp2 _))
  have hinj : Function.Injective
      (fun y : Subgroup.centralizer {shift p} => ((y.1.b, y.1.t) : ZMod p × ZMod p)) := by
    have key : ∀ y ∈ Subgroup.centralizer {shift p}, y.e = 1 ∧ y.r = 0 ∧ y.s = 0 := by
      intro y hy
      have h := mem_centralizer.1 hy
      have hb := congrArg PlaneMap.b h
      have hs := congrArg PlaneMap.s h
      have ht := congrArg PlaneMap.t h
      simp only [mul_b, mul_s, mul_t, shift, sg_one] at hb hs ht
      have he : y.e = 1 := by
        rcases Int.units_eq_one_or y.e with he | he
        · exact he
        · rw [he, sg_neg_one] at hb
          exact absurd (by linear_combination -hb) two
      have hr : y.r = 0 := by
        have : 2 * y.r = 0 := by linear_combination hs
        exact (mul_eq_zero.1 this).resolve_left two
      refine ⟨he, hr, ?_⟩
      rw [hr] at ht
      linear_combination ht
    rintro ⟨y, hy⟩ ⟨z, hz⟩ h
    obtain ⟨h1, h2, h3⟩ := key y hy
    obtain ⟨k1, k2, k3⟩ := key z hz
    simp only [Prod.mk.injEq] at h
    apply Subtype.ext
    ext
    · rw [h1, k1]
    · exact h.1
    · rw [h2, k2]
    · rw [h3, k3]
    · exact h.2
  simpa [Nat.card_prod, Nat.card_zmod, sq] using Nat.card_le_card_of_injective _ hinj

/-- For odd `p` the group has no normal `p`-complement. -/
theorem not_hasNormalPComplement (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ HasNormalPComplement p (PlaneMap p) := by
  have := Fact.mk hp
  rintro ⟨N, hN, hc, k, hk⟩
  have hrefl : refl p ∈ N := by
    apply mem_of_pow_eq_one (m := 2) hk ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2))
    rw [sq]
    ext <;> simp [refl]
  -- the commutator of the reflection and the shift is the shift by `-2`
  have hcomm : refl p * (shift p * (refl p)⁻¹ * (shift p)⁻¹) ∈ N :=
    N.mul_mem hrefl (hN.conj_mem _ (N.inv_mem hrefl) _)
  have h1 := eq_one_of_mem (j := 4) hc hcomm
    (pow_eq_one_of_mem_plus (mem_plus.2 (by simp [refl, shift])))
  have h2 := congrArg PlaneMap.b h1
  simp only [mul_b, mul_e, inv_b, inv_e, one_b, refl, shift, sg_one, sg_neg_one, one_mul] at h2
  have h3 : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -h2
  rw [ZMod.natCast_eq_zero_iff] at h3
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h3)

end PlaneMap

/-- The answer is no for every odd prime. -/
theorem not_question_of_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ Question p := by
  have := Fact.mk hp
  intro h
  refine PlaneMap.not_hasNormalPComplement hp hp2 (h (PlaneMap p) (PlaneMap.shift p) ?_
    (classPPart_le hp (PlaneMap.sq_dvd_card_centralizer hp hp2)
      (PlaneMap.card_centralizer_shift hp hp2)))
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1
    (orderOf_dvd_of_pow_eq_one (PlaneMap.pow_eq_one_of_mem_plus (x := PlaneMap.shift p) rfl))
  exact ⟨j, hj⟩

/-! ### The prime 2: `C₈ ⋊ S₄` -/

/-- A permutation acts on the cyclic group of order 8 by its sign. -/
def signAct : Equiv.Perm (Fin 4) →* MulAut (Multiplicative (ZMod 8)) :=
  (MulAutMultiplicative (ZMod 8)).symm.toMonoidHom.comp
    ((DistribMulAction.toAddAut ℤˣ (ZMod 8)).comp Equiv.Perm.sign)

/-- The group `C₈ ⋊ S₄` of order 192. -/
abbrev G₂ : Type := Multiplicative (ZMod 8) ⋊[signAct] Equiv.Perm (Fin 4)

instance : Finite G₂ := Finite.of_equiv _ SemidirectProduct.equivProd.symm

theorem card_G₂ : Nat.card G₂ = 192 := by
  rw [SemidirectProduct.card, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card,
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rfl

/-- The pairs `(b, r)` that commute with `(a, s)` in `C₈ ⋊ S₄`, the cyclic group written
additively. -/
def commPairs (a : ZMod 8) (s : Equiv.Perm (Fin 4)) : Finset (ZMod 8 × Equiv.Perm (Fin 4)) :=
  Finset.univ.filter fun y =>
    y.1 + ((y.2.sign : ℤˣ) : ℤ) • a = a + ((s.sign : ℤˣ) : ℤ) • y.1 ∧ y.2 * s = s * y.2

theorem card_centralizer_G₂ (x : G₂) :
    Nat.card (Subgroup.centralizer {x}) = (commPairs x.left.toAdd x.right).card := by
  have comm (y : G₂) : y ∈ Subgroup.centralizer {x} ↔
      (y.left.toAdd, y.right) ∈ commPairs x.left.toAdd x.right := by
    rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, SemidirectProduct.ext_iff,
      commPairs, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, SemidirectProduct.mul_right]
    rw [← Multiplicative.toAdd.injective.eq_iff]
    rfl
  let e : Subgroup.centralizer {x} ≃ commPairs x.left.toAdd x.right :=
    { toFun := fun y => ⟨(y.1.left.toAdd, y.1.right), (comm y.1).1 y.2⟩
      invFun := fun v => ⟨⟨Multiplicative.ofAdd v.1.1, v.1.2⟩, (comm _).2 v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Every centralizer has order divisible by 8 (the kernel checks all 192 pairs against all 192
pairs). -/
theorem dvd_card_commPairs :
    ∀ (s : Equiv.Perm (Fin 4)) (a : ZMod 8), 8 ∣ (commPairs a s).card := by
  decide +kernel

/-- The transposition `(0 1)` as an element of `C₈ ⋊ S₄`. -/
def swapG₂ : G₂ := SemidirectProduct.inr (Equiv.swap 0 1)

theorem card_commPairs_swap : (commPairs 0 (Equiv.swap 0 1)).card = 8 := by
  decide +kernel

theorem not_hasNormalPComplement_G₂ : ¬ HasNormalPComplement 2 G₂ := by
  rintro ⟨N, hN, hc, k, hk⟩
  -- two 3-cycles lie in a normal 2-complement, but their product has order 2
  let emb : Equiv.Perm (Fin 4) →* G₂ := SemidirectProduct.inr
  let u : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
  let v : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 3
  have mem (s : Equiv.Perm (Fin 4)) (hs : s ^ 3 = 1) : emb s ∈ N :=
    mem_of_pow_eq_one (m := 3) hk (by decide) (by rw [← map_pow, hs, map_one])
  have huv : emb (u * v) ∈ N := by
    rw [map_mul]
    exact N.mul_mem (mem u (by decide)) (mem v (by decide))
  have h1 : emb (u * v) = 1 := by
    refine eq_one_of_mem (p := 2) (j := 1) hc huv ?_
    rw [← map_pow, show (u * v) ^ 2 ^ 1 = 1 by decide, map_one]
  rw [← map_one emb] at h1
  exact absurd (SemidirectProduct.inr_injective h1) (by decide)

/-- The answer is no for the prime 2. -/
theorem not_question_two : ¬ Question 2 := by
  intro h
  refine not_hasNormalPComplement_G₂ (h G₂ swapG₂ ?_
    (classPPart_le (k := 3) Nat.prime_two (fun x => ?_) ?_))
  · refine (Nat.dvd_prime_pow (m := 1) Nat.prime_two).1 (orderOf_dvd_of_pow_eq_one ?_) |>.imp
      fun _ h => h.2
    rw [swapG₂, ← map_pow, show (Equiv.swap 0 1 : Equiv.Perm (Fin 4)) ^ 2 ^ 1 = 1 by decide,
      map_one]
  · rw [card_centralizer_G₂]
    exact dvd_card_commPairs _ _
  · rw [card_centralizer_G₂]
    exact card_commPairs_swap

/-! ### The answer -/

/-- For every prime `p` the answer to Problem 20.27 is no. -/
theorem kourovka_20_27_every_prime {p : ℕ} (hp : p.Prime) : ¬ Question p := by
  rcases eq_or_ne p 2 with rfl | h
  · exact not_question_two
  · exact not_question_of_odd hp h

/-- **Kourovka Notebook, Problem 20.27.** The statement asked for, over all finite groups and all
primes, is false. -/
theorem kourovka_20_27 :
    ¬ ∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G] [Finite G] (g : G),
      (∃ k : ℕ, orderOf g = p ^ k) → (∀ x : G, classPPart p x ≤ classPPart p g) →
        HasNormalPComplement p G :=
  fun h => kourovka_20_27_every_prime Nat.prime_two (h 2 Nat.prime_two)

end Kourovka2027
