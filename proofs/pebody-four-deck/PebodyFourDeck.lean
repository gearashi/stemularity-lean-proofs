module

public import Mathlib

@[expose] public section

/-!
# Pebody's Conjecture 8.1: four-element patterns determine every subset of an even cyclic group

`copies A T` is the number of different translates of the pattern `T` that lie inside `A`.

* `Pebody.four_deck`: for every `n ≥ 1`, two subsets of `ZMod n` with the same number of copies of
  every pattern with at most four elements are translates of each other.
* `Pebody.three_deck_fails`: for every even `n > 10` patterns with at most three elements do not suffice.
* `Pebody.pebody_conjecture`: for every even `n > 10` the least sufficient pattern size is exactly 4.

The proof follows the argument of O. Babanskyy, "Binary Reconstruction from the Fourth Deck"
(September 2026), with some steps replaced: the characters are glued by one general Chinese
remainder statement, and zero-sum relations are lifted by writing `2a` as a sum of two units.
The three-element part follows T. Keleti and M. N. Kolountzakis, Theorem 2.22 (2006).
-/

open Finset
namespace Pebody
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-! ### Part A: arithmetic in `ZMod n` -/

theorem two_units (n : ℕ) : 0 < n → ∀ a : ZMod n, ∃ u v : (ZMod n)ˣ, (u : ZMod n) + v = 2 * a := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro _ a
    have := Fact.mk hp
    have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
    let φ := ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)
    have key : ∀ x : ZMod (p ^ k), φ x ≠ 0 → IsUnit x := by
      intro x hx
      have h1 : ((x.val : ℕ) : ZMod (p ^ k)) = x := ZMod.natCast_zmod_val x
      rw [← h1] at hx ⊢
      rw [ZMod.isUnit_iff_coprime]
      rw [map_natCast] at hx
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
      intro hd
      exact hx ((ZMod.natCast_eq_zero_iff _ _).2 hd)
    by_cases h : φ (2 * a - 1) = 0
    · have h2 : (2 : ZMod p) * φ a = 1 := by
        have : φ (2 * a - 1) = 2 * φ a - 1 := by simp [map_ofNat]
        rw [this] at h
        exact sub_eq_zero.1 h
      have h3 : φ 2 ≠ 0 := by
        rw [map_ofNat]
        intro h0
        rw [h0, zero_mul] at h2
        exact zero_ne_one h2
      have h4 : φ (2 * a - 2) ≠ 0 := by
        have : φ (2 * a - 2) = -1 := by
          rw [map_sub, map_mul, map_ofNat, h2]; norm_num
        rw [this]; exact neg_ne_zero.2 one_ne_zero
      obtain ⟨u, hu⟩ := key _ h3
      obtain ⟨v, hv⟩ := key _ h4
      exact ⟨u, v, by rw [hu, hv]; ring⟩
    · obtain ⟨v, hv⟩ := key _ h
      exact ⟨1, v, by rw [hv]; push_cast; ring⟩
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | one => intro _ a; exact ⟨1, 1, Subsingleton.elim _ _⟩
  | coprime a b ha hb hab iha ihb =>
    intro _ x
    let e := ZMod.chineseRemainder hab
    obtain ⟨u1, v1, h1⟩ := iha (by omega) (e x).1
    obtain ⟨u2, v2, h2⟩ := ihb (by omega) (e x).2
    let E := Units.mapEquiv e.symm.toMulEquiv
    refine ⟨E (MulEquiv.prodUnits.symm (u1, u2)), E (MulEquiv.prodUnits.symm (v1, v2)), ?_⟩
    apply e.injective
    have : ∀ y : (ZMod a × ZMod b)ˣ, ((E y : (ZMod (a * b))ˣ) : ZMod (a * b)) = e.symm (y : ZMod a × ZMod b) :=
      fun y => rfl
    rw [map_add, this, this, map_mul, map_ofNat, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    ext
    · exact h1
    · exact h2

theorem exists_mul_of_gcd {n : ℕ} [NeZero n] (x y : ZMod n) (h : Nat.gcd x.val n ∣ y.val) :
    ∃ c, y = c * x := by
  obtain ⟨t, ht⟩ := h
  have h1 := congrArg (Int.cast : ℤ → ZMod n) (Nat.gcd_eq_gcd_ab x.val n)
  push_cast at h1
  rw [ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero] at h1
  refine ⟨t * ((x.val.gcdA n : ℤ) : ZMod n), ?_⟩
  rw [← ZMod.natCast_zmod_val y, ht]
  push_cast
  rw [h1]; ring

theorem exists_mul_of_ann {n : ℕ} [NeZero n] (x y : ZMod n) (h : ∀ a : ZMod n, a * x = 0 → a * y = 0) :
    ∃ c, y = c * x := by
  apply exists_mul_of_gcd
  set g := Nat.gcd x.val n with hg
  have hgn : g ∣ n := Nat.gcd_dvd_right _ _
  have hgx : g ∣ x.val := Nat.gcd_dvd_left _ _
  have hn : 0 < n := NeZero.pos n
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hgn hn
  have h1 : ((n / g : ℕ) : ZMod n) * x = 0 := by
    rw [← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    obtain ⟨t, ht⟩ := hgx
    rw [ht, ← mul_assoc, Nat.div_mul_cancel hgn]
    exact dvd_mul_right _ _
  have h2 := h _ h1
  rw [← ZMod.natCast_zmod_val y, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h2
  obtain ⟨m, hm⟩ := hgn
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, mul_zero] at hm; omega
    · exact h0
  have h3 : n / g = m := by rw [hm]; exact Nat.mul_div_cancel_left m hgpos
  rw [h3] at h2
  have h4 : m * g ∣ m * y.val := by
    have : n = m * g := by rw [hm, mul_comm]
    rwa [← this]
  exact Nat.dvd_of_mul_dvd_mul_left hmpos h4

theorem gcd_lcm_dvd (a b k : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (z : ℕ) (h1 : Nat.gcd a k ∣ z)
    (h2 : Nat.gcd b k ∣ z) : Nat.gcd (Nat.lcm a b) k ∣ z := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p i hp hd
  have h3 : p ^ i ∣ Nat.lcm a b := hd.trans (Nat.gcd_dvd_left _ _)
  have h4 : p ^ i ∣ k := hd.trans (Nat.gcd_dvd_right _ _)
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha hb), Nat.factorization_lcm ha hb,
    Finsupp.sup_apply, le_sup_iff, ← hp.pow_dvd_iff_le_factorization ha,
    ← hp.pow_dvd_iff_le_factorization hb] at h3
  rcases h3 with h3 | h3
  · exact (Nat.dvd_gcd h3 h4).trans h1
  · exact (Nat.dvd_gcd h3 h4).trans h2

theorem crt {ι : Type*} [DecidableEq ι] (s : Finset ι) (m : ι → ℕ) (hm : ∀ i, m i ≠ 0) (c : ι → ℤ)
    (H : ∀ i ∈ s, ∀ j ∈ s, ((Nat.gcd (m i) (m j) : ℕ) : ℤ) ∣ c i - c j) :
    ∃ h : ℤ, ∀ i ∈ s, (m i : ℤ) ∣ h - c i := by
  suffices ∃ (h : ℤ) (L : ℕ), L ≠ 0 ∧ (∀ i ∈ s, (m i : ℤ) ∣ h - c i) ∧ (∀ i ∈ s, m i ∣ L) ∧
      ∀ k z : ℕ, (∀ i ∈ s, Nat.gcd (m i) k ∣ z) → Nat.gcd L k ∣ z by
    obtain ⟨h, _, _, h1, _⟩ := this
    exact ⟨h, h1⟩
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, one_ne_zero, by simp, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨h, L, hL, h1, h2, h3⟩ := ih (fun i hi j hj =>
      H i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
    have h4 : Nat.gcd L (m a) ∣ (h - c a).natAbs := by
      apply h3
      intro i hi
      have e1 : ((Nat.gcd (m i) (m a) : ℕ) : ℤ) ∣ h - c i :=
        (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left _ _)).trans (h1 i hi)
      have e2 := H i (mem_insert_of_mem hi) a (mem_insert_self _ _)
      have e3 := dvd_add e1 e2
      rw [sub_add_sub_cancel] at e3
      exact Int.natCast_dvd.1 e3
    have h5 : ((Int.gcd (L : ℤ) (m a : ℤ) : ℕ) : ℤ) ∣ h - c a := by
      rw [Int.gcd_natCast_natCast]; exact Int.natCast_dvd.2 h4
    obtain ⟨q, hq⟩ := h5
    have h6 := Int.gcd_eq_gcd_ab (L : ℤ) (m a : ℤ)
    refine ⟨h - L * (Int.gcdA L (m a) * q), Nat.lcm L (m a), Nat.lcm_ne_zero hL (hm a), ?_, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.1 hi with rfl | hi
      · refine ⟨Int.gcdB L (m i) * q, ?_⟩
        have : h - c i = (L * Int.gcdA L (m i) + (m i) * Int.gcdB L (m i)) * q := by rw [← h6]; exact hq
        linear_combination this
      · have e1 := h1 i hi
        have e2 : (m i : ℤ) ∣ L * (Int.gcdA L (m a) * q) :=
          (Int.natCast_dvd_natCast.2 (h2 i hi)).trans (dvd_mul_right _ _)
        have := dvd_sub e1 e2
        rwa [show h - ↑L * (Int.gcdA ↑L ↑(m a) * q) - c i = h - c i - ↑L * (Int.gcdA ↑L ↑(m a) * q) by ring]
    · intro i hi
      rcases mem_insert.1 hi with rfl | hi
      · exact Nat.dvd_lcm_right _ _
      · exact (h2 i hi).trans (Nat.dvd_lcm_left _ _)
    · intro k z hz
      apply gcd_lcm_dvd _ _ _ hL (hm a)
      · exact h3 k z (fun i hi => hz i (mem_insert_of_mem hi))
      · exact hz a (mem_insert_self _ _)

theorem glue {n : ℕ} [NeZero n] {ι : Type*} [DecidableEq ι] (s : Finset ι) (x y : ι → ZMod n)
    (H : ∀ i ∈ s, ∀ j ∈ s, ∀ a b : ZMod n, a * x i = b * x j → a * y i = b * y j) :
    ∃ h : ZMod n, ∀ i ∈ s, y i = h * x i := by
  have h1 : ∀ i, ∃ e : ZMod n, i ∈ s → y i = e * x i := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨c, hc⟩ := exists_mul_of_ann (x i) (y i) (fun a ha => by
        have := H i hi i hi a 0 (by rw [ha, zero_mul])
        rwa [zero_mul] at this)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose e he using h1
  have hn : 0 < n := NeZero.pos n
  have hord : ∀ z : ZMod n, addOrderOf z ∣ n := fun z => by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hpos : ∀ z : ZMod n, addOrderOf z ≠ 0 := fun z =>
    (Nat.pos_of_dvd_of_pos (hord z) hn).ne'
  obtain ⟨h, hh⟩ := crt s (fun i => addOrderOf (x i)) (fun i => hpos _) (fun i => ((e i).val : ℤ)) (by
    intro i hi j hj
    set G := Nat.gcd (addOrderOf (x i)) (addOrderOf (x j)) with hG
    have hGn : G ∣ n := (Nat.gcd_dvd_left _ _).trans (hord _)
    have hGpos : 0 < G := Nat.pos_of_dvd_of_pos hGn hn
    set w : ZMod n := ((n / G : ℕ) : ZMod n) with hw
    have hGw : (G : ZMod n) * w = 0 := by
      rw [hw, ← Nat.cast_mul, Nat.mul_div_cancel' hGn, ZMod.natCast_self]
    have hordw : addOrderOf w = G := by
      rw [hw, ZMod.addOrderOf_coe _ hn.ne', Nat.gcd_eq_right (Nat.div_dvd_of_dvd hGn),
        Nat.div_div_self hGn hn.ne']
    have hmul : ∀ k, G ∣ addOrderOf (x k) → ∃ a, w = a * x k := by
      intro k hk
      apply exists_mul_of_ann
      intro a ha
      have : addOrderOf (x k) ∣ a.val := by
        rw [addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul, ZMod.natCast_zmod_val, ha]
      obtain ⟨t, ht⟩ := hk.trans this
      rw [← ZMod.natCast_zmod_val a, ht, Nat.cast_mul, mul_right_comm, hGw, zero_mul]
    obtain ⟨a, ha⟩ := hmul i (Nat.gcd_dvd_left _ _)
    obtain ⟨b, hb⟩ := hmul j (Nat.gcd_dvd_right _ _)
    have h2 := H i hi j hj a b (by rw [← ha, ← hb])
    rw [he i hi, he j hj, mul_left_comm, mul_left_comm b, ← ha, ← hb] at h2
    rw [← hordw, addOrderOf_dvd_iff_zsmul_eq_zero, zsmul_eq_mul]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_mul, h2, sub_self])
  refine ⟨(h : ZMod n), fun i hi => ?_⟩
  have := hh i hi
  rw [addOrderOf_dvd_iff_zsmul_eq_zero, zsmul_eq_mul] at this
  push_cast at this
  rw [ZMod.natCast_zmod_val, sub_mul, sub_eq_zero] at this
  rw [he i hi, this]

/-! #### Splitting `ZMod (2 ^ r * N)` with `N` odd -/

/-- In `ZMod (2 ^ r)`. -/
theorem dyadic (r j : ℕ) (s s' : ZMod (2 ^ r)) (hs : 2 ^ j * s ≠ 0) (hs' : 2 ^ (j + 1) * s' = 0) :
    ∃ c, s' = c * s := by
  have : NeZero (2 ^ r) := ⟨(pow_pos two_pos r).ne'⟩
  apply exists_mul_of_gcd
  obtain ⟨i, hir, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Nat.gcd_dvd_right s.val (2 ^ r))
  rw [hi]
  have h1 : i + j < r := by
    by_contra hc
    apply hs
    have : 2 ^ i ∣ s.val := hi ▸ Nat.gcd_dvd_left _ _
    obtain ⟨t, ht⟩ := this
    rw [← ZMod.natCast_zmod_val s, ht]
    have e : ((2 ^ j * (2 ^ i * t) : ℕ) : ZMod (2 ^ r)) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      refine Dvd.dvd.trans (pow_dvd_pow 2 (show r ≤ j + i by omega)) ?_
      rw [pow_add, ← mul_assoc]; exact dvd_mul_right _ _
    simpa using e
  have h2 : 2 ^ r ∣ 2 ^ (j + 1) * s'.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]; exact hs'
  have h3 : 2 ^ (j + 1) * 2 ^ (r - (j + 1)) ∣ 2 ^ (j + 1) * s'.val := by
    rw [← pow_add, show j + 1 + (r - (j + 1)) = r by omega]; exact h2
  have h4 := Nat.dvd_of_mul_dvd_mul_left (pow_pos two_pos _) h3
  exact (pow_dvd_pow 2 (by omega)).trans h4

theorem dyadic_even (r j : ℕ) (s s' : ZMod (2 ^ r)) (hs : 2 ^ j * s ≠ 0)
    (hs' : 2 ^ j * s' = 0) : ∃ t, s' = 2 * t * s := by
  have : NeZero (2 ^ r) := ⟨(pow_pos two_pos r).ne'⟩
  obtain ⟨c, hc⟩ := dyadic r j s s' hs (by rw [pow_succ, mul_right_comm, hs', zero_mul])
  rcases Nat.even_or_odd c.val with h | h
  · obtain ⟨t, ht⟩ := h
    refine ⟨t, ?_⟩
    rw [hc, ← ZMod.natCast_zmod_val c, ht]; push_cast; ring
  · exfalso
    have hu : IsUnit c := by
      rw [← ZMod.natCast_zmod_val c, ZMod.isUnit_iff_coprime]
      exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 h)
    apply hs
    rw [hc, mul_left_comm] at hs'
    exact (hu.mul_right_eq_zero).1 hs'

theorem dyadic_unit (r j : ℕ) (s s' : ZMod (2 ^ r)) (hs : 2 ^ j * s ≠ 0) (hs2 : 2 ^ (j + 1) * s = 0)
    (hs' : 2 ^ j * s' ≠ 0) (hs2' : 2 ^ (j + 1) * s' = 0) : ∃ u : (ZMod (2 ^ r))ˣ, s' = u * s := by
  have : NeZero (2 ^ r) := ⟨(pow_pos two_pos r).ne'⟩
  obtain ⟨c, hc⟩ := dyadic r j s s' hs hs2'
  rcases Nat.even_or_odd c.val with h | h
  · exfalso
    obtain ⟨t, ht⟩ := h
    apply hs'
    have : c = 2 * (t : ZMod (2 ^ r)) := by
      rw [← ZMod.natCast_zmod_val c, ht]; push_cast; ring
    rw [hc, this]
    have : (2 : ZMod (2 ^ r)) ^ j * (2 * t * s) = t * (2 ^ (j + 1) * s) := by ring
    rw [this, hs2, mul_zero]
  · have hu : IsUnit c := by
      rw [← ZMod.natCast_zmod_val c, ZMod.isUnit_iff_coprime]
      exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 h)
    obtain ⟨u, rfl⟩ := hu
    exact ⟨u, hc⟩

section split
variable {r N : ℕ} (hN : Odd N)
include hN

theorem isUnit_N : IsUnit ((N : ℕ) : ZMod (2 ^ r)) := by
  rw [ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 hN)

theorem isUnit_two : IsUnit (2 : ZMod N) := by
  have : ((2 : ℕ) : ZMod N) = 2 := by norm_cast
  rw [← this, ZMod.isUnit_iff_coprime]
  exact Nat.coprime_two_left.2 hN

/-- The dyadic part of `k` at height `j`. -/
theorem split_height (j : ℕ) (p : ZMod (2 ^ r) × ZMod N) :
    2 ^ j * (N : ZMod (2 ^ r) × ZMod N) * p = 0 ↔ 2 ^ j * p.1 = 0 := by
  have h1 := isUnit_N (r := r) hN
  constructor
  · intro h
    have := congrArg Prod.fst h
    simp only [Prod.fst_mul, Prod.pow_fst, Prod.fst_natCast, Prod.fst_zero, Prod.fst_ofNat] at this
    rw [mul_right_comm] at this
    exact (h1.mul_left_eq_zero).1 this
  · intro h
    ext
    · simp only [Prod.fst_mul, Prod.pow_fst, Prod.fst_natCast, Prod.fst_zero, Prod.fst_ofNat]
      rw [mul_right_comm, h, zero_mul]
    · simp

theorem split_tag (p : ZMod (2 ^ r) × ZMod N) :
    2 ^ r * p = 0 ↔ p.2 = 0 := by
  have h1 := (isUnit_two hN).pow r
  constructor
  · intro h
    have := congrArg Prod.snd h
    simp only [Prod.snd_mul, Prod.pow_snd, Prod.snd_zero, Prod.snd_ofNat] at this
    exact (h1.mul_right_eq_zero).1 this
  · intro h
    ext
    · have : (2 : ZMod (2 ^ r)) ^ r = 0 := by
        have := ZMod.natCast_self (2 ^ r)
        push_cast at this; exact this
      simp [this]
    · simp [h]

theorem coprime_split : Nat.Coprime (2 ^ r) N := Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hN)

/-- `k` low, `l` high, same odd tag: `k` is an even multiple of `l`. -/
theorem low_high (j : ℕ) (k l : ZMod (2 ^ r * N)) (hk : 2 ^ j * (N : ZMod (2 ^ r * N)) * k = 0)
    (hl : 2 ^ j * (N : ZMod (2 ^ r * N)) * l ≠ 0)
    (w : (ZMod (2 ^ r * N))ˣ) (hw : 2 ^ r * (w * k - l) = 0) : ∃ t, k = 2 * t * l := by
  let e := ZMod.chineseRemainder (coprime_split (r := r) hN)
  have e2 : e 2 = 2 := map_ofNat e 2
  have tr : ∀ i : ℕ, ∀ x, 2 ^ i * (N : ZMod (2 ^ r * N)) * x = 0 ↔ 2 ^ i * (e x).1 = 0 := by
    intro i x
    rw [← split_height hN, ← e.map_eq_zero_iff]; simp [e2]
  have hw' : (e (w * k - l)).2 = 0 := by
    rw [← split_tag hN, ← e.map_eq_zero_iff.2 hw]; simp [e2]
  rw [tr] at hk
  rw [Ne, tr] at hl
  obtain ⟨t, ht⟩ := dyadic_even r j _ _ hl hk
  obtain ⟨h2, hh2⟩ := isUnit_two hN
  let W := Units.map (e : ZMod (2 ^ r * N) →* ZMod (2 ^ r) × ZMod N) w
  have hW : (W : ZMod (2 ^ r) × ZMod N) = e w := rfl
  have hWi : (e w).2 * ((W⁻¹ : (ZMod (2 ^ r) × ZMod N)ˣ) : ZMod (2 ^ r) × ZMod N).2 = 1 := by
    rw [← hW, ← Prod.snd_mul, ← Units.val_mul, mul_inv_cancel]; rfl
  set wi := ((W⁻¹ : (ZMod (2 ^ r) × ZMod N)ˣ) : ZMod (2 ^ r) × ZMod N).2 with hwi
  rw [map_sub, map_mul, Prod.snd_sub, Prod.snd_mul, sub_eq_zero] at hw'
  refine ⟨e.symm (t, (h2⁻¹ : (ZMod N)ˣ) * wi), ?_⟩
  apply e.injective
  rw [map_mul, map_mul, map_ofNat, RingEquiv.apply_symm_apply]
  ext
  · simpa using ht
  · simp only [Prod.snd_mul, Prod.snd_ofNat]
    rw [← hw', ← hh2, ← mul_assoc, Units.mul_inv_cancel_left]
    linear_combination (-(e k).2) * hWi

/-- a low element of 2-power order is an even multiple of every high element. -/
theorem low_two (j : ℕ) (k l : ZMod (2 ^ r * N)) (hk : 2 ^ j * (N : ZMod (2 ^ r * N)) * k = 0)
    (hl : 2 ^ j * (N : ZMod (2 ^ r * N)) * l ≠ 0)
    (hk2 : 2 ^ r * k = 0) : ∃ t, k = 2 * t * l := by
  let e := ZMod.chineseRemainder (coprime_split (r := r) hN)
  have e2 : e 2 = 2 := map_ofNat e 2
  have tr : ∀ i : ℕ, ∀ x, 2 ^ i * (N : ZMod (2 ^ r * N)) * x = 0 ↔ 2 ^ i * (e x).1 = 0 := by
    intro i x
    rw [← split_height hN, ← e.map_eq_zero_iff]; simp [e2]
  have hk' : (e k).2 = 0 := by
    rw [← split_tag hN, ← e.map_eq_zero_iff.2 hk2]; simp [e2]
  rw [tr] at hk
  rw [Ne, tr] at hl
  obtain ⟨t, ht⟩ := dyadic_even r j _ _ hl hk
  refine ⟨e.symm (t, 0), ?_⟩
  apply e.injective
  rw [map_mul, map_mul, map_ofNat, RingEquiv.apply_symm_apply]
  ext
  · simpa using ht
  · simp [hk']

/-- two high elements with the same odd tag are unit multiples of each other. -/
theorem high_high (j : ℕ) (k l : ZMod (2 ^ r * N)) (hk : 2 ^ j * (N : ZMod (2 ^ r * N)) * k ≠ 0)
    (hk2 : 2 ^ (j + 1) * (N : ZMod (2 ^ r * N)) * k = 0)
    (hl : 2 ^ j * (N : ZMod (2 ^ r * N)) * l ≠ 0) (hl2 : 2 ^ (j + 1) * (N : ZMod (2 ^ r * N)) * l = 0)
    (w : (ZMod (2 ^ r * N))ˣ) (hw : 2 ^ r * (w * k - l) = 0) :
    ∃ u : (ZMod (2 ^ r * N))ˣ, l = u * k := by
  let e := ZMod.chineseRemainder (coprime_split (r := r) hN)
  have e2 : e 2 = 2 := map_ofNat e 2
  have tr : ∀ i : ℕ, ∀ x, 2 ^ i * (N : ZMod (2 ^ r * N)) * x = 0 ↔ 2 ^ i * (e x).1 = 0 := by
    intro i x
    rw [← split_height hN, ← e.map_eq_zero_iff]; simp [e2]
  have hw' : (e (w * k - l)).2 = 0 := by
    rw [← split_tag hN, ← e.map_eq_zero_iff.2 hw]; simp [e2]
  rw [tr] at hk2 hl2
  rw [Ne, tr] at hl hk
  obtain ⟨u, hu⟩ := dyadic_unit r j _ _ hk hk2 hl hl2
  let W := Units.map (e : ZMod (2 ^ r * N) →* ZMod (2 ^ r) × ZMod N) w
  have hW : (W : ZMod (2 ^ r) × ZMod N) = e w := rfl
  rw [map_sub, map_mul, Prod.snd_sub, Prod.snd_mul, sub_eq_zero] at hw'
  let V : (ZMod (2 ^ r) × ZMod N)ˣ := MulEquiv.prodUnits.symm (u, (MulEquiv.prodUnits W).2)
  refine ⟨Units.map (e.symm : ZMod (2 ^ r) × ZMod N →* ZMod (2 ^ r * N)) V, ?_⟩
  apply e.injective
  have h3 : e ((Units.map (e.symm : ZMod (2 ^ r) × ZMod N →* ZMod (2 ^ r * N)) V : (ZMod (2 ^ r * N))ˣ) :
      ZMod (2 ^ r * N)) = V := e.apply_symm_apply _
  rw [map_mul, h3]
  ext
  · exact hu
  · exact hw'.symm

end split

/-! ### Part B: Fourier transform over `ZMod n` with values in a cyclotomic field -/

/-- What is used about the field `K = ℚ(ζₙ)` and the character `ψ x = ζₙ ^ x`. -/
structure Nice (n : ℕ) [NeZero n] (K : Type*) [Field K] [Algebra ℚ K] (ψ : AddChar (ZMod n) K) : Prop where
  prim : ψ.IsPrimitive
  gal : ∀ u : (ZMod n)ˣ, ∃ σ : K ≃ₐ[ℚ] K, ∀ x, σ (ψ x) = ψ (u * x)
  gal' : ∀ σ : K ≃ₐ[ℚ] K, ∃ u : (ZMod n)ˣ, ∀ x, σ (ψ x) = ψ (u * x)
  fix : ∀ x : K, (∀ σ : K ≃ₐ[ℚ] K, σ x = x) → ∃ q : ℚ, (q : K) = x
  rou : ∀ x : K, IsOfFinOrder x → ∃ c, x = ψ c ∨ x = -ψ c

theorem nice_cyclotomic (n : ℕ) [NeZero n] (K : Type) [Field K] [NumberField K]
    [IsCyclotomicExtension {n} ℚ K] : ∃ ψ : AddChar (ZMod n) K, Nice n K ψ := by
  have hζ := IsCyclotomicExtension.zeta_spec n ℚ K
  have hirr := Polynomial.cyclotomic.irreducible_rat (NeZero.pos n)
  let E := IsCyclotomicExtension.autEquivPow K hirr
  have hE : ∀ σ : K ≃ₐ[ℚ] K, σ (IsCyclotomicExtension.zeta n ℚ K) = (IsCyclotomicExtension.zeta n ℚ K) ^ ((E σ : (ZMod n)ˣ) : ZMod n).val := fun σ =>
    (hζ.autToPow_spec ℚ σ).symm
  have key : ∀ σ : K ≃ₐ[ℚ] K, ∀ x, σ (AddChar.zmodChar n hζ.pow_eq_one x) =
      AddChar.zmodChar n hζ.pow_eq_one (((E σ : (ZMod n)ˣ) : ZMod n) * x) := by
    intro σ x
    have h1 : (((E σ : (ZMod n)ˣ) : ZMod n) * x) =
        ((((E σ : (ZMod n)ˣ) : ZMod n).val * x.val : ℕ) : ZMod n) := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [h1, AddChar.zmodChar_apply', AddChar.zmodChar_apply, map_pow, hE, pow_mul]
  refine ⟨AddChar.zmodChar n hζ.pow_eq_one, AddChar.zmodChar_primitive_of_primitive_root n hζ, ?_,
    fun σ => ⟨E σ, key σ⟩, ?_, ?_⟩
  · intro u
    refine ⟨E.symm u, fun x => ?_⟩
    rw [key, MulEquiv.apply_symm_apply]
  · intro x hx
    have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
    obtain ⟨q, hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed x).2 hx
    exact ⟨q, by rw [← hq]; exact (eq_ratCast (algebraMap ℚ K) q).symm⟩
  · intro x hx
    rcases Nat.even_or_odd n with hn | hn
    · have ho : orderOf x ∣ n := by
        have : NeZero (orderOf x) := ⟨(orderOf_pos_iff.2 hx).ne'⟩
        have h1 := NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot (IsPrimitiveRoot.orderOf x)
        rwa [IsCyclotomicExtension.Rat.torsionOrder_eq (n := n) (K := K), if_pos hn] at h1
      obtain ⟨i, _, hi⟩ := hζ.eq_pow_of_pow_eq_one (orderOf_dvd_iff_pow_eq_one.1 ho)
      exact ⟨i, Or.inl (by rw [AddChar.zmodChar_apply', hi])⟩
    · obtain ⟨i, _, hi⟩ := hζ.exists_pow_or_neg_mul_pow_of_isOfFinOrder hn hx
      exact ⟨i, by rw [AddChar.zmodChar_apply']; exact hi⟩

section
variable {n : ℕ} [NeZero n] {K : Type*} [Field K] [Algebra ℚ K] (ψ : AddChar (ZMod n) K)

/-- Fourier transform. -/
def ft (f : ZMod n → K) (k : ZMod n) : K := ∑ x, ψ (k * x) * f x

variable {ψ}

theorem ft_inv (hψ : ψ.IsPrimitive) (f : ZMod n → K) (x : ZMod n) :
    ∑ k, ψ (-(k * x)) * ft ψ f k = n * f x := by
  unfold ft
  simp_rw [mul_sum]
  rw [sum_comm]
  have : ∀ y, ∑ k, ψ (-(k * x)) * (ψ (k * y) * f y) = (if y = x then (n : K) else 0) * f y := by
    intro y
    have h1 := AddChar.sum_mulShift (y - x) hψ
    rw [ZMod.card] at h1
    simp only [sub_eq_zero] at h1
    push_cast at h1
    rw [← h1, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2; ring
  simp_rw [this]
  simp

theorem ne_n : (n : K) ≠ 0 := by
  have : CharZero K := algebraRat.charZero K
  exact Nat.cast_ne_zero.2 (NeZero.ne n)

theorem ft_injective (hψ : ψ.IsPrimitive) {f g : ZMod n → K} (h : ∀ k, ft ψ f k = ft ψ g k) : f = g := by
  funext x
  have h1 := ft_inv hψ f x
  have h2 := ft_inv hψ g x
  simp_rw [h] at h1
  rw [h1] at h2
  exact mul_left_cancel₀ ne_n h2

/-- inverse transform -/
theorem ft_surjective (hψ : ψ.IsPrimitive) (F : ZMod n → K) (k : ZMod n) :
    ft ψ (fun x => (n : K)⁻¹ * ∑ l, ψ (-(l * x)) * F l) k = F k := by
  unfold ft
  have h0 : ∀ x, ψ (k * x) * ((n : K)⁻¹ * ∑ l, ψ (-(l * x)) * F l) =
      ∑ l, (n : K)⁻¹ * (ψ (x * (k - l)) * F l) := by
    intro x
    rw [mul_left_comm, mul_sum, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [← mul_assoc (ψ _), ← AddChar.map_add_eq_mul]
    congr 3; ring
  simp_rw [h0]
  rw [sum_comm]
  have : ∀ l, ∑ x, (n : K)⁻¹ * (ψ (x * (k - l)) * F l) = if k = l then F l else 0 := by
    intro l
    rw [← mul_sum, ← sum_mul, AddChar.sum_mulShift (k - l) hψ, ZMod.card]
    simp only [sub_eq_zero]
    split_ifs
    · rw [← mul_assoc, inv_mul_cancel₀ ne_n, one_mul]
    · simp
  simp_rw [this]
  simp

theorem ft_shift (f : ZMod n → K) (h k : ZMod n) :
    ft ψ (fun x => f (x - h)) k = ψ (k * h) * ft ψ f k := by
  unfold ft
  rw [mul_sum, ← Equiv.sum_comp (Equiv.addRight h)]
  refine sum_congr rfl fun x _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [mul_add, AddChar.map_add_eq_mul]; ring

theorem ft_sub (f g : ZMod n → K) (k : ZMod n) :
    ft ψ (fun x => f x - g x) k = ft ψ f k - ft ψ g k := by
  unfold ft; rw [← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring

theorem ft_add (f g : ZMod n → K) (k : ZMod n) :
    ft ψ (fun x => f x + g x) k = ft ψ f k + ft ψ g k := by
  unfold ft; rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring

theorem ft_one (hψ : ψ.IsPrimitive) (k : ZMod n) :
    ft ψ (fun _ => 1) k = if k = 0 then (n : K) else 0 := by
  unfold ft
  have h1 := AddChar.sum_mulShift k hψ
  rw [ZMod.card] at h1
  simp_rw [mul_one, mul_comm k]
  rw [h1]; push_cast; rfl

/-- The fourth-order correlation. -/
def D4 (f : ZMod n → K) (t₁ t₂ t₃ : ZMod n) : K := ∑ x, f x * f (x + t₁) * f (x + t₂) * f (x + t₃)

theorem four_prod (f : ZMod n → K) (k₁ k₂ k₃ k₄ : ZMod n) (h : k₁ + k₂ + k₃ + k₄ = 0) :
    ft ψ f k₁ * ft ψ f k₂ * ft ψ f k₃ * ft ψ f k₄ =
      ∑ t₁, ∑ t₂, ∑ t₃, ψ (k₁ * t₁ + k₂ * t₂ + k₃ * t₃) * D4 f t₁ t₂ t₃ := by
  have shift : ∀ k x, ft ψ f k = ∑ t, ψ (k * (x + t)) * f (x + t) := by
    intro k x
    unfold ft
    rw [← Equiv.sum_comp (Equiv.addLeft x)]; rfl
  have h1 : ft ψ f k₁ * ft ψ f k₂ * ft ψ f k₃ * ft ψ f k₄ =
      ∑ x, ∑ t₁, ∑ t₂, ∑ t₃, ψ (k₁ * t₁ + k₂ * t₂ + k₃ * t₃) *
        (f x * f (x + t₁) * f (x + t₂) * f (x + t₃)) := by
    conv_lhs => rw [show ft ψ f k₄ = ∑ x, ψ (k₄ * x) * f x from rfl, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [shift k₁ x, shift k₂ x, shift k₃ x, sum_mul_sum, sum_mul, sum_mul]
    refine sum_congr rfl fun t₁ _ => ?_
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun t₂ _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun t₃ _ => ?_
    have e : ψ (k₁ * (x + t₁)) * ψ (k₂ * (x + t₂)) * ψ (k₃ * (x + t₃)) * ψ (k₄ * x) =
        ψ (k₁ * t₁ + k₂ * t₂ + k₃ * t₃) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      linear_combination x * h
    rw [← e]; ring
  rw [h1, sum_comm]
  refine sum_congr rfl fun t₁ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t₂ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t₃ _ => ?_
  rw [D4, mul_sum]

/-- Parseval identity for four functions, as a comparison. -/
theorem parseval4 (hψ : ψ.IsPrimitive) (a b c d a' b' c' d' : ZMod n → K)
    (H : ∀ k₁ k₂ k₃ k₄, k₁ + k₂ + k₃ + k₄ = 0 →
      ft ψ a k₁ * ft ψ b k₂ * ft ψ c k₃ * ft ψ d k₄ = ft ψ a' k₁ * ft ψ b' k₂ * ft ψ c' k₃ * ft ψ d' k₄) :
    ∑ x, a x * b x * c x * d x = ∑ x, a' x * b' x * c' x * d' x := by
  have key : ∀ a b c d : ZMod n → K, (n : K) ^ 4 * ∑ x, a x * b x * c x * d x =
      ∑ k₁, ∑ k₂, ∑ k₃, ∑ k₄, (∑ x, ψ (x * (-(k₁ + k₂ + k₃ + k₄)))) *
        (ft ψ a k₁ * ft ψ b k₂ * ft ψ c k₃ * ft ψ d k₄) := by
    intro a b c d
    have h1 : (n : K) ^ 4 * ∑ x, a x * b x * c x * d x =
        ∑ x, ∑ k₁, ∑ k₂, ∑ k₃, ∑ k₄, ψ (x * (-(k₁ + k₂ + k₃ + k₄))) *
          (ft ψ a k₁ * ft ψ b k₂ * ft ψ c k₃ * ft ψ d k₄) := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      have : (n : K) ^ 4 * (a x * b x * c x * d x) = (n * a x) * (n * b x) * (n * c x) * (n * d x) := by ring
      rw [this, ← ft_inv hψ a x, ← ft_inv hψ b x, ← ft_inv hψ c x, ← ft_inv hψ d x]
      rw [sum_mul_sum, sum_mul, sum_mul]
      refine sum_congr rfl fun k₁ _ => ?_
      rw [sum_mul, sum_mul]
      refine sum_congr rfl fun k₂ _ => ?_
      rw [mul_assoc, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun k₃ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun k₄ _ => ?_
      have e : ψ (-(k₁ * x)) * ψ (-(k₂ * x)) * ψ (-(k₃ * x)) * ψ (-(k₄ * x)) =
          ψ (x * (-(k₁ + k₂ + k₃ + k₄))) := by
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        congr 1; ring
      rw [← e]; ring
    rw [h1, sum_comm]
    refine sum_congr rfl fun k₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k₂ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k₃ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k₄ _ => ?_
    rw [sum_mul]
  apply mul_left_cancel₀ (pow_ne_zero 4 (ne_n (n := n) (K := K)))
  rw [key, key]
  refine sum_congr rfl fun k₁ _ => sum_congr rfl fun k₂ _ => sum_congr rfl fun k₃ _ =>
    sum_congr rfl fun k₄ _ => ?_
  rw [AddChar.sum_mulShift _ hψ]
  split_ifs with h
  · rw [H _ _ _ _ (neg_eq_zero.1 h)]
  · simp

/-- Galois action on the transform of a rational valued function. -/
theorem ft_gal (σ : K ≃ₐ[ℚ] K) (u : (ZMod n)ˣ) (h : ∀ x, σ (ψ x) = ψ (u * x)) (f : ZMod n → ℚ)
    (k : ZMod n) : σ (ft ψ (fun x => (f x : K)) k) = ft ψ (fun x => (f x : K)) (u * k) := by
  unfold ft
  rw [map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [map_mul, h, map_ratCast, mul_assoc]

end

/-! ### Part C: the ratio of the two transforms has finite order, and gluing -/

section
variable {n : ℕ} [NeZero n] {K : Type*} [Field K] [Algebra ℚ K] {ψ : AddChar (ZMod n) K}

theorem finite_order (H : Nice n K ψ) (f : ZMod n → ℚ) (hf : ∀ x, f x = 0 ∨ f x = 1)
    (F : ZMod n → K) (hF : F = ft ψ (fun x => (f x : K))) (ρ : ZMod n → K)
    (h0 : F 0 ≠ 0) (ρ0 : ρ 0 = 1) (ρne : ∀ k, F k ≠ 0 → ρ k ≠ 0)
    (R4 : ∀ k₁ k₂ k₃ k₄, k₁ + k₂ + k₃ + k₄ = 0 → F k₁ ≠ 0 → F k₂ ≠ 0 → F k₃ ≠ 0 → F k₄ ≠ 0 →
      ρ k₁ * ρ k₂ * ρ k₃ * ρ k₄ = 1)
    (G : ∀ (σ : K ≃ₐ[ℚ] K) (u : (ZMod n)ˣ), (∀ x, σ (ψ x) = ψ (u * x)) → ∀ k, F k ≠ 0 → σ (ρ k) = ρ (u * k)) :
    ∀ k, F k ≠ 0 → IsOfFinOrder (ρ k) := by
  have : CharZero K := algebraRat.charZero K
  let U : ℕ → ZMod n → K := fun m x => (n : K)⁻¹ * ∑ l, ψ (-(l * x)) * (ρ l ^ m * F l)
  have hU : ∀ m k, ft ψ (U m) k = ρ k ^ m * F k := fun m k => ft_surjective H.prim _ k
  have hσF : ∀ (σ : K ≃ₐ[ℚ] K) (u : (ZMod n)ˣ), (∀ x, σ (ψ x) = ψ (u * x)) → ∀ k, σ (F k) = F (u * k) := by
    intro σ u hu k
    rw [hF]; exact ft_gal σ u hu f k
  have hrat : ∀ m x, ∃ q : ℚ, (q : K) = U m x := by
    intro m x
    apply H.fix
    intro σ
    obtain ⟨u, hu⟩ := H.gal' σ
    show σ ((n : K)⁻¹ * ∑ l, ψ (-(l * x)) * (ρ l ^ m * F l)) = _
    rw [map_mul, map_inv₀, map_natCast, map_sum]
    congr 1
    rw [← Equiv.sum_comp (Units.mulLeft u) (fun l => ψ (-(l * x)) * (ρ l ^ m * F l))]
    refine sum_congr rfl fun l _ => ?_
    simp only [Units.mulLeft_apply]
    rw [map_mul, map_mul, map_pow, hu, hσF σ u hu]
    by_cases hl : F l = 0
    · have : F (u * l) = 0 := by rw [← hσF σ u hu, hl, map_zero]
      rw [this]; simp
    · rw [G σ u hu l hl]
      congr 2; ring
  choose q hq using hrat
  set F' : ZMod n → K := ft ψ (fun x => (f x : K) - 1) with hF'
  have hF'1 : ∀ k, F' k = F k - if k = 0 then (n : K) else 0 := by
    intro k
    rw [hF', ft_sub, ft_one H.prim, hF]
  have hU' : ∀ m k, ft ψ (fun x => U m x - 1) k = ρ k ^ m * F' k := by
    intro m k
    rw [ft_sub, ft_one H.prim, hU, hF'1]
    split_ifs with hk
    · rw [hk, ρ0]; simp
    · simp
  have hF'S : ∀ k, F' k ≠ 0 → F k ≠ 0 := by
    intro k hk
    by_cases h : k = 0
    · rw [h]; exact h0
    · rw [hF'1, if_neg h, sub_zero] at hk; exact hk
  have hbin : ∀ m x, U m x = 0 ∨ U m x = 1 := by
    intro m
    have h1 := parseval4 H.prim (U m) (U m) (fun x => U m x - 1) (fun x => U m x - 1)
      (fun x => (f x : K)) (fun x => (f x : K)) (fun x => (f x : K) - 1) (fun x => (f x : K) - 1) (by
        intro k₁ k₂ k₃ k₄ hk
        rw [hU, hU, hU', hU', ← hF, ← hF']
        by_cases h1 : F k₁ = 0
        · simp [h1]
        by_cases h2 : F k₂ = 0
        · simp [h2]
        by_cases h3 : F' k₃ = 0
        · simp [h3]
        by_cases h4 : F' k₄ = 0
        · simp [h4]
        have := R4 k₁ k₂ k₃ k₄ hk h1 h2 (hF'S _ h3) (hF'S _ h4)
        have h5 : (ρ k₁ * ρ k₂ * ρ k₃ * ρ k₄) ^ m = 1 := by rw [this, one_pow]
        rw [mul_pow, mul_pow, mul_pow] at h5
        linear_combination (F k₁ * F k₂ * F' k₃ * F' k₄) * h5)
    have h2 : ∑ x, (f x : K) * (f x : K) * ((f x : K) - 1) * ((f x : K) - 1) = 0 := by
      refine sum_eq_zero fun x _ => ?_
      rcases hf x with h | h <;> simp [h]
    rw [h2] at h1
    have h3 : ∑ x, (q m x * (q m x - 1)) ^ 2 = 0 := by
      have : ((∑ x, (q m x * (q m x - 1)) ^ 2 : ℚ) : K) = 0 := by
        rw [← h1]; push_cast
        refine sum_congr rfl fun x _ => ?_
        rw [hq]; ring
      exact_mod_cast this
    intro x
    have h4 := (sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg _)).1 h3 x (mem_univ x)
    rcases mul_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 h4) with h | h
    · left; rw [← hq, h]; simp
    · right; rw [← hq, sub_eq_zero.1 h]; simp
  have hfin : ({φ : ZMod n → K | ∀ x, φ x ∈ ({0, 1} : Set K)}).Finite := by
    have := Set.Finite.pi' (fun _ : ZMod n => (Set.toFinite ({0, 1} : Set K)))
    exact this
  have hmem : ∀ m, U m ∈ {φ : ZMod n → K | ∀ x, φ x ∈ ({0, 1} : Set K)} := by
    intro m x
    rcases hbin m x with h | h <;> simp [h]
  obtain ⟨a, b, hab, he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem hmem hfin
  intro k hk
  have h1 : ρ k ^ a * F k = ρ k ^ b * F k := by rw [← hU, ← hU, he]
  have h2 := mul_right_cancel₀ hk h1
  rw [isOfFinOrder_iff_pow_eq_one]
  refine ⟨b - a, by omega, ?_⟩
  have h3 : ρ k ^ a * ρ k ^ (b - a) = ρ k ^ a * 1 := by
    rw [← pow_add, mul_one, h2]; congr 1; omega
  exact mul_left_cancel₀ (pow_ne_zero a (ρne k hk)) h3

/-- After one translation the two transforms agree up to sign at every frequency. -/
theorem glued (H : Nice n K ψ) (f g : ZMod n → ℚ) (hf : ∀ x, f x = 0 ∨ f x = 1)
    (F G : ZMod n → K) (hF : F = ft ψ (fun x => (f x : K))) (hG : G = ft ψ (fun x => (g x : K)))
    (h0 : F 0 ≠ 0) (h0' : G 0 = F 0)
    (P4 : ∀ k₁ k₂ k₃ k₄, k₁ + k₂ + k₃ + k₄ = 0 → F k₁ * F k₂ * F k₃ * F k₄ = G k₁ * G k₂ * G k₃ * G k₄) :
    ∃ h, ∀ k, ψ (k * h) * G k = F k ∨ ψ (k * h) * G k = - F k := by
  have hσF : ∀ (σ : K ≃ₐ[ℚ] K) (u : (ZMod n)ˣ), (∀ x, σ (ψ x) = ψ (u * x)) → ∀ k, σ (F k) = F (u * k) := by
    intro σ u hu k
    rw [hF]; exact ft_gal σ u hu f k
  have hσG : ∀ (σ : K ≃ₐ[ℚ] K) (u : (ZMod n)ˣ), (∀ x, σ (ψ x) = ψ (u * x)) → ∀ k, σ (G k) = G (u * k) := by
    intro σ u hu k
    rw [hG]; exact ft_gal σ u hu g k
  have hSF : ∀ (u : (ZMod n)ˣ) k, F k ≠ 0 → F (u * k) ≠ 0 := by
    intro u k hk
    obtain ⟨σ, hσ⟩ := H.gal u
    rw [← hσF σ u hσ]; simpa using hk
  have hSG : ∀ (u : (ZMod n)ˣ) k, G (u * k) = 0 → G k = 0 := by
    intro u k hk
    obtain ⟨σ, hσ⟩ := H.gal u
    rw [← hσG σ u hσ] at hk; simpa using hk
  have hP2 : ∀ k, F k * F (-k) = G k * G (-k) := by
    intro k
    have := P4 k (-k) 0 0 (by ring)
    rw [h0'] at this
    exact mul_right_cancel₀ h0 (mul_right_cancel₀ h0 this)
  have hFG : ∀ k, F k = 0 → G k = 0 := by
    intro k hk
    have h1 := hP2 k
    rw [hk, zero_mul] at h1
    rcases mul_eq_zero.1 h1.symm with h | h
    · exact h
    · apply hSG (-1); simpa using h
  have hGF : ∀ k, F k ≠ 0 → G k ≠ 0 := by
    intro k hk h
    have h1 := hP2 k
    rw [h, zero_mul] at h1
    have h2 := hSF (-1) k hk
    rw [Units.val_neg, Units.val_one, neg_one_mul] at h2
    exact mul_ne_zero hk h2 h1
  set ρ : ZMod n → K := fun k => G k / F k with hρ
  have R4 : ∀ k₁ k₂ k₃ k₄, k₁ + k₂ + k₃ + k₄ = 0 → F k₁ ≠ 0 → F k₂ ≠ 0 → F k₃ ≠ 0 → F k₄ ≠ 0 →
      ρ k₁ * ρ k₂ * ρ k₃ * ρ k₄ = 1 := by
    intro k₁ k₂ k₃ k₄ hk h1 h2 h3 h4
    have := P4 k₁ k₂ k₃ k₄ hk
    simp only [hρ]
    field_simp
    exact this.symm
  have hσρ : ∀ (σ : K ≃ₐ[ℚ] K) (u : (ZMod n)ˣ), (∀ x, σ (ψ x) = ψ (u * x)) → ∀ k, σ (ρ k) = ρ (u * k) := by
    intro σ u hu k
    simp only [hρ]
    rw [map_div₀, hσF σ u hu, hσG σ u hu]
  have hfo := finite_order H f hf F hF ρ h0 (by simp only [hρ]; rw [h0', div_self h0])
    (fun k hk => div_ne_zero (hGF k hk) hk) R4 (fun σ u hu k _ => hσρ σ u hu k)
  have hc : ∀ k, ∃ c : ZMod n, F k ≠ 0 → ∃ ε : K, ε ^ 2 = 1 ∧ ∀ u : (ZMod n)ˣ, ρ (u * k) = ε * ψ (u * c) := by
    intro k
    by_cases hk : F k = 0
    · exact ⟨0, fun h => absurd hk h⟩
    · obtain ⟨c, hc⟩ := H.rou _ (hfo k hk)
      refine ⟨c, fun _ => ?_⟩
      rcases hc with hc | hc
      · refine ⟨1, by ring, fun u => ?_⟩
        obtain ⟨σ, hσ⟩ := H.gal u
        rw [← hσρ σ u hσ, hc, hσ, one_mul]
      · refine ⟨-1, by ring, fun u => ?_⟩
        obtain ⟨σ, hσ⟩ := H.gal u
        rw [← hσρ σ u hσ, hc, map_neg, hσ, neg_one_mul]
  choose c hc using hc
  have hψ1 : ∀ a, ψ a = 1 → a = 0 := fun a h => (H.prim.zmod_char_eq_one_iff n a).1 h
  classical
  obtain ⟨h, hh⟩ := glue (univ.filter fun k => F k ≠ 0) (fun k => 2 * k) (fun k => 2 * c k) (by
    intro k hk l hl a b hab
    rw [mem_filter] at hk hl
    obtain ⟨ε, hε, h1⟩ := hc k hk.2
    obtain ⟨ε', hε', h2⟩ := hc l hl.2
    obtain ⟨u, v, huv⟩ := two_units n (NeZero.pos n) a
    obtain ⟨u', v', huv'⟩ := two_units n (NeZero.pos n) b
    have h3 := R4 (u * k) (v * k) (((-u' : (ZMod n)ˣ) : ZMod n) * l) (((-v' : (ZMod n)ˣ) : ZMod n) * l)
      (by push_cast; linear_combination k * huv - l * huv' + hab)
      (hSF _ _ hk.2) (hSF _ _ hk.2) (hSF _ _ hl.2) (hSF _ _ hl.2)
    rw [h1, h1, h2, h2] at h3
    have h4 : ψ (u * c k + v * c k + ((-u' : (ZMod n)ˣ) : ZMod n) * c l + ((-v' : (ZMod n)ˣ) : ZMod n) * c l) = 1 := by
      rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, ← h3]
      linear_combination (-(ψ (u * c k) * ψ (v * c k) * ψ (((-u' : (ZMod n)ˣ) : ZMod n) * c l) * ψ (((-v' : (ZMod n)ˣ) : ZMod n) * c l))) * (ε' ^ 2 * hε + hε')
    have h5 := hψ1 _ h4
    push_cast at h5
    linear_combination h5 - (c k) * huv + (c l) * huv')
  refine ⟨-h, fun k => ?_⟩
  by_cases hk : F k = 0
  · left; rw [hk, hFG k hk, mul_zero]
  · obtain ⟨ε, hε, h1⟩ := hc k hk
    have h2 := hh k (mem_filter.2 ⟨mem_univ _, hk⟩)
    have h3 := h1 1
    rw [Units.val_one, one_mul, one_mul] at h3
    have h4 : G k = ε * ψ (c k) * F k := by
      rw [← h3]; simp only [hρ]; rw [div_mul_cancel₀ _ hk]
    have h5 : (ψ (k * -h) * (ε * ψ (c k))) ^ 2 = 1 := by
      have : ψ (k * -h) * ψ (k * -h) * (ψ (c k) * ψ (c k)) = 1 := by
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        rw [show k * -h + k * -h + (c k + c k) = 0 by linear_combination h2]
        exact AddChar.map_zero_eq_one ψ
      linear_combination ε ^ 2 * this + hε
    rcases mul_self_eq_one_iff.1 ((sq _).symm.trans h5) with h6 | h6
    · left; rw [h4, ← mul_assoc, h6, one_mul]
    · right; rw [h4, ← mul_assoc, h6, neg_one_mul]
end

/-! ### Part D: integrality and extinction of the signs -/

section
variable {r N : ℕ} [NeZero (2 ^ r * N)] {K : Type*} [Field K] [Algebra ℚ K]
  {ψ : AddChar (ZMod (2 ^ r * N)) K}

theorem sum_blocks (φ : ℕ → K) (N : ℕ) (h : ∀ i, φ (i + N) = φ i) (m : ℕ) :
    ∑ i ∈ range (m * N), φ i = m * ∑ i ∈ range N, φ i := by
  have h1 : ∀ m i, φ (m * N + i) = φ i := by
    intro m
    induction m with
    | zero => intro i; simp
    | succ m ih => intro i; rw [show (m + 1) * N + i = (m * N + i) + N by ring, h, ih]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [add_mul, one_mul, sum_range_add, ih]
    simp_rw [h1]
    push_cast; ring

theorem isIntegral_psi (x : ZMod (2 ^ r * N)) : IsIntegral ℤ (ψ x) := by
  apply IsIntegral.of_pow (NeZero.pos (2 ^ r * N))
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one]
  exact isIntegral_one

theorem sum_tag (Q : ZMod (2 ^ r * N) → Prop) [DecidablePred Q] (hQ : ∀ k, Q (k + N) ↔ Q k)
    (z : ZMod (2 ^ r * N)) :
    ∃ α : K, IsIntegral ℤ α ∧ ∑ k, (if Q k then ψ (k * z) else 0) = 2 ^ r * α := by
  set Φ : ZMod (2 ^ r * N) → K := fun k => if Q k then ψ (k * z) else 0 with hΦ
  have hsh : ∀ k, Φ (k + N) = Φ k * ψ (N * z) := by
    intro k
    simp only [hΦ]
    by_cases h : Q k
    · rw [if_pos h, if_pos ((hQ k).2 h), add_mul, AddChar.map_add_eq_mul]
    · rw [if_neg h, if_neg (fun h' => h ((hQ k).1 h')), zero_mul]
  by_cases hw : ψ (N * z) = 1
  · refine ⟨∑ i ∈ range N, Φ (i : ZMod (2 ^ r * N)), ?_, ?_⟩
    · refine IsIntegral.sum _ fun i _ => ?_
      simp only [hΦ]
      split_ifs
      · exact isIntegral_psi _
      · exact isIntegral_zero
    · have h1 : ∑ k, Φ k = ∑ i ∈ range (2 ^ r * N), Φ (i : ZMod (2 ^ r * N)) := by
        symm
        refine sum_nbij' (fun i => (i : ZMod (2 ^ r * N))) (fun k => k.val) ?_ ?_ ?_ ?_ ?_
        · intro i _; exact mem_univ _
        · intro k _; exact mem_range.2 (ZMod.val_lt k)
        · intro i hi; exact ZMod.val_natCast_of_lt (mem_range.1 hi)
        · intro k _; exact ZMod.natCast_zmod_val k
        · intro i _; rfl
      rw [h1, sum_blocks (fun i => Φ (i : ZMod (2 ^ r * N))) N]
      · push_cast; rfl
      · intro i; push_cast; rw [hsh, hw, mul_one]
  · refine ⟨0, isIntegral_zero, ?_⟩
    have h1 : ∑ k, Φ k = (∑ k, Φ k) * ψ (N * z) := by
      rw [sum_mul, ← Equiv.sum_comp (Equiv.addRight (N : ZMod (2 ^ r * N)))]
      exact sum_congr rfl fun k _ => hsh k
    have h2 : (∑ k, Φ k) * (ψ (N * z) - 1) = 0 := by rw [mul_sub, mul_one, ← h1, sub_self]
    rcases mul_eq_zero.1 h2 with h | h
    · rw [h, mul_zero]
    · exact absurd (sub_eq_zero.1 h) hw

theorem divis (hN : Odd N) (hψ : ψ.IsPrimitive) (Q : ZMod (2 ^ r * N) → Prop) [DecidablePred Q]
    (hQ : ∀ k, Q (k + N) ↔ Q k) (H f : ZMod (2 ^ r * N) → ℤ) (e : ℕ)
    (hH : ∀ k, ft ψ (fun x => (H x : K)) k = if Q k then 2 ^ e * ft ψ (fun x => (f x : K)) k else 0)
    (x : ZMod (2 ^ r * N)) : (2 : ℤ) ^ e ∣ H x := by
  have : CharZero K := algebraRat.charZero K
  choose α hα1 hα2 using fun z => sum_tag (ψ := ψ) Q hQ z
  have h1 := ft_inv hψ (fun x => (H x : K)) x
  have h2 : ∑ k, ψ (-(k * x)) * ft ψ (fun x => (H x : K)) k =
      2 ^ e * (2 ^ r * ∑ y, (f y : K) * α (y - x)) := by
    simp_rw [hH]
    have : ∀ k, ψ (-(k * x)) * (if Q k then 2 ^ e * ft ψ (fun x => (f x : K)) k else 0) =
        ∑ y, 2 ^ e * ((f y : K) * (if Q k then ψ (k * (y - x)) else 0)) := by
      intro k
      split_ifs
      · unfold ft
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]; ring
      · simp
    simp_rw [this]
    rw [sum_comm]
    simp_rw [← mul_sum]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [hα2]; ring
  rw [h2] at h1
  set β := ∑ y, (f y : K) * α (y - x) with hβ
  have hβi : IsIntegral ℤ β := by
    refine IsIntegral.sum _ fun y _ => IsIntegral.mul ?_ (hα1 _)
    exact isIntegral_algebraMap (R := ℤ) (x := f y)
  have h2r : (2 : K) ^ r ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2e : (2 : K) ^ e ≠ 0 := pow_ne_zero _ two_ne_zero
  have h3 : 2 ^ e * β = N * H x := by
    apply mul_left_cancel₀ h2r
    push_cast at h1
    linear_combination h1
  have h4 : algebraMap ℚ K ((N * H x : ℤ) / 2 ^ e : ℚ) = β := by
    rw [eq_ratCast]
    push_cast
    rw [← h3]; field_simp
  rw [← h4, isIntegral_algebraMap_iff] at hβi
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hβi
  have h5 : (N * H x : ℤ) = 2 ^ e * z := by
    have h6 : (z : ℚ) = ((N * H x : ℤ) : ℚ) / 2 ^ e := by rw [← hz]; rfl
    have h7 : ((N * H x : ℤ) : ℚ) = 2 ^ e * z := by rw [h6]; field_simp
    exact_mod_cast h7
  have h6 : IsCoprime ((2 : ℤ) ^ e) (N : ℤ) := by
    apply IsCoprime.pow_left
    have := Nat.isCoprime_iff_coprime.2 (Nat.coprime_two_left.2 hN)
    exact_mod_cast this
  exact h6.dvd_of_dvd_mul_left ⟨z, h5⟩

/-- the last step: all remaining signs on the top dyadic level vanish. -/
theorem final (hN : Odd N) (hψ : ψ.IsPrimitive) (f g : ZMod (2 ^ r * N) → ℤ)
    (hf : ∀ x, f x = 0 ∨ f x = 1) (hg : ∀ x, g x = 0 ∨ g x = 1)
    (F G : ZMod (2 ^ r * N) → K) (hF : F = ft ψ (fun x => (f x : K))) (hG : G = ft ψ (fun x => (g x : K)))
    (low : ZMod (2 ^ r * N) → Prop)
    (hs : ∀ k, G k = F k ∨ G k = - F k)
    (hlow : ∀ k, F k ≠ 0 → low k → G k = F k)
    (hhigh : ∀ k l, F k ≠ 0 → F l ≠ 0 → ¬ low k → ¬ low l → ∀ w : (ZMod (2 ^ r * N))ˣ,
      2 ^ r * (w * k - l) = 0 → G l = - F l → G k = - F k)
    (nobad : ∀ k l, F k ≠ 0 → F l ≠ 0 → low k → ¬ low l → ∀ w : (ZMod (2 ^ r * N))ˣ,
      2 ^ r * (w * k - l) = 0 → G l = F l) : f = g := by
  classical
  have : CharZero K := algebraRat.charZero K
  let Q : ZMod (2 ^ r * N) → Prop := fun k =>
    ∃ l, F l ≠ 0 ∧ ¬ low l ∧ G l = - F l ∧ ∃ w : (ZMod (2 ^ r * N))ˣ, 2 ^ r * (w * k - l) = 0
  have h2N : (2 : ZMod (2 ^ r * N)) ^ r * N = 0 := by
    have := ZMod.natCast_self (2 ^ r * N)
    push_cast at this; exact this
  have hQ : ∀ k, Q (k + N) ↔ Q k := by
    intro k
    have : ∀ w l : ZMod (2 ^ r * N), 2 ^ r * (w * (k + N) - l) = 2 ^ r * (w * k - l) := by
      intro w l; linear_combination w * h2N
    simp only [Q, this]
  have hself : ∀ F' : K, F' ≠ 0 → F' ≠ - F' := by
    intro F' h h'
    have : (2 : K) * F' = 0 := by linear_combination h'
    exact h ((mul_eq_zero.1 this).resolve_left two_ne_zero)
  have h1 := divis hN hψ Q hQ (fun x => f x - g x) f 1 (by
    intro k
    have e1 : ft ψ (fun x => ((f x - g x : ℤ) : K)) k = F k - G k := by
      push_cast; rw [ft_sub, hF, hG]
    rw [e1, ← hF]
    by_cases hk : F k = 0
    · have hGk : G k = 0 := by rcases hs k with h | h <;> simp [h, hk]
      rw [hk, hGk]; simp
    by_cases hl : low k
    · rw [hlow k hk hl, sub_self, if_neg]
      rintro ⟨l, h1, h2, h3, w, hw⟩
      have := nobad k l hk h1 hl h2 w hw
      rw [this] at h3
      exact hself _ h1 h3
    · rcases hs k with h | h
      · rw [h, sub_self, if_neg]
        rintro ⟨l, h1, h2, h3, w, hw⟩
        have := hhigh k l hk h1 hl h2 w hw h3
        rw [h] at this
        exact hself _ hk this
      · rw [if_pos ⟨k, hk, hl, h, 1, by simp⟩, h]; ring)
  funext x
  obtain ⟨z, hz⟩ := h1 x
  simp only [pow_one] at hz
  rcases hf x with h | h <;> rcases hg x with h' | h' <;> rw [h, h'] at hz ⊢ <;> omega

/-- Equal fourth-order correlations and transforms equal up to signs: the functions are translates. -/
theorem signs (hN : Odd N) (H : Nice (2 ^ r * N) K ψ) (f g : ZMod (2 ^ r * N) → ℤ)
    (hf : ∀ x, f x = 0 ∨ f x = 1) (hg : ∀ x, g x = 0 ∨ g x = 1)
    (F G : ZMod (2 ^ r * N) → K) (hF : F = ft ψ (fun x => (f x : K))) (hG : G = ft ψ (fun x => (g x : K)))
    (h0 : F 0 ≠ 0) (h0' : G 0 = F 0)
    (hs : ∀ k, G k = F k ∨ G k = - F k)
    (P4 : ∀ k₁ k₂ k₃ k₄, k₁ + k₂ + k₃ + k₄ = 0 → F k₁ * F k₂ * F k₃ * F k₄ = G k₁ * G k₂ * G k₃ * G k₄) :
    ∃ h, ∀ x, f x = g (x - h) := by
  classical
  have : CharZero K := algebraRat.charZero K
  have hself : ∀ F' : K, F' ≠ 0 → F' ≠ - F' := by
    intro F' h h'
    have : (2 : K) * F' = 0 := by linear_combination h'
    exact h ((mul_eq_zero.1 this).resolve_left two_ne_zero)
  -- signs
  let s : ZMod (2 ^ r * N) → K := fun k => if G k = F k then 1 else -1
  have hsG : ∀ k, G k = s k * F k := by
    intro k; simp only [s]
    split_ifs with h
    · rw [h, one_mul]
    · rw [(hs k).resolve_left h, neg_one_mul]
  have hs1 : ∀ k, s k = 1 ∨ s k = -1 := by
    intro k; simp only [s]; split_ifs <;> simp
  have hss : ∀ k, s k * s k = 1 := by
    intro k; rcases hs1 k with h | h <;> rw [h] <;> ring
  have hFQ : F = ft ψ (fun x => (((f x : ℤ) : ℚ) : K)) := by rw [hF]; push_cast; rfl
  have hGQ : G = ft ψ (fun x => (((g x : ℤ) : ℚ) : K)) := by rw [hG]; push_cast; rfl
  have hSF : ∀ (u : (ZMod (2 ^ r * N))ˣ) k, F k ≠ 0 → F (u * k) ≠ 0 := by
    intro u k hk
    obtain ⟨σ, hσ⟩ := H.gal u
    have := ft_gal σ u hσ (fun x => ((f x : ℤ) : ℚ)) k
    rw [← hFQ] at this
    rw [← this]; simpa using hk
  have hsu : ∀ (u : (ZMod (2 ^ r * N))ˣ) k, F k ≠ 0 → s (u * k) = s k := by
    intro u k hk
    obtain ⟨σ, hσ⟩ := H.gal u
    have h1 := ft_gal σ u hσ (fun x => ((f x : ℤ) : ℚ)) k
    rw [← hFQ] at h1
    have h2 := ft_gal σ u hσ (fun x => ((g x : ℤ) : ℚ)) k
    rw [← hGQ] at h2
    rw [hsG k, hsG (u * k), map_mul, h1] at h2
    have h3 := mul_right_cancel₀ (hSF u k hk) h2
    rw [← h3]
    rcases hs1 k with h | h <;> simp [h]
  have hs0 : s 0 = 1 := by simp only [s]; rw [if_pos h0']
  have R4 : ∀ k₁ k₂ k₃ k₄, k₁ + k₂ + k₃ + k₄ = 0 → F k₁ ≠ 0 → F k₂ ≠ 0 → F k₃ ≠ 0 → F k₄ ≠ 0 →
      s k₁ * s k₂ * s k₃ * s k₄ = 1 := by
    intro k₁ k₂ k₃ k₄ hk h1 h2 h3 h4
    have := P4 k₁ k₂ k₃ k₄ hk
    rw [hsG k₁, hsG k₂, hsG k₃, hsG k₄] at this
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4)
    linear_combination -this
  have tu := two_units (2 ^ r * N) (NeZero.pos _)
  -- relation (ii)
  have rel_even : ∀ ξ η t, F ξ ≠ 0 → F η ≠ 0 → ξ = 2 * t * η → s ξ = 1 := by
    intro ξ η t h1 h2 h3
    obtain ⟨u, v, huv⟩ := tu (-t)
    have := R4 ξ (u * η) (v * η) 0 (by rw [h3]; linear_combination η * huv) h1 (hSF _ _ h2) (hSF _ _ h2) h0
    rw [hsu u _ h2, hsu v _ h2, hs0] at this
    linear_combination this - s ξ * hss η
  -- relation (i)
  have rel_low : ∀ k l ζ t, ∀ w : (ZMod (2 ^ r * N))ˣ, F k ≠ 0 → F l ≠ 0 → F ζ ≠ 0 →
      w * k - l = 2 * t * ζ → s k = s l := by
    intro k l ζ t w h1 h2 h3 h4
    obtain ⟨u, v, huv⟩ := tu (-t)
    have := R4 (w * k) (((-1 : (ZMod (2 ^ r * N))ˣ) : ZMod (2 ^ r * N)) * l) (u * ζ) (v * ζ)
      (by push_cast; linear_combination h4 + ζ * huv) (hSF _ _ h1) (hSF _ _ h2) (hSF _ _ h3) (hSF _ _ h3)
    rw [hsu w _ h1, hsu _ _ h2, hsu _ _ h3, hsu _ _ h3] at this
    linear_combination s l * this - s k * hss l - s k * s l * s l * hss ζ
  have h2N : (2 : ZMod (2 ^ r * N)) ^ r * N = 0 := by
    have := ZMod.natCast_self (2 ^ r * N)
    push_cast at this; exact this
  -- top dyadic level
  have hex : ∃ i, ∀ k, F k ≠ 0 → (2 : ZMod (2 ^ r * N)) ^ i * N * k = 0 :=
    ⟨r, fun k _ => by rw [h2N, zero_mul]⟩
  obtain ⟨j₀, hj₀, hmin⟩ : ∃ j₀, (∀ k, F k ≠ 0 → (2 : ZMod (2 ^ r * N)) ^ j₀ * N * k = 0) ∧
      ∀ i < j₀, ¬ ∀ k, F k ≠ 0 → (2 : ZMod (2 ^ r * N)) ^ i * N * k = 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  have eqcase : (∀ k, F k ≠ 0 → s k = 1) → f = g := by
    intro h
    have : (fun x => (f x : K)) = (fun x => (g x : K)) := by
      apply ft_injective H.prim
      intro k
      rw [← hF, ← hG, hsG]
      by_cases hk : F k = 0
      · rw [hk, mul_zero]
      · rw [h k hk, one_mul]
    funext x
    exact_mod_cast congrFun this x
  rcases Nat.eq_zero_or_pos j₀ with hj | hj
  · -- everything has odd order
    refine ⟨0, fun x => ?_⟩
    rw [sub_zero, eqcase]
    intro k hk
    have h1 := hj₀ k hk
    rw [hj, pow_zero, one_mul] at h1
    obtain ⟨m, hm⟩ := hN
    apply rel_even k k (-m) hk hk
    have : (N : ZMod (2 ^ r * N)) = 2 * m + 1 := by
      have := congrArg (Nat.cast : ℕ → ZMod (2 ^ r * N)) hm
      push_cast at this; exact this
    rw [this] at h1
    linear_combination h1
  · obtain ⟨j, rfl⟩ : ∃ j, j₀ = j + 1 := ⟨j₀ - 1, by omega⟩
    have h3 := hmin j (by omega)
    push Not at h3
    obtain ⟨ζ, hζ, hζ2⟩ := h3
    set h₀ : ZMod (2 ^ r * N) := 2 ^ j * N with hh₀
    let low : ZMod (2 ^ r * N) → Prop := fun k => h₀ * k = 0
    have tlow : ∀ k, low k → ψ (k * h₀) = 1 := by
      intro k hk
      rw [mul_comm k h₀, show h₀ * k = 0 from hk, AddChar.map_zero_eq_one]
    have thigh : ∀ k, F k ≠ 0 → ¬ low k → ψ (k * h₀) = -1 := by
      intro k hk hl
      have e1 : ψ (k * h₀) * ψ (k * h₀) = 1 := by
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_zero_eq_one ψ]
        congr 1
        rw [← hj₀ k hk, hh₀]; ring
      rcases mul_self_eq_one_iff.1 e1 with h | h
      · exfalso; apply hl
        have := (H.prim.zmod_char_eq_one_iff _ _).1 h
        rw [mul_comm k h₀] at this; exact this
      · exact h
    -- lower signs vanish
    have hlow1 : ∀ k, F k ≠ 0 → low k → s k = 1 := by
      let Q : ZMod (2 ^ r * N) → Prop := fun k =>
        ∃ l, F l ≠ 0 ∧ low l ∧ s l = -1 ∧ ∃ w : (ZMod (2 ^ r * N))ˣ, 2 ^ r * (w * k - l) = 0
      have hQ : ∀ k, Q (k + N) ↔ Q k := by
        intro k
        have : ∀ w l : ZMod (2 ^ r * N), 2 ^ r * (w * (k + N) - l) = 2 ^ r * (w * k - l) := by
          intro w l; linear_combination w * h2N
        simp only [Q, this]
      let H₁ : ZMod (2 ^ r * N) → ℤ := fun x => (f x - g x) + (f (x - h₀) - g (x - h₀))
      have hft : ∀ k, ft ψ (fun x => (H₁ x : K)) k = (1 + ψ (k * h₀)) * (F k - G k) := by
        intro k
        have e1 : (fun x => (H₁ x : K)) = fun x => ((f x : K) - g x) + ((fun y => (f y : K) - g y) (x - h₀)) := by
          funext x; simp only [H₁]; push_cast; ring
        rw [e1, ft_add, ft_shift (fun y => (f y : K) - g y), ft_sub, ← hF, ← hG]; ring
      have hval : ∀ k, ft ψ (fun x => (H₁ x : K)) k = if Q k then 2 ^ 2 * ft ψ (fun x => (f x : K)) k else 0 := by
        intro k
        rw [hft, ← hF, hsG k]
        by_cases hk : F k = 0
        · rw [hk]; simp
        by_cases hl : low k
        · rw [tlow k hl]
          rcases hs1 k with h | h
          · rw [h, if_neg]
            · ring
            · rintro ⟨l, g1, g2, g3, w, hw⟩
              obtain ⟨t, ht⟩ := low_two hN j ((w : ZMod (2 ^ r * N)) * k - l) ζ
                (by
                  have a1 : h₀ * k = 0 := hl
                  have a2 : h₀ * l = 0 := g2
                  rw [← hh₀]; linear_combination (w : ZMod (2 ^ r * N)) * a1 - a2) hζ2 hw
              have := rel_low k l ζ t w hk g1 hζ ht
              rw [h, g3] at this
              exact hself 1 one_ne_zero this
          · rw [h, if_pos ⟨k, hk, hl, h, 1, by simp⟩]; ring
        · rw [thigh k hk hl, if_neg]
          · ring
          · rintro ⟨l, g1, g2, g3, w, hw⟩
            obtain ⟨t, ht⟩ := low_high hN j l k g2 hl w⁻¹ (by
              have : ((w⁻¹ : (ZMod (2 ^ r * N))ˣ) : ZMod (2 ^ r * N)) * w = 1 := by
                rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
              linear_combination (-((w⁻¹ : (ZMod (2 ^ r * N))ˣ) : ZMod (2 ^ r * N))) * hw + 2 ^ r * k * this)
            have := rel_even l k t g1 hk ht
            rw [g3] at this
            exact hself 1 one_ne_zero this.symm
      have hdiv := divis hN H.prim Q hQ H₁ f 2 hval
      have hzero : ∀ x, H₁ x = 0 := by
        intro x
        obtain ⟨z, hz⟩ := hdiv x
        simp only [H₁] at hz ⊢
        rcases hf x with a1 | a1 <;> rcases hg x with a2 | a2 <;> rcases hf (x - h₀) with a3 | a3 <;>
          rcases hg (x - h₀) with a4 | a4 <;> rw [a1, a2, a3, a4] at hz ⊢ <;> norm_num at hz ⊢ <;> omega
      intro k hk hl
      rcases hs1 k with h | h
      · exact h
      · exfalso
        have h1 := hft k
        have h2 : (fun x => (H₁ x : K)) = fun _ => 0 := by funext x; rw [hzero]; simp
        rw [h2, tlow k hl, hsG k, h] at h1
        have h3 : ft ψ (fun _ => (0 : K)) k = 0 := by simp [ft]
        rw [h3] at h1
        have h4 : (2 : K) * (2 * F k) = 0 := by linear_combination -h1
        exact hk ((mul_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left two_ne_zero)).resolve_left two_ne_zero)
    have low_unit : ∀ (u : (ZMod (2 ^ r * N))ˣ) k, low k → low (u * k) := by
      intro u k hk
      show h₀ * (u * k) = 0
      rw [mul_left_comm, show h₀ * k = 0 from hk, mul_zero]
    have hhigh : ∀ k l, F k ≠ 0 → F l ≠ 0 → ¬ low k → ¬ low l → ∀ w : (ZMod (2 ^ r * N))ˣ,
        2 ^ r * (w * k - l) = 0 → s l = s k := by
      intro k l hk hl hk2 hl2 w hw
      obtain ⟨u, hu⟩ := high_high hN j k l hk2 (hj₀ k hk) hl2 (hj₀ l hl) w hw
      rw [hu, hsu u k hk]
    by_cases hbad : ∃ k l, F k ≠ 0 ∧ F l ≠ 0 ∧ low k ∧ ¬ low l ∧ s l = -1 ∧
        ∃ w : (ZMod (2 ^ r * N))ˣ, 2 ^ r * (w * k - l) = 0
    · -- translate by h₀
      obtain ⟨k₀, l₀, hk₀, hl₀, hk₀2, hl₀2, hsl₀, w₀, hw₀⟩ := hbad
      refine ⟨h₀, fun x => ?_⟩
      have hG1 : ft ψ (fun x => ((g (x - h₀) : ℤ) : K)) = fun k => ψ (k * h₀) * G k := by
        funext k; rw [ft_shift (fun y => (g y : K)), hG]
      have := final hN H.prim f (fun x => g (x - h₀)) hf (fun x => hg _) F
        (fun k => ψ (k * h₀) * G k) hF hG1.symm low ?_ ?_ ?_ ?_
      · exact congrFun this x
      · intro k
        by_cases hk : F k = 0
        · left; rw [hsG, hk]; simp
        by_cases hl : low k
        · rw [tlow k hl, one_mul]; exact hs k
        · rw [thigh k hk hl]
          rcases hs k with h | h
          · right; rw [h]; ring
          · left; rw [h]; ring
      · intro k hk hl
        show ψ (k * h₀) * G k = F k
        rw [tlow k hl, hsG, hlow1 k hk hl]; ring
      · intro k l hk hl hk2 hl2 w hw h
        have h1 := hhigh k l hk hl hk2 hl2 w hw
        rw [thigh l hl hl2, hsG] at h
        show ψ (k * h₀) * G k = - F k
        rw [thigh k hk hk2, hsG, ← h1]
        have h2 : (s l - 1) * F l = 0 := by linear_combination -h
        have h3 := (mul_eq_zero.1 h2).resolve_right hl
        linear_combination (-F k) * h3
      · intro k l hk hl hk2 hl2 w hw
        show ψ (l * h₀) * G l = F l
        rw [thigh l hl hl2, hsG]
        -- synchronisation
        have hd1 : ¬ low (w₀ * k₀ - l₀) := by
          intro h
          apply hl₀2
          have a1 : h₀ * k₀ = 0 := hk₀2
          have a2 : h₀ * (w₀ * k₀ - l₀) = 0 := h
          show h₀ * l₀ = 0
          linear_combination (w₀ : ZMod (2 ^ r * N)) * a1 - a2
        have hd2 : ¬ low (w * k - l) := by
          intro h
          apply hl2
          have a1 : h₀ * k = 0 := hk2
          have a2 : h₀ * (w * k - l) = 0 := h
          show h₀ * l = 0
          linear_combination (w : ZMod (2 ^ r * N)) * a1 - a2
        obtain ⟨u, hu⟩ := high_high hN j ((w₀ : ZMod (2 ^ r * N)) * k₀ - l₀) ((w : ZMod (2 ^ r * N)) * k - l) hd1
          (by linear_combination (w₀ : ZMod (2 ^ r * N)) * hj₀ k₀ hk₀ - hj₀ l₀ hl₀) hd2
          (by linear_combination (w : ZMod (2 ^ r * N)) * hj₀ k hk - hj₀ l hl) 1
          (by push_cast; linear_combination hw₀ - hw)
        have hr := R4 (((-w : (ZMod (2 ^ r * N))ˣ) : ZMod (2 ^ r * N)) * k) l
          (((u * w₀ : (ZMod (2 ^ r * N))ˣ) : ZMod (2 ^ r * N)) * k₀)
          (((-u : (ZMod (2 ^ r * N))ˣ) : ZMod (2 ^ r * N)) * l₀)
          (by push_cast; linear_combination -hu) (hSF _ _ hk) hl (hSF _ _ hk₀) (hSF _ _ hl₀)
        rw [hsu _ _ hk, hsu _ _ hk₀, hsu _ _ hl₀, hlow1 k hk hk2, hlow1 k₀ hk₀ hk₀2, hsl₀] at hr
        linear_combination (F l) * hr
    · refine ⟨0, fun x => ?_⟩
      rw [sub_zero]
      have := final hN H.prim f g hf hg F G hF hG low hs ?_ ?_ ?_
      · rw [this]
      · intro k hk hl; rw [hsG, hlow1 k hk hl, one_mul]
      · intro k l hk hl hk2 hl2 w hw h
        have h1 := hhigh k l hk hl hk2 hl2 w hw
        rw [hsG] at h
        rw [hsG, ← h1]
        have h2 : (s l + 1) * F l = 0 := by linear_combination h
        have h3 := (mul_eq_zero.1 h2).resolve_right hl
        linear_combination F k * h3
      · intro k l hk hl hk2 hl2 w hw
        rcases hs1 l with h | h
        · rw [hsG, h, one_mul]
        · exact absurd ⟨k, l, hk, hl, hk2, hl2, h, w, hw⟩ hbad
end

/-! ### Part E: decks and the main theorem -/

/-- the number of `x` with `x + T ⊆ A` -/
def placements {n : ℕ} [NeZero n] (A T : Finset (ZMod n)) : ℕ :=
  #{x : ZMod n | T.image (fun t => x + t) ⊆ A}

/-- the number of different translates of `T` that are contained in `A` -/
def copies {n : ℕ} [NeZero n] (A T : Finset (ZMod n)) : ℕ :=
  #{C ∈ univ.image (fun x : ZMod n => T.image (fun t => x + t)) | C ⊆ A}

/-- `placements` is `copies` times the number of translations that fix `T`. -/
theorem placements_eq {n : ℕ} [NeZero n] (A T : Finset (ZMod n)) :
    placements A T = copies A T * #{x : ZMod n | T.image (fun t => x + t) = T} := by
  unfold placements copies
  rw [card_eq_sum_card_fiberwise (f := fun x : ZMod n => T.image (fun t => x + t))
    (t := {C ∈ univ.image (fun x : ZMod n => T.image (fun t => x + t)) | C ⊆ A})]
  · rw [sum_const_nat]
    intro C hC
    rw [mem_filter, mem_image] at hC
    obtain ⟨⟨x₀, _, hx₀⟩, hCA⟩ := hC
    refine card_nbij' (fun x => x - x₀) (fun x => x + x₀) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      have h1 := hx.2.trans hx₀.symm
      have h2 := congrArg (fun S : Finset (ZMod n) => S.image (fun t => -x₀ + t)) h1
      simp only [image_image] at h2
      have e1 : ((fun t => -x₀ + t) ∘ fun t => x + t) = fun t => x - x₀ + t := by
        funext t; simp only [Function.comp]; ring
      have e2 : ((fun t => -x₀ + t) ∘ fun t => x₀ + t) = id := by
        funext t; simp
      rw [e1, e2, image_id] at h2
      exact h2
    · intro x hx
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      have h2 := congrArg (fun S : Finset (ZMod n) => S.image (fun t => x₀ + t)) hx
      simp only [image_image] at h2
      have h3 : T.image (fun t => x + x₀ + t) = C := by
        rw [← hx₀, ← h2]
        congr 1; funext t; simp only [Function.comp]; ring
      exact ⟨by rw [h3]; exact hCA, h3⟩
    · intro x _; simp
    · intro x _; simp
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_image] at hx ⊢
    exact ⟨⟨x, rfl⟩, hx⟩

theorem D4_ind {n : ℕ} [NeZero n] {K : Type*} [Field K] (A : Finset (ZMod n)) (t₁ t₂ t₃ : ZMod n) :
    D4 (fun x => (((if x ∈ A then 1 else 0 : ℚ)) : K)) t₁ t₂ t₃ = placements A {0, t₁, t₂, t₃} := by
  unfold D4 placements
  rw [card_filter]
  push_cast
  refine sum_congr rfl fun x _ => ?_
  simp only [image_insert, image_singleton, add_zero, insert_subset_iff, singleton_subset_iff]
  by_cases h0 : x ∈ A <;> by_cases h1 : x + t₁ ∈ A <;> by_cases h2 : x + t₂ ∈ A <;>
    by_cases h3 : x + t₃ ∈ A <;> simp [h0, h1, h2, h3]

theorem four_deck_of_nice {r N : ℕ} [NeZero (2 ^ r * N)] (hN : Odd N) {K : Type*} [Field K] [Algebra ℚ K]
    {ψ : AddChar (ZMod (2 ^ r * N)) K} (H : Nice (2 ^ r * N) K ψ) (A B : Finset (ZMod (2 ^ r * N)))
    (h : ∀ T : Finset (ZMod (2 ^ r * N)), #T ≤ 4 → placements A T = placements B T) :
    ∃ c, B = A.image (fun a => a + c) := by
  classical
  have : CharZero K := algebraRat.charZero K
  let ind : Finset (ZMod (2 ^ r * N)) → ZMod (2 ^ r * N) → ℚ := fun A x => if x ∈ A then 1 else 0
  let F : ZMod (2 ^ r * N) → K := ft ψ (fun x => (ind A x : K))
  let G : ZMod (2 ^ r * N) → K := ft ψ (fun x => (ind B x : K))
  have hcard : ∀ A : Finset (ZMod (2 ^ r * N)), placements A {0} = #A := by
    intro A; unfold placements; congr 1; ext x; simp
  have hAB : #A = #B := by rw [← hcard, ← hcard, h _ (by simp)]
  rcases A.eq_empty_or_nonempty with rfl | hA
  · refine ⟨0, ?_⟩
    rw [card_empty] at hAB
    rw [card_eq_zero.1 hAB.symm]; rfl
  have hF0' : ∀ A : Finset (ZMod (2 ^ r * N)), ft ψ (fun x => (ind A x : K)) 0 = #A := by
    intro A
    simp only [ft, ind, zero_mul, AddChar.map_zero_eq_one, one_mul]
    have h1 : ∀ x, (((if x ∈ A then 1 else 0 : ℚ)) : K) = if x ∈ A then 1 else 0 := by
      intro x; split_ifs <;> simp
    simp_rw [h1]
    rw [sum_boole, filter_mem_eq_inter, univ_inter]
  have h0 : F 0 ≠ 0 := by
    show ft ψ (fun x => (ind A x : K)) 0 ≠ 0
    rw [hF0']; exact Nat.cast_ne_zero.2 hA.card_ne_zero
  have h0' : G 0 = F 0 := by
    show ft ψ (fun x => (ind B x : K)) 0 = ft ψ (fun x => (ind A x : K)) 0
    rw [hF0', hF0', hAB]
  have hD : ∀ t₁ t₂ t₃, D4 (fun x => (ind A x : K)) t₁ t₂ t₃ = D4 (fun x => (ind B x : K)) t₁ t₂ t₃ := by
    intro t₁ t₂ t₃
    simp only [ind]
    rw [D4_ind, D4_ind, h _ (card_le_four)]
  have P4 : ∀ k₁ k₂ k₃ k₄, k₁ + k₂ + k₃ + k₄ = 0 → F k₁ * F k₂ * F k₃ * F k₄ = G k₁ * G k₂ * G k₃ * G k₄ := by
    intro k₁ k₂ k₃ k₄ hk
    show ft ψ _ k₁ * ft ψ _ k₂ * ft ψ _ k₃ * ft ψ _ k₄ = ft ψ _ k₁ * ft ψ _ k₂ * ft ψ _ k₃ * ft ψ _ k₄
    rw [four_prod _ _ _ _ _ hk, four_prod _ _ _ _ _ hk]
    simp_rw [hD]
  have hind : ∀ A x, ind A x = 0 ∨ ind A x = 1 := by
    intro A x; simp only [ind]; split_ifs <;> simp
  obtain ⟨d, hd⟩ := glued H (ind A) (ind B) (hind A) F G rfl rfl h0 h0' P4
  let zi : Finset (ZMod (2 ^ r * N)) → ZMod (2 ^ r * N) → ℤ := fun A x => if x ∈ A then 1 else 0
  have hz : ∀ A x, zi A x = 0 ∨ zi A x = 1 := by
    intro A x; simp only [zi]; split_ifs <;> simp
  have hzi : ∀ A x, ((zi A x : ℤ) : K) = ((ind A x : ℚ) : K) := by
    intro A x; simp only [zi, ind]; split_ifs <;> simp
  obtain ⟨e, he⟩ := signs hN H (zi A) (fun x => zi B (x - d)) (hz A) (fun x => hz B _) F
    (fun k => ψ (k * d) * G k) (by simp_rw [hzi]; rfl)
    (by
      funext k
      rw [ft_shift (fun y => ((zi B y : ℤ) : K))]
      simp_rw [hzi]; rfl) h0
    (by simp only [zero_mul]; rw [AddChar.map_zero_eq_one, one_mul, h0']) hd
    (by
      intro k₁ k₂ k₃ k₄ hk
      rw [P4 k₁ k₂ k₃ k₄ hk]
      have e1 : ψ (k₁ * d) * ψ (k₂ * d) * ψ (k₃ * d) * ψ (k₄ * d) = 1 := by
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
          ← AddChar.map_zero_eq_one ψ]
        congr 1
        linear_combination d * hk
      linear_combination (-(G k₁ * G k₂ * G k₃ * G k₄)) * e1)
  have hmem : ∀ x, x ∈ A ↔ x - e - d ∈ B := by
    intro x
    have := he x
    simp only [zi] at this
    by_cases h1 : x ∈ A <;> by_cases h2 : x - e - d ∈ B <;> simp [h1, h2] at this ⊢
  refine ⟨-e - d, ?_⟩
  ext y
  rw [mem_image]
  constructor
  · intro hy
    refine ⟨y + d + e, (hmem _).2 ?_, by ring⟩
    rw [show y + d + e - e - d = y by ring]; exact hy
  · rintro ⟨a, ha, rfl⟩
    have := (hmem a).1 ha
    rwa [show a + (-e - d) = a - e - d by ring]

/-- Subsets of `ZMod n` (any `n ≥ 1`) with the same placement counts of all patterns with at most
four elements are translates of each other. -/
theorem four_deck_placements (n : ℕ) [NeZero n] (A B : Finset (ZMod n))
    (h : ∀ T : Finset (ZMod n), #T ≤ 4 → placements A T = placements B T) :
    ∃ c : ZMod n, B = A.image (fun a => a + c) := by
  obtain ⟨r, N, hN, hn⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne n)
  subst hn
  have hNF : NumberField (CyclotomicField (2 ^ r * N) ℚ) := inferInstance
  have hNZ : NeZero ((2 ^ r * N : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.2 (NeZero.ne _)⟩
  have hcyc : IsCyclotomicExtension {2 ^ r * N} ℚ (CyclotomicField (2 ^ r * N) ℚ) :=
    CyclotomicField.isCyclotomicExtension (2 ^ r * N) ℚ
  obtain ⟨ψ, H⟩ := nice_cyclotomic (2 ^ r * N) (CyclotomicField (2 ^ r * N) ℚ)
  exact four_deck_of_nice hN H A B h

/-- **The 4-deck determines every subset of a cyclic group up to translation**: if every pattern `T`
with at most four elements has the same number of translates inside `A` as inside `B`, then `B` is a
translate of `A`. -/
theorem four_deck (n : ℕ) [NeZero n] (A B : Finset (ZMod n))
    (h : ∀ T : Finset (ZMod n), #T ≤ 4 → copies A T = copies B T) :
    ∃ c : ZMod n, B = A.image (fun a => a + c) :=
  four_deck_placements n A B fun T hT => by rw [placements_eq, placements_eq, h T hT]

/-! ### Part F: three-element patterns do not suffice for even `n > 10` (Keleti and Kolountzakis) -/

/-- The first set of Keleti and Kolountzakis, Theorem 2.22, as natural numbers. -/
def natE (k : ℕ) : Finset ℕ := {0} ∪ Ico 3 k ∪ {k + 1, k + 2}
/-- The second set. -/
def natF (k : ℕ) : Finset ℕ := {0, 1} ∪ Ico 3 k ∪ {k + 2}

section
variable {k : ℕ} [NeZero (2 * k)]

def toZ (k : ℕ) [NeZero (2 * k)] (S : Finset ℕ) : Finset (ZMod (2 * k)) := S.image (fun m : ℕ => (m : ZMod (2 * k)))

theorem mem_toZ (S : Finset ℕ) (hS : ∀ m ∈ S, m < 2 * k) (m : ℕ) (hm : m < 2 * k) :
    ((m : ZMod (2 * k)) ∈ toZ k S) ↔ m ∈ S := by
  unfold toZ
  rw [mem_image]
  constructor
  · rintro ⟨m', h1, h2⟩
    have h3 := congrArg ZMod.val h2
    rw [ZMod.val_natCast_of_lt (hS _ h1), ZMod.val_natCast_of_lt hm] at h3
    exact h3 ▸ h1
  · exact fun h => ⟨m, h, rfl⟩

theorem natE_lt (hk : 6 ≤ k) : ∀ m ∈ natE k, m < 2 * k := by
  intro m hm; simp [natE] at hm; omega
theorem natF_lt (hk : 6 ≤ k) : ∀ m ∈ natF k, m < 2 * k := by
  intro m hm; simp [natF] at hm; omega

theorem not_translate (hk : 6 ≤ k) (c : ZMod (2 * k)) :
    toZ k (natF k) ≠ (toZ k (natE k)).image (fun a => a + c) := by
  intro h
  obtain ⟨d, hd, rfl⟩ : ∃ d < 2 * k, (d : ZMod (2 * k)) = c := ⟨c.val, ZMod.val_lt c, ZMod.natCast_zmod_val c⟩
  have key : ∀ m, m ∈ natE k → m + d < 2 * k → m + d ∈ natF k := by
    intro m hm hlt
    rw [← mem_toZ _ (natF_lt hk) _ hlt, h, mem_image]
    exact ⟨m, (mem_toZ _ (natE_lt hk) _ (natE_lt hk m hm)).2 hm, by push_cast; rfl⟩
  have h0 := key 0 (by simp [natE]) (by omega)
  have h3 := key 3 (by simp [natE]; omega)
  have h4 := key 4 (by simp [natE]; omega)
  have hl := key (k - 1) (by simp [natE]; omega)
  have hx := key (k - d)
  simp only [natE, natF, mem_union, mem_insert, mem_singleton, mem_Ico] at h0 h3 h4 hl hx
  by_cases hd0 : d = 0
  · subst hd0
    have h1 : ((1 : ℕ) : ZMod (2 * k)) ∈ toZ k (natF k) := (mem_toZ _ (natF_lt hk) _ (by omega)).2 (by simp [natF])
    rw [h] at h1
    simp only [Nat.cast_zero, add_zero, image_id'] at h1
    have := (mem_toZ _ (natE_lt hk) _ (by omega)).1 h1
    simp [natE] at this; omega
  · omega

variable {K : Type*} [Field K] [Algebra ℚ K] {ψ : AddChar (ZMod (2 * k)) K}

/-- transform of an indicator given by natural numbers -/
theorem ft_toZ (S : Finset ℕ) (hS : ∀ m ∈ S, m < 2 * k) (s : ZMod (2 * k)) :
    ft ψ (fun x => (((if x ∈ toZ k S then 1 else 0 : ℚ)) : K)) s = ∑ m ∈ S, ψ s ^ m := by
  unfold ft
  have : ∀ x, ψ (s * x) * (((if x ∈ toZ k S then 1 else 0 : ℚ)) : K) = if x ∈ toZ k S then ψ (s * x) else 0 := by
    intro x; split_ifs <;> simp
  simp_rw [this]
  rw [sum_ite_mem, univ_inter, toZ, sum_image]
  · refine sum_congr rfl fun m _ => ?_
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm s]
  · intro a ha b hb hab
    have h3 : (a : ZMod (2 * k)).val = (b : ZMod (2 * k)).val := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt (hS _ ha), ZMod.val_natCast_of_lt (hS _ hb)] at h3

theorem sum_natE (hk : 6 ≤ k) (z : K) :
    ∑ m ∈ natE k, z ^ m = 1 + ∑ m ∈ Ico 3 k, z ^ m + z ^ (k + 1) + z ^ (k + 2) := by
  unfold natE
  rw [sum_union, sum_union, sum_singleton, sum_pair (by omega)]
  · ring
  · simp
  · rw [disjoint_left]; intro m hm; simp at hm ⊢; omega

theorem sum_natF (hk : 6 ≤ k) (z : K) :
    ∑ m ∈ natF k, z ^ m = 1 + z + ∑ m ∈ Ico 3 k, z ^ m + z ^ (k + 2) := by
  unfold natF
  rw [sum_union, sum_union, sum_singleton, sum_pair (by omega)]
  · ring
  · rw [disjoint_left]; intro m hm; simp at hm ⊢; omega
  · rw [disjoint_left]; intro m hm; simp at hm ⊢; omega

theorem three_placements (hk : 6 ≤ k) (hψ : ψ.IsPrimitive) (t₁ t₂ : ZMod (2 * k)) :
    placements (toZ k (natE k) : Finset (ZMod (2 * k))) {0, t₁, t₂} = placements (toZ k (natF k)) {0, t₁, t₂} := by
  have : CharZero K := algebraRat.charZero K
  let e : ZMod (2 * k) → K := fun x => (((if x ∈ toZ k (natE k) then 1 else 0 : ℚ)) : K)
  let f : ZMod (2 * k) → K := fun x => (((if x ∈ toZ k (natF k) then 1 else 0 : ℚ)) : K)
  have he : ∀ s, ft ψ e s = 1 + ∑ m ∈ Ico 3 k, ψ s ^ m + ψ s ^ (k + 1) + ψ s ^ (k + 2) := fun s => by
    rw [← sum_natE hk]; exact ft_toZ _ (natE_lt hk) s
  have hf : ∀ s, ft ψ f s = 1 + ψ s + ∑ m ∈ Ico 3 k, ψ s ^ m + ψ s ^ (k + 2) := fun s => by
    rw [← sum_natF hk]; exact ft_toZ _ (natF_lt hk) s
  -- even nonzero frequencies vanish
  have heven : ∀ s : ZMod (2 * k), (k : ZMod (2 * k)) * s = 0 → s ≠ 0 → ft ψ e s = 0 ∧ ft ψ f s = 0 := by
    intro s h1 h2
    have hz : ψ s ≠ 1 := fun h => h2 ((hψ.zmod_char_eq_one_iff _ _).1 h)
    have hzk : ψ s ^ k = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, h1, AddChar.map_zero_eq_one]
    have hP : ∑ m ∈ range k, ψ s ^ m = 0 := by
      have := mul_geom_sum (ψ s) k
      rw [hzk, sub_self] at this
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hz)
    have hP2 : ∑ m ∈ Ico 3 k, ψ s ^ m = - (1 + ψ s + ψ s ^ 2) := by
      have h3 := sum_range_add_sum_Ico (fun m => ψ s ^ m) (show 3 ≤ k by omega)
      rw [hP] at h3
      simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one] at h3
      linear_combination h3
    constructor
    · rw [he, hP2, pow_add, pow_add, hzk]; ring
    · rw [hf, hP2, pow_add, hzk]; ring
  -- the reflection E = k + 2 - F
  have hrefl : ∀ s, ft ψ e s = ψ (s * (k + 2)) * ft ψ f (-s) := by
    intro s
    rw [he, hf]
    have h1 : ψ s * ψ (-s) = 1 := by rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    have h2 : ψ (s * (k + 2)) = ψ s ^ (k + 2) := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]; push_cast; rw [mul_comm s]
    have h3 : ∀ m ≤ k + 2, ψ s ^ (k + 2) * ψ (-s) ^ m = ψ s ^ (k + 2 - m) := by
      intro m hm
      rw [← Nat.sub_add_cancel hm, pow_add, mul_assoc, ← mul_pow, h1, one_pow, mul_one,
        Nat.sub_add_cancel hm]
    have h4 : ψ s ^ (k + 2) * ∑ m ∈ Ico 3 k, ψ (-s) ^ m = ∑ m ∈ Ico 3 k, ψ s ^ m := by
      rw [mul_sum]
      refine sum_nbij' (fun m => k + 2 - m) (fun m => k + 2 - m) ?_ ?_ ?_ ?_ ?_
      · intro m hm; rw [mem_Ico] at *; omega
      · intro m hm; rw [mem_Ico] at *; omega
      · intro m hm; rw [mem_Ico] at hm; omega
      · intro m hm; rw [mem_Ico] at hm; omega
      · intro m hm; rw [mem_Ico] at hm; exact h3 m (by omega)
    rw [h2]
    have h5 := h3 1 (by omega)
    have h6 := h3 (k + 2) le_rfl
    rw [pow_one, show k + 2 - 1 = k + 1 by omega] at h5
    rw [Nat.sub_self, pow_zero] at h6
    linear_combination -h4 - h5 - h6
  have hpair : ∀ s, ft ψ e s * ft ψ e (-s) = ft ψ f s * ft ψ f (-s) := by
    intro s
    rw [hrefl s, hrefl (-s), neg_neg]
    have : ψ (s * (k + 2)) * ψ (-s * (k + 2)) = 1 := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_zero_eq_one ψ]; congr 1; ring
    linear_combination ft ψ f (-s) * ft ψ f s * this
  have h00 : ft ψ e 0 = ft ψ f 0 := by rw [hrefl 0]; simp
  have hpar : ∀ s : ZMod (2 * k), (k : ZMod (2 * k)) * s = 0 ∨ (k : ZMod (2 * k)) * s = k := by
    intro s
    have h2 : (2 : ZMod (2 * k)) * k = 0 := by
      have := ZMod.natCast_self (2 * k); push_cast at this; exact this
    rw [← ZMod.natCast_zmod_val s]
    rcases Nat.even_or_odd' s.val with ⟨m, hm | hm⟩ <;> rw [hm] <;> push_cast
    · left; linear_combination m * h2
    · right; linear_combination m * h2
  have hk0 : (k : ZMod (2 * k)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; intro h; have := Nat.le_of_dvd (by omega) h; omega
  have h3 : ∀ s₁ s₂ s₃ : ZMod (2 * k), s₁ + s₂ + s₃ = 0 →
      ft ψ e s₁ * ft ψ e s₂ * ft ψ e s₃ = ft ψ f s₁ * ft ψ f s₂ * ft ψ f s₃ := by
    intro s₁ s₂ s₃ hs
    have hsum : (k : ZMod (2 * k)) * s₁ + k * s₂ + k * s₃ = 0 := by linear_combination k * hs
    have h2 : (2 : ZMod (2 * k)) * k = 0 := by
      have := ZMod.natCast_self (2 * k); push_cast at this; exact this
    by_cases c1 : (k : ZMod (2 * k)) * s₁ = 0
    · by_cases d1 : s₁ = 0
      · subst d1
        have : s₃ = -s₂ := by linear_combination hs
        rw [this, h00, mul_assoc, mul_assoc, hpair]
      · rw [(heven _ c1 d1).1, (heven _ c1 d1).2]; ring
    by_cases c2 : (k : ZMod (2 * k)) * s₂ = 0
    · by_cases d1 : s₂ = 0
      · subst d1
        have : s₃ = -s₁ := by linear_combination hs
        rw [this, h00, mul_right_comm, hpair, mul_right_comm]
      · rw [(heven _ c2 d1).1, (heven _ c2 d1).2]; ring
    have c3 : (k : ZMod (2 * k)) * s₃ = 0 := by
      rw [(hpar s₁).resolve_left c1, (hpar s₂).resolve_left c2] at hsum
      linear_combination hsum - h2
    by_cases d1 : s₃ = 0
    · subst d1
      have : s₂ = -s₁ := by linear_combination hs
      rw [this, h00, hpair]
    · rw [(heven _ c3 d1).1, (heven _ c3 d1).2]; ring
  -- back to the counts
  have hshift : ∀ (g : ZMod (2 * k) → K) t s, ft ψ (fun x => g (x + t)) s = ψ (-(s * t)) * ft ψ g s := by
    intro g t s
    have := ft_shift (ψ := ψ) g (-t) s
    simp only [sub_neg_eq_add, mul_neg] at this
    exact this
  have hmain := parseval4 hψ e (fun x => e (x + t₁)) (fun x => e (x + t₂)) (fun _ => 1)
    f (fun x => f (x + t₁)) (fun x => f (x + t₂)) (fun _ => 1) (by
      intro k₁ k₂ k₃ k₄ hk
      rw [hshift, hshift, hshift, hshift, ft_one hψ]
      split_ifs with h4
      · rw [h4, add_zero] at hk
        linear_combination (ψ (-(k₂ * t₁)) * ψ (-(k₃ * t₂)) * ((2 * k : ℕ) : K)) * h3 _ _ _ hk
      · simp)
  have hD : ∀ A : Finset (ZMod (2 * k)),
      (fun g : ZMod (2 * k) → K => ∑ x, g x * g (x + t₁) * g (x + t₂) * 1)
        (fun x => (((if x ∈ A then 1 else 0 : ℚ)) : K)) = placements A {0, t₁, t₂} := by
    intro A
    unfold placements
    rw [card_filter]
    push_cast
    refine sum_congr rfl fun x _ => ?_
    simp only [image_insert, image_singleton, add_zero, insert_subset_iff, singleton_subset_iff]
    by_cases h0 : x ∈ A <;> by_cases h1 : x + t₁ ∈ A <;> by_cases h2 : x + t₂ ∈ A <;> simp [h0, h1, h2]
  have h5 := (hD (toZ k (natE k))).symm.trans (hmain.trans (hD (toZ k (natF k))))
  exact_mod_cast h5
end

theorem placements_translate {n : ℕ} [NeZero n] (A T : Finset (ZMod n)) (c : ZMod n) :
    placements A (T.image (fun t => c + t)) = placements A T := by
  unfold placements
  refine card_nbij' (fun x => x + c) (fun x => x - c) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, image_image] at hx ⊢
    convert hx using 2; funext t; simp only [Function.comp]; ring
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, image_image] at hx ⊢
    convert hx using 2; funext t; simp only [Function.comp]; ring
  · intro x _; simp
  · intro x _; simp

theorem stab_pos {n : ℕ} [NeZero n] (T : Finset (ZMod n)) :
    0 < #{x : ZMod n | T.image (fun t => x + t) = T} :=
  card_pos.2 ⟨0, by rw [mem_filter]; exact ⟨mem_univ _, by simp⟩⟩

/-- For every even `n > 10` patterns with at most three elements are not enough. -/
theorem three_deck_fails (n : ℕ) [NeZero n] (hn : Even n) (h10 : 10 < n) :
    ∃ A B : Finset (ZMod n), (∀ T : Finset (ZMod n), #T ≤ 3 → copies A T = copies B T) ∧
      ∀ c : ZMod n, B ≠ A.image (fun a => a + c) := by
  obtain ⟨k, hk⟩ := hn
  obtain rfl : n = 2 * k := by omega
  have hk6 : 6 ≤ k := by omega
  refine ⟨toZ k (natE k), toZ k (natF k), fun T hT => ?_, fun c => not_translate hk6 c⟩
  have hNF : NumberField (CyclotomicField (2 * k) ℚ) := inferInstance
  have hNZ : NeZero ((2 * k : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.2 (NeZero.ne _)⟩
  have hcyc : IsCyclotomicExtension {2 * k} ℚ (CyclotomicField (2 * k) ℚ) :=
    CyclotomicField.isCyclotomicExtension (2 * k) ℚ
  obtain ⟨ψ, H⟩ := nice_cyclotomic (2 * k) (CyclotomicField (2 * k) ℚ)
  have h3 := three_placements hk6 H.prim
  have hP : placements (toZ k (natE k)) T = placements (toZ k (natF k)) T := by
    rcases T.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp [placements]
    · obtain ⟨t₁, t₂, ht⟩ : ∃ t₁ t₂, T.image (fun t => -a + t) = {0, t₁, t₂} := by
        have h0 : (0 : ZMod (2 * k)) ∈ T.image (fun t => -a + t) := mem_image.2 ⟨a, ha, by ring⟩
        have hc : #((T.image (fun t => -a + t)).erase 0) ≤ 2 := by
          rw [card_erase_of_mem h0]
          have := card_image_le (s := T) (f := fun t => -a + t)
          omega
        have hi := insert_erase h0
        generalize (T.image (fun t => -a + t)).erase 0 = R at hc hi
        interval_cases hR : #R
        · rw [card_eq_zero] at hR; subst hR
          exact ⟨0, 0, by rw [← hi]; simp⟩
        · obtain ⟨x, rfl⟩ := card_eq_one.1 hR
          exact ⟨x, x, by rw [← hi]; simp⟩
        · obtain ⟨x, y, _, rfl⟩ := card_eq_two.1 hR
          exact ⟨x, y, hi.symm⟩
      rw [← placements_translate _ T (-a), ← placements_translate (toZ k (natF k)) T (-a), ht]
      exact h3 t₁ t₂
  rw [placements_eq, placements_eq] at hP
  exact Nat.eq_of_mul_eq_mul_right (stab_pos T) hP

/-- `k` element patterns determine every subset of `ZMod n` up to translation. -/
def Reconstructs (n : ℕ) [NeZero n] (k : ℕ) : Prop :=
  ∀ A B : Finset (ZMod n), (∀ T : Finset (ZMod n), #T ≤ k → copies A T = copies B T) →
    ∃ c : ZMod n, B = A.image (fun a => a + c)

/-- **Pebody's Conjecture 8.1**: for every even `n > 10` the least `k` such that the `k`-deck
determines every subset of the cyclic group of order `n` up to translation is `4`. -/
theorem pebody_conjecture (n : ℕ) [NeZero n] (hn : Even n) (h10 : 10 < n) :
    IsLeast {k | Reconstructs n k} 4 := by
  refine ⟨fun A B h => four_deck n A B h, fun k hk => ?_⟩
  by_contra hlt
  obtain ⟨A, B, h1, h2⟩ := three_deck_fails n hn h10
  obtain ⟨c, hc⟩ := hk A B fun T hT => h1 T (by omega)
  exact h2 c hc

/-! ### Small checks of the definitions -/

example : copies ({0, 1, 3} : Finset (ZMod 7)) {0, 1} = 1 := by decide
example : copies ({0, 1, 2, 3} : Finset (ZMod 4)) {0, 2} = 2 := by decide
example : placements ({0, 1, 2, 3} : Finset (ZMod 4)) {0, 2} = 4 := by decide
example : copies ({0, 1, 3} : Finset (ZMod 7)) {0, 1, 3} = 1 := by decide

end Pebody
