module

public import Mathlib
public import Toeplitz20.Defs

@[expose] public section

/-!
# Natural numbers as lists of lanes

`pk k f` packs `f 0, ..., f (2 ^ k - 1)` into one number, `w` bits each. Addition, bitwise "and" with a mask,
and splitting into halves act lane by lane.
-/

namespace Toeplitz20

/-- `f 0, ..., f (2 ^ k - 1)` packed into one number. -/
def pk : ℕ → (ℕ → ℕ) → ℕ
  | 0, f => f 0
  | k + 1, f => pk k f + blk k * pk k (fun m => f (m + 2 ^ k))

theorem blk_eq (k : ℕ) : blk k = 2 ^ (w * 2 ^ k) := rfl

theorem blk_succ (k : ℕ) : blk (k + 1) = blk k * blk k := by
  rw [blk_eq, blk_eq, ← pow_add]; congr 1; ring

theorem blk_pos (k : ℕ) : 0 < blk k := by rw [blk_eq]; positivity

theorem pk_lt (k : ℕ) : ∀ f : ℕ → ℕ, (∀ m, f m < 2 ^ w) → pk k f < blk k := by
  induction k with
  | zero => intro f hf; simpa [pk, blk_eq] using hf 0
  | succ k ih =>
    intro f hf
    have h1 := ih f hf
    have h2 := ih (fun m => f (m + 2 ^ k)) (fun m => hf _)
    rw [blk_succ]
    show pk k f + blk k * pk k (fun m => f (m + 2 ^ k)) < _
    nlinarith

theorem pk_add (k : ℕ) : ∀ f g : ℕ → ℕ, pk k f + pk k g = pk k (fun m => f m + g m) := by
  induction k with
  | zero => intro f g; rfl
  | succ k ih =>
    intro f g
    simp only [pk, ← ih]
    ring

theorem land_split {a b c d i : ℕ} (ha : a < 2 ^ i) (hc : c < 2 ^ i) :
    (a + 2 ^ i * b) &&& (c + 2 ^ i * d) = (a &&& c) + 2 ^ i * (b &&& d) := by
  have hac : a &&& c < 2 ^ i := Nat.and_lt_two_pow _ hc
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, add_comm a, add_comm c, add_comm (a &&& c), Nat.testBit_two_pow_mul_add _ ha,
    Nat.testBit_two_pow_mul_add _ hc, Nat.testBit_two_pow_mul_add _ hac]
  split_ifs <;> simp

theorem pk_land (k : ℕ) : ∀ f g : ℕ → ℕ, (∀ m, f m < 2 ^ w) → (∀ m, g m < 2 ^ w) →
    pk k f &&& pk k g = pk k (fun m => f m &&& g m) := by
  induction k with
  | zero => intro f g _ _; rfl
  | succ k ih =>
    intro f g hf hg
    have h1 := pk_lt k f hf
    have h2 := pk_lt k g hg
    simp only [pk]
    rw [blk_eq] at *
    rw [land_split h1 h2, ih f g hf hg, ih _ _ (fun m => hf _) (fun m => hg _)]

/-- A bit as a lane: all ones or zero. -/
def ml (β : Bool) : ℕ := if β then 2 ^ w - 1 else 0

theorem ml_lt (β : Bool) : ml β < 2 ^ w := by cases β <;> simp [ml]

/-- `K` is the mask of the family of bits `β`. -/
def IsMask (K : ℕ) (β : ℕ → Bool) : Prop := K = pk kk (fun m => ml (β m))

theorem land_ml {a : ℕ} (ha : a < 2 ^ w) (β : Bool) : a &&& ml β = if β then a else 0 := by
  cases β
  · simp [ml]
  · simp only [ml, ite_true]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow ha

theorem pk_mask {K : ℕ} {β : ℕ → Bool} (hK : IsMask K β) {f : ℕ → ℕ} (hf : ∀ m, f m < 2 ^ w) :
    pk kk f &&& K = pk kk (fun m => if β m then f m else 0) := by
  rw [hK, pk_land kk _ _ hf (fun m => ml_lt _)]
  congr 1; funext m; exact land_ml (hf m) _

theorem pk_zero (k : ℕ) : pk k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pk, ih]

theorem pk_congr (k : ℕ) : ∀ f g : ℕ → ℕ, (∀ m < 2 ^ k, f m = g m) → pk k f = pk k g := by
  induction k with
  | zero => intro f g h; exact h 0 (by norm_num)
  | succ k ih =>
    intro f g h
    simp only [pk]
    rw [ih f g (fun m hm => h m (by rw [pow_succ]; omega)),
      ih (fun m => f (m + 2 ^ k)) (fun m => g (m + 2 ^ k))
        (fun m hm => h _ (by rw [pow_succ]; omega))]

theorem ones_eq (k : ℕ) : ones k = pk k (fun _ => 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show ones k + blk k * ones k = _
    rw [ih]; rfl

theorem full_eq (k : ℕ) : full k = pk k (fun _ => ml true) := by
  induction k with
  | zero => simp [full, pk, ml, blk_eq]
  | succ k ih =>
    simp only [pk, ← ih]
    show blk (k + 1) - 1 = (blk k - 1) + blk k * (blk k - 1)
    rw [blk_succ]
    have := blk_pos k
    obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero this.ne'
    rw [hb]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    have : (b + 1) * (b + 1) = b + (b + 1) * b + 1 := by ring
    omega

theorem lo_succ (i k : ℕ) :
    lo i (k + 1) = if i = k then blk k * full k else lo i k + blk k * lo i k := by
  show Bool.rec (motive := fun _ => ℕ) (lo i k + blk k * lo i k) (blk k * full k) (Nat.beq i k) = _
  by_cases h : i = k
  · have : Nat.beq i k = true := by simpa using h
    rw [this]; simp [h]
  · have : Nat.beq i k = false := by
      rw [← Bool.not_eq_true]; exact fun h' => h (Nat.eq_of_beq_eq_true h')
    rw [this]; simp [h]

theorem lo_eq (i k : ℕ) : lo i k = pk k (fun m => ml (decide (i < k) && m.testBit i)) := by
  induction k with
  | zero => simp [lo, pk, ml]
  | succ k ih =>
    rw [lo_succ]
    simp only [pk]
    split_ifs with h
    · subst h
      rw [full_eq]
      have h1 : pk i (fun m => ml (decide (i < i + 1) && m.testBit i)) = 0 := by
        rw [← pk_zero i]
        apply pk_congr
        intro m hm
        simp [Nat.testBit_lt_two_pow hm, ml]
      rw [h1, zero_add]
      congr 1
      apply pk_congr
      intro m hm
      rw [Nat.add_comm m, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hm]
      simp
    · by_cases hik : i < k
      · rw [ih]
        congr 1
        · apply pk_congr; intro m _
          simp [hik, Nat.lt_succ_of_lt hik]
        · congr 1
          apply pk_congr; intro m _
          have : (m + 2 ^ k).testBit i = m.testBit i := by
            rw [Nat.add_comm, Nat.testBit_two_pow_add_gt hik]
          simp [hik, Nat.lt_succ_of_lt hik, this]
      · have h2 : ¬ i < k + 1 := by omega
        rw [ih]
        simp [hik, h2, pk_zero, ml]

/-- The bits of the code `c * 2 ^ kk + m`. -/
theorem bitMask_spec (c i : ℕ) : IsMask (bitMask c i) (fun m => (c * 2 ^ kk + m % 2 ^ kk).testBit i) := by
  unfold IsMask bitMask
  have key : ∀ m, m < 2 ^ kk → (c * 2 ^ kk + m % 2 ^ kk).testBit i =
      if i < kk then m.testBit i else c.testBit (i - kk) := by
    intro m hm
    rw [Nat.mod_eq_of_lt hm, mul_comm, Nat.testBit_two_pow_mul_add _ hm]
  by_cases h : i < kk
  · have hb : Nat.blt i kk = true := by simpa [Nat.blt_eq] using h
    rw [hb]
    show lo i kk = _
    rw [lo_eq]
    apply pk_congr
    intro m hm
    simp only [key m hm]
    simp [h]
  · have hb : Nat.blt i kk = false := by
      rw [← Bool.not_eq_true]; simpa [Nat.blt_eq] using h
    rw [hb]
    show Bool.rec (motive := fun _ => ℕ) 0 (full kk) (Nat.testBit c (i - kk)) = _
    have : pk kk (fun m => ml ((c * 2 ^ kk + m % 2 ^ kk).testBit i)) =
        pk kk (fun _ => ml (c.testBit (i - kk))) := by
      apply pk_congr; intro m hm; simp only [key m hm]; simp [h]
    rw [this]
    cases c.testBit (i - kk)
    · simp [ml, pk_zero]
    · exact full_eq kk

/-- Splitting a packed number into halves. -/
theorem pk_succ_mod (k : ℕ) (f : ℕ → ℕ) (hf : ∀ m, f m < 2 ^ w) : pk (k + 1) f % blk k = pk k f := by
  simp only [pk]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pk_lt k f hf)]

theorem pk_succ_div (k : ℕ) (f : ℕ → ℕ) (hf : ∀ m, f m < 2 ^ w) :
    pk (k + 1) f / blk k = pk k (fun m => f (m + 2 ^ k)) := by
  simp only [pk]
  rw [Nat.add_mul_div_left _ _ (blk_pos k), Nat.div_eq_of_lt (pk_lt k f hf), zero_add]

theorem chk_spec (k : ℕ) : ∀ (f g f' g' : ℕ → ℕ) (a : ℕ), (∀ m, f m < 2 ^ w) → (∀ m, g m < 2 ^ w) →
    (∀ m, f' m < 2 ^ w) → (∀ m, g' m < 2 ^ w) →
    chk k (pk k f) (pk k g) (pk k f') (pk k g') a = true → ∀ m < 2 ^ k,
      if a + m = m0 then dist (f m) (g m) * dist (f' m) (g' m) = D
      else dist (f m) (g m) * dist (f' m) (g' m) < D := by
  induction k with
  | zero =>
    intro f g f' g' a _ _ _ _ h m hm
    have hm0 : m = 0 := by simpa using hm
    subst hm0
    change Bool.rec (Nat.ble (Nat.succ (dist (f 0) (g 0) * dist (f' 0) (g' 0))) D)
      (Nat.beq (dist (f 0) (g 0) * dist (f' 0) (g' 0)) D) (Nat.beq a m0) = true at h
    rw [add_zero]
    by_cases ha : a = m0
    · have : Nat.beq a m0 = true := by simpa using ha
      rw [this] at h
      rw [ite_eq_left ha]
      exact Nat.eq_of_beq_eq_true h
    · have : Nat.beq a m0 = false := by
        rw [← Bool.not_eq_true]; exact fun h' => ha (Nat.eq_of_beq_eq_true h')
      rw [this] at h
      rw [ite_eq_right ha]
      exact Nat.le_of_ble_eq_true h
  | succ k ih =>
    intro f g f' g' a hf hg hf' hg' h m hm
    change Bool.rec false
      (chk k (pk (k + 1) f / blk k) (pk (k + 1) g / blk k) (pk (k + 1) f' / blk k)
        (pk (k + 1) g' / blk k) (a + 2 ^ k))
      (chk k (pk (k + 1) f % blk k) (pk (k + 1) g % blk k) (pk (k + 1) f' % blk k)
        (pk (k + 1) g' % blk k) a) = true at h
    rw [pk_succ_div k f hf, pk_succ_div k g hg, pk_succ_div k f' hf', pk_succ_div k g' hg',
      pk_succ_mod k f hf, pk_succ_mod k g hg, pk_succ_mod k f' hf', pk_succ_mod k g' hg'] at h
    have h12 : chk k (pk k f) (pk k g) (pk k f') (pk k g') a = true ∧
        chk k (pk k (fun m => f (m + 2 ^ k))) (pk k (fun m => g (m + 2 ^ k)))
          (pk k (fun m => f' (m + 2 ^ k))) (pk k (fun m => g' (m + 2 ^ k))) (a + 2 ^ k) = true := by
      revert h
      cases chk k (pk k f) (pk k g) (pk k f') (pk k g') a <;> simp
    by_cases hmk : m < 2 ^ k
    · exact ih f g f' g' a hf hg hf' hg' h12.1 m hmk
    · have := ih _ _ _ _ (a + 2 ^ k) (fun m => hf _) (fun m => hg _) (fun m => hf' _) (fun m => hg' _)
        h12.2 (m - 2 ^ k) (by rw [pow_succ] at hm; omega)
      simp only [show m - 2 ^ k + 2 ^ k = m by omega,
        show a + 2 ^ k + (m - 2 ^ k) = a + m by omega] at this
      exact this

theorem dist_eq (p n : ℕ) : dist p n = ((p : ℤ) - n).natAbs := by
  show (p - n) + (n - p) = _
  omega

end Toeplitz20
