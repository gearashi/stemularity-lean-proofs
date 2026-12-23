/-
Counting the ones of a very long binary number by repeated pairwise addition,
in a form that the Lean kernel evaluates quickly with its built-in big-number
arithmetic, together with a proof that the result is the number of ones.
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace HamEight

/-- The mask `Σ_{j<n} (2^w - 1) * 2^(2wj)`: blocks of `w` ones and `w` zeros. -/
def geo (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 ^ (2 * w) * geo w n + (2 ^ w - 1)

theorem geo_mul (w n : ℕ) : geo w n * (2 ^ w + 1) + 1 = 2 ^ (2 * w * n) := by
  induction n with
  | zero => simp [geo]
  | succ n ih =>
    obtain ⟨a, ha⟩ : ∃ a, 2 ^ w = a + 1 := ⟨2 ^ w - 1, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
    have h1 : 2 ^ (2 * w * (n + 1)) = 2 ^ (2 * w) * 2 ^ (2 * w * n) := by
      rw [← pow_add]; congr 1; ring
    have h2 : 2 ^ (2 * w) = (a + 1) * (a + 1) := by rw [two_mul, pow_add, ha]
    rw [h1, ← ih, geo, h2, ha, Nat.add_sub_cancel]
    ring

theorem geo_eq_div (w n : ℕ) : (2 ^ (2 * w * n) - 1) / (2 ^ w + 1) = geo w n := by
  rw [← geo_mul, Nat.add_sub_cancel]
  exact Nat.mul_div_cancel _ (by positivity)

theorem testBit_geo {w : ℕ} (hw : 0 < w) (n m : ℕ) :
    (geo w n).testBit m = decide (m < 2 * w * n ∧ m % (2 * w) < w) := by
  induction n generalizing m with
  | zero => simp [geo]
  | succ n ih =>
    have hr : 2 ^ w - 1 < 2 ^ (2 * w) :=
      lt_of_lt_of_le (Nat.sub_lt (by positivity) one_pos) (Nat.pow_le_pow_right two_pos (by omega))
    rw [geo, Nat.testBit_two_pow_mul_add _ hr]
    have h3 : 2 * w * (n + 1) = 2 * w * n + 2 * w := by ring
    split_ifs with h
    · rw [Nat.testBit_two_pow_sub_one, Nat.mod_eq_of_lt h, h3]
      congr 1
      exact propext ⟨fun h' => ⟨by omega, h'⟩, fun h' => h'.2⟩
    · push Not at h
      rw [ih, h3, ← Nat.mod_eq_sub_mod h]
      congr 1
      exact propext ⟨fun h' => ⟨by omega, h'.2⟩, fun h' => ⟨by omega, h'.2⟩⟩

/-- One round of pairwise addition. -/
def fold (w n x : ℕ) : ℕ := (x &&& geo w n) + ((x >>> w) &&& geo w n)

/-- Sum of the first `n` digits of `x` in base `2^w`. -/
def ds (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => x % 2 ^ w + ds w n (x / 2 ^ w)

theorem and_geo_succ (w n x : ℕ) :
    x &&& geo w (n + 1) = 2 ^ (2 * w) * ((x / 2 ^ (2 * w)) &&& geo w n) + x % 2 ^ w := by
  have hr : 2 ^ w - 1 < 2 ^ (2 * w) :=
    lt_of_lt_of_le (Nat.sub_lt (by positivity) one_pos) (Nat.pow_le_pow_right two_pos (by omega))
  have hx : x % 2 ^ w < 2 ^ (2 * w) :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right two_pos (by omega))
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, geo, Nat.testBit_two_pow_mul_add _ hr, Nat.testBit_two_pow_mul_add _ hx]
  split_ifs with h
  · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Bool.and_comm]
  · rw [Nat.testBit_and, Nat.testBit_div_two_pow, Nat.sub_add_cancel (not_lt.mp h)]

theorem fold_succ (w n x : ℕ) :
    fold w (n + 1) x =
      2 ^ (2 * w) * fold w n (x / 2 ^ (2 * w)) + (x % 2 ^ w + x / 2 ^ w % 2 ^ w) := by
  have h : x / 2 ^ w / 2 ^ (2 * w) = x / 2 ^ (2 * w) / 2 ^ w := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  rw [fold, fold, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, and_geo_succ, and_geo_succ, h]
  ring

theorem ds_fold {w : ℕ} (hw : 0 < w) (n x : ℕ) : ds (2 * w) n (fold w n x) = ds w (2 * n) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have hb : x % 2 ^ w + x / 2 ^ w % 2 ^ w < 2 ^ (2 * w) := by
      have h1 : x % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
      have h2 : x / 2 ^ w % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
      have h3 : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [two_mul, pow_add]
      have h4 : 2 ≤ 2 ^ w := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ w := Nat.pow_le_pow_right two_pos hw
      rw [h3]
      nlinarith
    have h5 : x / 2 ^ w / 2 ^ w = x / 2 ^ (2 * w) := by
      rw [Nat.div_div_eq_div_mul, ← pow_add, two_mul]
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, ds, ds, ds, fold_succ, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hb, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hb, add_zero, ih, h5,
      add_assoc]

/-- The mask of round `i` for numbers with `2^b` bits, written as one division. -/
def M (b i : ℕ) : ℕ :=
  Nat.div (Nat.sub (Nat.pow 2 (Nat.pow 2 b)) 1) (Nat.add (Nat.pow 2 (Nat.pow 2 i)) 1)

theorem M_eq {b i : ℕ} (h : i < b) : M b i = geo (2 ^ i) (2 ^ (b - 1 - i)) := by
  have h1 : 2 * 2 ^ i * 2 ^ (b - 1 - i) = 2 ^ b := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  rw [← geo_eq_div, h1]
  rfl

/-- `M b i` marks the positions below `2^b` whose `i`-th binary digit is `0`. -/
theorem testBit_M {b i : ℕ} (h : i < b) (m : ℕ) (hm : m < 2 ^ b) :
    (M b i).testBit m = !m.testBit i := by
  have h1 : 2 * 2 ^ i * 2 ^ (b - 1 - i) = 2 ^ b := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  rw [M_eq h, testBit_geo (by positivity), h1, Nat.testBit_eq_decide_div_mod_eq]
  have h2 : m % (2 * 2 ^ i) = 2 ^ i * (m / 2 ^ i % 2) + m % 2 ^ i := by
    rw [mul_comm 2, Nat.mod_mul]; ring
  have h3 : m % 2 ^ i < 2 ^ i := Nat.mod_lt _ (by positivity)
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ i) with h4 | h4 <;> simp [h2, h4, h3, hm]

/-- Round `i` of pairwise addition. -/
def fold1 (b i x : ℕ) : ℕ :=
  Nat.add (Nat.land x (M b i)) (Nat.land (Nat.shiftRight x (Nat.pow 2 i)) (M b i))

/-- Rounds `0, …, k-1`. -/
def rounds (b x : ℕ) : ℕ → ℕ := Nat.rec x (fun i y => fold1 b i y)

theorem ds_rounds (b x k : ℕ) (hk : k ≤ b) :
    ds (2 ^ k) (2 ^ (b - k)) (rounds b x k) = ds 1 (2 ^ b) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : rounds b x (k + 1) = fold (2 ^ k) (2 ^ (b - (k + 1))) (rounds b x k) := by
      change fold1 b k (rounds b x k) = _
      have h2 : b - 1 - k = b - (k + 1) := by omega
      rw [fold, ← h2, ← M_eq (by omega)]
      rfl
    rw [h1, pow_succ', ds_fold (by positivity), ← pow_succ', show b - (k + 1) + 1 = b - k by omega,
      ih (by omega)]

/-- Number of ones among the lowest `2^b` binary digits of `x`. -/
def pop (b x : ℕ) : ℕ := Nat.mod (rounds b x b) (Nat.pow 2 (Nat.pow 2 b))

theorem ds_one (n x : ℕ) : ds 1 n x = ((Finset.range n).filter fun m => x.testBit m = true).card := by
  rw [Finset.card_filter]
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ', ds, ih, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [Nat.testBit_div_two_pow]
    · rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

theorem pop_eq (b x : ℕ) :
    pop b x = ((Finset.range (2 ^ b)).filter fun m => x.testBit m = true).card := by
  have h := ds_rounds b x b le_rfl
  rw [Nat.sub_self, pow_zero, ds_one] at h
  rw [← h]
  change _ = rounds b x b % 2 ^ 2 ^ b + 0
  rfl

end HamEight
