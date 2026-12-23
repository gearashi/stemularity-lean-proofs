module

public import Circulant101.Search
public import Mathlib

@[expose] public section

/-!
# What the search functions prove
-/

open Finset

namespace Circulant101

theorem force_eq (n : ℕ) (k : ℕ → Bool) : force n k = k n := by cases n <;> rfl

theorem prodLimbs_eq (W : ℕ) :
    prodLimbs W = ((List.range 50).map fun i => W >>> (32 * i) % 2 ^ 32).prod := by
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil]
  rfl

/-- Reading a digit of a number given by its base-`B` digits. -/
theorem digit {B : ℕ} (hB : 0 < B) : ∀ (n : ℕ) (w : ℕ → ℕ), (∀ i, w i < B) → ∀ j < n,
    (∑ i ∈ range n, w i * B ^ i) / B ^ j % B = w j := by
  intro n
  induction n with
  | zero => intro w _ j hj; omega
  | succ n ih =>
    intro w hw j hj
    have h1 : ∑ i ∈ range (n + 1), w i * B ^ i =
        w 0 + B * ∑ i ∈ range n, w (i + 1) * B ^ i := by
      rw [sum_range_succ', mul_sum, add_comm, pow_zero, mul_one]
      congr 1
      exact sum_congr rfl fun i _ => by rw [pow_succ]; ring
    rw [h1]
    cases j with
    | zero => rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hw 0)]
    | succ j =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt (hw 0), zero_add]
      exact ih (fun i => w (i + 1)) (fun i => hw _) j (by omega)

theorem list_prod_range_nat (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).prod = ∏ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih, prod_range_succ]; simp

theorem prodLimbs_sum (w : ℕ → ℕ) (hw : ∀ i, w i < 2 ^ 32) :
    prodLimbs (∑ i ∈ range 50, w i * (2 ^ 32) ^ i) = ∏ i ∈ range 50, w i := by
  rw [prodLimbs_eq, list_prod_range_nat]
  refine prod_congr rfl fun i hi => ?_
  rw [Nat.shiftRight_eq_div_pow, pow_mul]
  exact digit (by norm_num) 50 w hw i (mem_range.1 hi)

attribute [local irreducible] prodLimbs bound exceptional

/-- The outcome of one test. -/
def Good (a b c' d W : ℕ) : Prop := prodLimbs W < bound ∨ exceptional a b c' d = true

theorem loopD_sound {a b c' W : ℕ} {l : List (ℕ × ℕ)} (h : loopD a b c' W l = true) :
    ∀ p ∈ l, Good a b c' p.1 (W + p.2) := by
  induction l with
  | nil => simp
  | cons q l ih =>
    have h1 : loopD a b c' W (q :: l) = Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (loopD a b c' W l)
      (exceptional a b c' q.1)) (loopD a b c' W l)
      (Nat.ble (Nat.succ (prodLimbs (Nat.add W q.2))) bound) := rfl
    rw [h1] at h
    have h2 : Good a b c' q.1 (W + q.2) ∧ loopD a b c' W l = true := by
      change Good a b c' q.1 (Nat.add W q.2) ∧ _
      cases hb : Nat.ble (Nat.succ (prodLimbs (Nat.add W q.2))) bound with
      | false =>
        rw [hb] at h
        cases he : exceptional a b c' q.1 with
        | false => rw [he] at h; exact absurd h (by simp)
        | true => rw [he] at h; exact ⟨Or.inr he, h⟩
      | true =>
        rw [hb] at h
        exact ⟨Or.inl (Nat.le_of_ble_eq_true hb), h⟩
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h2.1
    · exact ih h2.2 p hp

theorem and_of_rec {x y : Bool} (h : (Bool.rec false y x : Bool) = true) : y = true ∧ x = true := by
  cases x
  · exact absurd h (by simp)
  · exact ⟨h, rfl⟩

theorem loopC_sound {a b W : ℕ} {l : List (ℕ × ℕ)} (h : loopC a b W l = true) :
    ∀ p q, List.Sublist [p, q] l → Good a b p.1 q.1 (W + p.2 + q.2) := by
  induction l with
  | nil => intro p q hs; simp at hs
  | cons r l ih =>
    have h1 : loopC a b W (r :: l) = Bool.rec false (loopC a b W l)
      (force (Nat.add W r.2) fun X => loopD a b r.1 X l) := rfl
    rw [h1, force_eq] at h
    obtain ⟨h2, h3⟩ := and_of_rec h
    intro p q hs
    rcases List.cons_sublist_cons'.1 hs with hs' | ⟨rfl, hs'⟩
    · exact ih h2 p q hs'
    · exact loopD_sound h3 q (List.singleton_sublist.1 hs')

theorem loopB_sound {a W : ℕ} {l : List (ℕ × ℕ)} (h : loopB a W l = true) :
    ∀ p q s, List.Sublist [p, q, s] l → Good a p.1 q.1 s.1 (W + p.2 + q.2 + s.2) := by
  induction l with
  | nil => intro p q s hs; simp at hs
  | cons r l ih =>
    have h1 : loopB a W (r :: l) = Bool.rec false (loopB a W l)
      (force (Nat.add W r.2) fun X => loopC a r.1 X l) := rfl
    rw [h1, force_eq] at h
    obtain ⟨h2, h3⟩ := and_of_rec h
    intro p q s hs
    rcases List.cons_sublist_cons'.1 hs with hs' | ⟨rfl, hs'⟩
    · exact ih h2 p q s hs'
    · exact loopC_sound h3 q s hs'

/-- The packed vector of `a`. -/
def vec (a : ℕ) : ℕ := vecTable.getD a 0

/-- The statement checked for each `a`. -/
def Chunk (a : ℕ) : Prop :=
  loopB a (Nat.add (vec 1) (vec a)) (pairs.drop (a - 1)) = true

theorem pairs_eq : pairs = (List.range' 2 49).map fun a => (a, vec a) := by decide +kernel

/-- The digits of `vec a`. -/
theorem vec_eq : ∀ a ∈ List.range 51, vec a =
    ((List.range 50).map fun i => uTable.getD (a * (i + 1) % 101) 0 * (2 ^ 32) ^ i).sum := by
  decide +kernel

theorem uTable_lt : ∀ m ∈ List.range 101, uTable.getD m 0 < 2 ^ 23 := by decide +kernel

attribute [local irreducible] vecTable uTable pairs vec

theorem list_sum_range_nat (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem sublist_tail (f : ℕ → ℕ × ℕ) {a b c' d : ℕ} : ∀ (n s : ℕ),
    List.Sublist [a, b, c', d] (List.range' s n) →
      s ≤ a ∧ List.Sublist [f b, f c', f d] (((List.range' s n).map f).drop (a + 1 - s)) := by
  intro n
  induction n with
  | zero => intro s h; simp at h
  | succ n ih =>
    intro s h
    rw [List.range'_succ] at h ⊢
    rcases List.cons_sublist_cons'.1 h with h | ⟨rfl, h⟩
    · obtain ⟨h1, h2⟩ := ih (s + 1) h
      refine ⟨by omega, ?_⟩
      rw [List.map_cons, show a + 1 - s = (a + 1 - (s + 1)) + 1 by omega, List.drop_succ_cons]
      exact h2
    · refine ⟨le_rfl, ?_⟩
      rw [show a + 1 - a = 1 by omega, List.map_cons, List.drop_one, List.tail_cons]
      exact h.map f

/-- All chunks together: every `{1, a, b, c, d}` is below the bound or exceptional. -/
theorem search_sound (hall : ∀ a, 2 ≤ a → a ≤ 48 → Chunk a) {a b c' d : ℕ}
    (h : List.Sublist [a, b, c', d] (List.range' 2 49)) :
    Good a b c' d (vec 1 + vec a + vec b + vec c' + vec d) := by
  have h1 := sublist_tail (fun a => (a, vec a)) 49 2 h
  rw [← pairs_eq] at h1
  have ha : a ≤ 48 := by
    by_contra hcon
    have h2 := h1.2.length_le
    rw [List.length_drop, pairs_eq, List.length_map, List.length_range'] at h2
    simp only [List.length_cons, List.length_nil] at h2
    omega
  have h3 := hall a h1.1 ha
  unfold Chunk at h3
  rw [show a - 1 = a + 1 - 2 by omega] at h3
  exact loopB_sound h3 _ _ _ h1.2

end Circulant101
