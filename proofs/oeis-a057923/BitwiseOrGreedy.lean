module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Bounds.Basic

@[expose] public section

/-!
# Two-step growth in a bitwise-OR greedy sequence (OEIS A057923, TheoremDB P12447)

Define `a 0 = 0`, `a 1 = 2`, and `b n = a (n-1) ||| a n` for `n ≥ 1` (bitwise OR).
For `n ≥ 2`, `a n` is the least natural number for which `b n > b (n-1)`.
Robert Israel's conjecture (OEIS A057923, 13 Aug 2017): `a (n+2) > a n` for every `n`.

The proof: the least choice `a n` never shares a binary digit 1 with `a (n-1)`, because
deleting the shared digits gives a smaller number with the same OR. So
`b n = a (n-1) + a n`, and `b (n+2) > b (n+1)` reads `a (n+1) + a (n+2) > a n + a (n+1)`.
-/

namespace BitwiseOrGreedy

/-- The definition of the two sequences, word for word: `b n` is the OR of the neighbours
`a (n-1)`, `a n` (for `n ≥ 1`), and for `n ≥ 2` the term `a n` is the least natural number `x`
such that choosing `a n = x` makes `b n = a (n-1) ||| x` larger than `b (n-1)`. -/
structure IsGreedyOr (a b : ℕ → ℕ) : Prop where
  a_zero : a 0 = 0
  a_one : a 1 = 2
  b_eq : ∀ n, 1 ≤ n → b n = a (n - 1) ||| a n
  greedy : ∀ n, 2 ≤ n → IsLeast {x : ℕ | b (n - 1) < a (n - 1) ||| x} (a n)

/-- Deleting from `x` the binary digits that `u` has does not change `u ||| x`. -/
theorem or_clear (u x : ℕ) : u ||| (x ^^^ (u &&& x)) = u ||| x := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and]
  cases u.testBit i <;> cases x.testBit i <;> rfl

/-- Numbers with no common binary digit 1: their OR is their sum (no carries). -/
theorem or_eq_add_of_and_eq_zero (u x : ℕ) (h : u &&& x = 0) : u ||| x = u + x := by
  induction u using Nat.strong_induction_on generalizing x with
  | _ u ih =>
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · simp
    · have hd : u / 2 &&& x / 2 = 0 := by rw [← Nat.and_div_two, h]
      have hm : u % 2 &&& x % 2 = 0 := by
        have e := Nat.and_mod_two_pow (a := u) (b := x) (n := 1)
        rw [h] at e
        simpa using e.symm
      have key := ih (u / 2) (Nat.div_lt_self hu (by omega)) (x / 2) hd
      rw [← Nat.or_div_two] at key
      have low : (u ||| x) % 2 = u % 2 + x % 2 := by
        rw [Nat.or_mod_two]
        rcases Nat.mod_two_eq_zero_or_one u with hu2 | hu2 <;>
          rcases Nat.mod_two_eq_zero_or_one x with hx2 | hx2 <;>
          simp_all
      omega

/-- The OR splits as the sum of `u` and the digits of `x` that `u` does not have. -/
theorem or_eq_add_clear (u x : ℕ) : u ||| x = u + (x ^^^ (u &&& x)) := by
  rw [← or_clear u x]
  apply or_eq_add_of_and_eq_zero
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
  cases u.testBit i <;> cases x.testBit i <;> rfl

theorem clear_le (u x : ℕ) : x ^^^ (u &&& x) ≤ x := by
  have h : x ^^^ (u &&& x) = x &&& (x ^^^ (u &&& x)) := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases u.testBit i <;> cases x.testBit i <;> rfl
  rw [h]
  exact Nat.and_le_left

/-- A least choice has no binary digit in common with its predecessor, so OR is a sum. -/
theorem or_eq_add_of_isLeast {t u x : ℕ} (h : IsLeast {y : ℕ | t < u ||| y} x) :
    u ||| x = u + x := by
  have hmem : t < u ||| (x ^^^ (u &&& x)) := by
    rw [or_clear]
    exact h.1
  have hle : x ≤ x ^^^ (u &&& x) := h.2 hmem
  rw [or_eq_add_clear, le_antisymm (clear_le u x) hle]

/-- `b n = a (n-1) + a n` for every `n ≥ 1`. -/
theorem IsGreedyOr.b_eq_add {a b : ℕ → ℕ} (h : IsGreedyOr a b) (n : ℕ) (hn : 1 ≤ n) :
    b n = a (n - 1) + a n := by
  rw [h.b_eq n hn]
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · obtain rfl : n = 1 := by omega
    simp [h.a_zero]
  · exact or_eq_add_of_isLeast (h.greedy n h2)

/-- **Answer to the question: yes.** `a (n+2) > a n` for every `n ≥ 0`. -/
theorem two_step_growth {a b : ℕ → ℕ} (h : IsGreedyOr a b) (n : ℕ) : a (n + 2) > a n := by
  have hlt : b (n + 1) < a (n + 1) ||| a (n + 2) := (h.greedy (n + 2) (by omega)).1
  have h2 : b (n + 2) = a (n + 1) ||| a (n + 2) := h.b_eq (n + 2) (by omega)
  have s1 : b (n + 1) = a n + a (n + 1) := h.b_eq_add (n + 1) (by omega)
  have s2 : b (n + 2) = a (n + 1) + a (n + 2) := h.b_eq_add (n + 2) (by omega)
  omega

/-! ### The sequence exists and is unique, so the statement is not empty -/

theorem step_exists (t u : ℕ) : ∃ x, t < u ||| x :=
  ⟨t + 1, lt_of_lt_of_le (Nat.lt_succ_self t) Nat.right_le_or⟩

/-- The least `x` with `t < u ||| x`. -/
def step (t u : ℕ) : ℕ := Nat.find (step_exists t u)

theorem step_isLeast (t u : ℕ) : IsLeast {x : ℕ | t < u ||| x} (step t u) :=
  ⟨Nat.find_spec (step_exists t u), fun _ hy => Nat.find_min' (step_exists t u) hy⟩

/-- The pair `(a n, a (n+1))`. -/
def pair : ℕ → ℕ × ℕ
  | 0 => (0, 2)
  | n + 1 => ((pair n).2, step ((pair n).1 ||| (pair n).2) (pair n).2)

def A (n : ℕ) : ℕ := (pair n).1

def B (n : ℕ) : ℕ := A (n - 1) ||| A n

theorem A_succ (n : ℕ) : A (n + 1) = (pair n).2 := rfl

theorem isGreedyOr_A_B : IsGreedyOr A B where
  a_zero := rfl
  a_one := rfl
  b_eq _ _ := rfl
  greedy n hn := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact step_isLeast (A m ||| A (m + 1)) (A (m + 1))

theorem unique {a b a' b' : ℕ → ℕ} (h : IsGreedyOr a b) (h' : IsGreedyOr a' b') : a = a' := by
  have key : ∀ n, a n = a' n ∧ a (n + 1) = a' (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨h.a_zero.trans h'.a_zero.symm, h.a_one.trans h'.a_one.symm⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have l := h.greedy (n + 2) (by omega)
      have l' := h'.greedy (n + 2) (by omega)
      have e : b (n + 1) = b' (n + 1) := by
        rw [h.b_eq (n + 1) (by omega), h'.b_eq (n + 1) (by omega)]
        simp [ih.1, ih.2]
      simp only [Nat.add_succ_sub_one, e, ih.2] at l l'
      exact l.unique l'
  exact funext fun n => (key n).1

/-- Everything in one statement: the sequence exists, is unique, and grows over two steps. -/
theorem main :
    ∃! a : ℕ → ℕ, (∃ b : ℕ → ℕ, IsGreedyOr a b) ∧ ∀ n, a (n + 2) > a n :=
  ⟨A, ⟨⟨B, isGreedyOr_A_B⟩, two_step_growth isGreedyOr_A_B⟩,
    fun _ h => h.1.elim fun _ hb => unique hb isGreedyOr_A_B⟩

/-- The same result with everything unfolded, using no definition of this file. -/
theorem unfolded :
    (∃ a : ℕ → ℕ, a 0 = 0 ∧ a 1 = 2 ∧
      ∀ n, IsLeast {x : ℕ | a n ||| a (n + 1) < a (n + 1) ||| x} (a (n + 2))) ∧
    ∀ a : ℕ → ℕ, a 0 = 0 → a 1 = 2 →
      (∀ n, IsLeast {x : ℕ | a n ||| a (n + 1) < a (n + 1) ||| x} (a (n + 2))) →
      ∀ n, a n < a (n + 2) := by
  refine ⟨⟨A, rfl, rfl, fun n => step_isLeast (A n ||| A (n + 1)) (A (n + 1))⟩, ?_⟩
  intro a h0 h1 hg
  refine two_step_growth (b := fun n => a (n - 1) ||| a n) ⟨h0, h1, fun _ _ => rfl, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact hg m

end BitwiseOrGreedy
