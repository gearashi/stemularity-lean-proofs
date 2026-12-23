module

public import Mathlib

@[expose] public section

/-! Packed arithmetic over GF(2).  A natural number stores a matrix with 24 columns:
the entry in row `i`, column `j` is the binary digit number `24 * i + j`.  Vectors are rows and
matrices act on the right.  All functions used by the checks are built from the operations on
natural numbers that the Lean kernel carries out directly. -/

set_option Elab.async false

namespace Derangement875

/-- evaluate `n` to a numeral before it is passed on -/
def force {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n

@[simp] theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by
  cases n <;> rfl

def term (K M N j : ℕ) : ℕ :=
  Nat.mul (Nat.land (Nat.shiftRight M j) K)
    (Nat.mod (Nat.shiftRight N (Nat.mul 24 j)) 16777216)

def mulRaw (K M N : ℕ) : ℕ :=
  Nat.xor (term K M N 0) <| Nat.xor (term K M N 1) <| Nat.xor (term K M N 2) <|
  Nat.xor (term K M N 3) <| Nat.xor (term K M N 4) <| Nat.xor (term K M N 5) <|
  Nat.xor (term K M N 6) <| Nat.xor (term K M N 7) <| Nat.xor (term K M N 8) <|
  Nat.xor (term K M N 9) <| Nat.xor (term K M N 10) <| Nat.xor (term K M N 11) <|
  Nat.xor (term K M N 12) <| Nat.xor (term K M N 13) <| Nat.xor (term K M N 14) <|
  Nat.xor (term K M N 15) <| Nat.xor (term K M N 16) <| Nat.xor (term K M N 17) <|
  Nat.xor (term K M N 18) <| Nat.xor (term K M N 19) <| Nat.xor (term K M N 20) <|
  Nat.xor (term K M N 21) <| Nat.xor (term K M N 22) (term K M N 23)

/-- product of an `R x 24` matrix `M` and a `24 x 24` matrix `N`; `K` is the mask for `R` rows -/
def mulK (K M N : ℕ) : ℕ :=
  force K fun K => force M fun M => force N fun N => mulRaw K M N

/-- the mask with digit 1 at the places `0, 24, 48, ...` (`R` of them) -/
def maskOf (R : ℕ) : ℕ :=
  Nat.div (Nat.sub (Nat.pow 2 (Nat.mul 24 R)) 1) 16777215

/-- product of two `24 x 24` matrices -/
def mul24 (M N : ℕ) : ℕ := mulK (maskOf 24) M N

/-- vector times matrix -/
def vm (w N : ℕ) : ℕ := mulK 1 w N

/-- row `i` as a number below `2 ^ 24` -/
def row (M i : ℕ) : ℕ := Nat.mod (Nat.shiftRight M (Nat.mul 24 i)) 16777216

/-- parity of the number of ones among the first 24 digits -/
def parAux1 (n : ℕ) : ℕ := Nat.xor n (Nat.shiftRight n 12)
def parAux2 (n : ℕ) : ℕ := Nat.xor n (Nat.shiftRight n 6)
def parAux3 (n : ℕ) : ℕ := Nat.xor n (Nat.shiftRight n 3)
def parAux4 (n : ℕ) : ℕ := Nat.land (Nat.xor n (Nat.xor (Nat.shiftRight n 1) (Nat.shiftRight n 2))) 1
def par (n : ℕ) : ℕ :=
  force n fun n => force (parAux1 n) fun n => force (parAux2 n) fun n => force (parAux3 n) parAux4

/-! ### Meaning -/

def bit (b : Bool) : ZMod 2 := if b then 1 else 0

@[simp] theorem bit_xor (a b : Bool) : bit (a ^^ b) = bit a + bit b := by
  cases a <;> cases b <;> decide
@[simp] theorem bit_and (a b : Bool) : bit (a && b) = bit a * bit b := by
  cases a <;> cases b <;> decide
@[simp] theorem bit_true : bit true = 1 := rfl
@[simp] theorem bit_false : bit false = 0 := rfl
theorem bit_inj {a b : Bool} (h : bit a = bit b) : a = b := by
  revert h; cases a <;> cases b <;> decide

abbrev Mat24 := Matrix (Fin 24) (Fin 24) (ZMod 2)
abbrev Vec24 := Fin 24 → ZMod 2

/-- row `i` of the packed matrix `M` as a vector -/
def rowV (M i : ℕ) : Vec24 := fun j => bit (M.testBit (24 * i + j))
def toVec (n : ℕ) : Vec24 := fun j => bit (n.testBit j)
def toMat (n : ℕ) : Mat24 := fun i j => bit (n.testBit (24 * (i : ℕ) + j))

theorem toMat_row (M : ℕ) (i : Fin 24) : toMat M i = rowV M i := rfl

theorem testBit_row (M i k : ℕ) (hk : k < 24) : (row M i).testBit k = M.testBit (24 * i + k) := by
  have : row M i = (M >>> (24 * i)) % 2 ^ 24 := rfl
  rw [this, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [hk]

theorem row_lt (M i : ℕ) : row M i < 2 ^ 24 := Nat.mod_lt _ (by norm_num)

theorem toVec_row (M i : ℕ) : toVec (row M i) = rowV M i := by
  funext j; simp [toVec, rowV, testBit_row M i j j.2]

theorem rowV_zero (M : ℕ) : rowV M 0 = toVec M := by
  funext j; simp [toVec, rowV]

theorem toVec_inj {a b : ℕ} (ha : a < 2 ^ 24) (hb : b < 2 ^ 24) (h : toVec a = toVec b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 24
  · exact bit_inj (congrFun h ⟨i, hi⟩)
  · have h2 : (2 : ℕ) ^ 24 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha h2), Nat.testBit_lt_two_pow (lt_of_lt_of_le hb h2)]

theorem testBit_one' (j : ℕ) : Nat.testBit 1 j = decide (j = 0) := by
  rcases j with _ | j
  · rfl
  · rw [Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))]; simp

theorem maskOf_succ (R : ℕ) : maskOf (R + 1) = 1 + 2 ^ 24 * maskOf R := by
  have key : ∀ R, 16777215 * maskOf R + 1 = 2 ^ (24 * R) := by
    intro R
    have hd : (16777215 : ℕ) ∣ 2 ^ (24 * R) - 1 := by
      have := Nat.sub_dvd_pow_sub_pow (2 ^ 24) 1 R
      rw [one_pow, ← pow_mul] at this
      exact (by norm_num : (16777215 : ℕ) = 2 ^ 24 - 1) ▸ this
    have h1 : 16777215 * maskOf R = 2 ^ (24 * R) - 1 := Nat.mul_div_cancel' hd
    have h2 : 0 < 2 ^ (24 * R) := by positivity
    omega
  have h1 := key R
  have h2 := key (R + 1)
  have h3 : 2 ^ (24 * (R + 1)) = 2 ^ 24 * 2 ^ (24 * R) := by rw [← pow_add]; ring_nf
  rw [h3, ← h1] at h2
  norm_num at h2 ⊢
  omega

theorem maskOf_zero : maskOf 0 = 0 := by decide

theorem testBit_maskOf (R i k : ℕ) (hk : k < 24) :
    (maskOf R).testBit (24 * i + k) = (decide (k = 0) && decide (i < R)) := by
  induction R generalizing i with
  | zero => simp [maskOf_zero]
  | succ R ih =>
    rw [maskOf_succ, add_comm, Nat.testBit_two_pow_mul_add _ (by norm_num)]
    rcases i with _ | i
    · simp [hk, testBit_one']
    · have h1 : ¬ (24 * (i + 1) + k < 24) := by omega
      have h2 : 24 * (i + 1) + k - 24 = 24 * i + k := by omega
      rw [ite_eq_right h1, h2, ih]; simp

/-- multiplying a number with digits only at the places `24 i` by a row -/
theorem testBit_mul_row (r : ℕ) (hr : r < 2 ^ 24) :
    ∀ (i c k : ℕ), k < 24 → (∀ i' k', k' < 24 → c.testBit (24 * i' + k') = true → k' = 0) →
      (c * r).testBit (24 * i + k) = (c.testBit (24 * i) && r.testBit k) := by
  intro i
  induction i with
  | zero =>
    intro c k hk hc
    have h0 : c % 2 ^ 24 = if c.testBit 0 then 1 else 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_mod_two_pow]
      by_cases hj : j < 24
      · have := hc 0 j hj
        rw [mul_zero, zero_add] at this
        by_cases hj0 : j = 0
        · subst hj0; by_cases h : c.testBit 0 <;> simp [h]
        · have h3 : c.testBit j = false := by
            by_contra hne; exact hj0 (this (by simpa using hne))
          rw [h3]; split <;> simp [testBit_one', hj0]
      · have hj0 : j ≠ 0 := by omega
        split <;> simp [hj, testBit_one', hj0]
    have h1 : (c * r).testBit k = ((c * r) % 2 ^ 24).testBit k := by
      rw [Nat.testBit_mod_two_pow]; simp [hk]
    rw [mul_zero, zero_add, h1, Nat.mul_mod, h0, Nat.mod_eq_of_lt hr]
    by_cases h : c.testBit 0
    · rw [ite_eq_left h, one_mul, Nat.mod_eq_of_lt hr, h, Bool.true_and]
    · rw [ite_eq_right h, zero_mul]; simp [h]
  | succ i ih =>
    intro c k hk hc
    have hsplit : c * r = 2 ^ 24 * (c / 2 ^ 24 * r) + (c % 2 ^ 24) * r := by
      conv_lhs => rw [← Nat.div_add_mod c (2 ^ 24)]
      ring
    have h0 : c % 2 ^ 24 ≤ 1 := by
      by_contra hgt
      have hgt : 2 ≤ c % 2 ^ 24 := by omega
      obtain ⟨j, hj1, hj2⟩ : ∃ j, 1 ≤ j ∧ (c % 2 ^ 24).testBit j = true := by
        refine ⟨Nat.log2 (c % 2 ^ 24), ?_, Nat.testBit_log2 (by omega)⟩
        exact (Nat.le_log2 (by omega)).2 (by simpa using hgt)
      rw [Nat.testBit_mod_two_pow] at hj2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hj2
      have := hc 0 j hj2.1 (by simpa using hj2.2)
      omega
    have h1 : (c % 2 ^ 24) * r < 2 ^ 24 := by
      calc (c % 2 ^ 24) * r ≤ 1 * r := Nat.mul_le_mul_right _ h0
        _ < 2 ^ 24 := by rw [one_mul]; exact hr
    have hdiv : ∀ m, (c / 2 ^ 24).testBit m = c.testBit (24 + m) := by
      intro m; rw [Nat.testBit_div_two_pow, add_comm]
    rw [hsplit, Nat.testBit_two_pow_mul_add _ h1, ite_eq_right (by omega),
      show 24 * (i + 1) + k - 24 = 24 * i + k by omega, ih _ _ hk, hdiv,
      show 24 + 24 * i = 24 * (i + 1) by ring]
    intro i' k' hk' h
    rw [hdiv, show 24 + (24 * i' + k') = 24 * (i' + 1) + k' by ring] at h
    exact hc _ _ hk' h

theorem testBit_term (R M N j i k : ℕ) (_hj : j < 24) (hi : i < R) (hk : k < 24) :
    (term (maskOf R) M N j).testBit (24 * i + k) =
      (M.testBit (24 * i + j) && N.testBit (24 * j + k)) := by
  have hdef : term (maskOf R) M N j = ((M >>> j) &&& maskOf R) * row N j := rfl
  rw [hdef, testBit_mul_row _ (row_lt N j) i _ k hk, testBit_row N j k hk]
  · have := testBit_maskOf R i 0 (by norm_num)
    rw [add_zero] at this
    simp [Nat.testBit_and, Nat.testBit_shiftRight, this, hi, add_comm j]
  · intro i' k' hk' h
    rw [Nat.testBit_and, testBit_maskOf R i' k' hk'] at h
    simp at h
    exact h.2.1

theorem rowV_mulK (R M N i : ℕ) (hi : i < R) :
    rowV (mulK (maskOf R) M N) i = Matrix.vecMul (rowV M i) (toMat N) := by
  funext k
  have hx : ∀ a b : ℕ, Nat.xor a b = a ^^^ b := fun _ _ => rfl
  simp only [rowV, mulK, force_eq, mulRaw, hx, Nat.testBit_xor, bit_xor, Matrix.vecMul,
    dotProduct, toMat]
  simp only [Fin.sum_univ_succ, Finset.univ_unique, Finset.sum_singleton]
  simp (disch := first | exact k.2 | exact hi | norm_num) only [testBit_term, bit_and]
  simp

theorem toMat_mul24 (M N : ℕ) : toMat (mul24 M N) = toMat M * toMat N := by
  funext i
  rw [toMat_row, mul24, rowV_mulK 24 M N i i.2, Matrix.mul_apply_eq_vecMul]
  rfl

theorem maskOf_one : maskOf 1 = 1 := by rw [maskOf_succ, maskOf_zero]; norm_num

theorem toVec_vm (w N : ℕ) : toVec (vm w N) = Matrix.vecMul (toVec w) (toMat N) := by
  rw [← rowV_zero, ← rowV_zero, ← rowV_mulK 1 w N 0 one_pos, maskOf_one]; rfl

theorem toVec_xor (a b : ℕ) : toVec (a ^^^ b) = toVec a + toVec b := by
  funext j; simp [toVec, Nat.testBit_xor]

theorem par_spec (a b : ℕ) :
    bit ((par (Nat.land a b)).testBit 0) = dotProduct (toVec a) (toVec b) := by
  have hx : ∀ a b : ℕ, Nat.xor a b = a ^^^ b := fun _ _ => rfl
  have hl : ∀ a b : ℕ, Nat.land a b = a &&& b := fun _ _ => rfl
  have hs : ∀ a b : ℕ, Nat.shiftRight a b = a >>> b := fun _ _ => rfl
  simp only [par, force_eq, parAux1, parAux2, parAux3, parAux4, hx, hl, hs, dotProduct, toVec]
  simp only [Fin.sum_univ_succ, Finset.univ_unique, Finset.sum_singleton]
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, testBit_one', bit_and,
    bit_xor]
  simp [-Nat.testBit_zero]
  ring

theorem par_le (n : ℕ) : par n = (if (par n).testBit 0 then 1 else 0) := by
  have h : par n = (Nat.xor (parAux3 (parAux2 (parAux1 n)))
      (Nat.xor (Nat.shiftRight (parAux3 (parAux2 (parAux1 n))) 1)
        (Nat.shiftRight (parAux3 (parAux2 (parAux1 n))) 2))) % 2 := by
    simp only [par, force_eq, parAux4]
    exact Nat.and_one_is_mod _
  rcases Nat.mod_two_eq_zero_or_one (Nat.xor (parAux3 (parAux2 (parAux1 n)))
      (Nat.xor (Nat.shiftRight (parAux3 (parAux2 (parAux1 n))) 1)
        (Nat.shiftRight (parAux3 (parAux2 (parAux1 n))) 2))) with h' | h' <;>
  rw [h, h'] <;> rfl

end Derangement875
