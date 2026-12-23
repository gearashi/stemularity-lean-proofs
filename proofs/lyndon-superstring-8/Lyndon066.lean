module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic

@[expose] public section

/-!
# Shortest superstring of the binary Lyndon words of length 8 (TheoremDB P2600)

The shortest binary word that contains every binary Lyndon word of length 8 as a contiguous factor
has length 94.

* Lower bound: put the 30 words in order of their positions in a common superstring. Two
  neighbours `u`, `v` at distance `d < 8` overlap in `8 - d` letters, and weights `a`, `b` with
  `overlap u v ≤ a u + b v` and total 146 show that the length is at least `30 * 8 - 146 = 94`.
* Upper bound: an explicit word with 94 letters.
-/

namespace Lyndon066

/-- A binary word is a Lyndon word if it is nonempty and strictly smaller, in the lexicographic
order with `false < true`, than each of its nontrivial cyclic rotations. -/
def IsLyndon (w : List Bool) : Prop :=
  w ≠ [] ∧ ∀ k < w.length, 0 < k → w < w.rotate k

instance (w : List Bool) : Decidable (IsLyndon w) := by
  unfold IsLyndon; infer_instance

/-- A factor of `s` with `n` letters can be read off at some position `p`. -/
lemma exists_position {α : Type*} {n : ℕ} {w s : List α} (hw : w.length = n) (h : w <:+: s) :
    ∃ p, p + n ≤ s.length ∧ (s.drop p).take n = w := by
  obtain ⟨l, r, rfl⟩ := h
  refine ⟨l.length, by simp [hw], ?_⟩
  rw [List.append_assoc, List.drop_left, ← hw, List.take_left]

/-- **Lower bound from weights.** Let `W i` be words with `n` letters. Suppose that whenever a
suffix of `W i` that starts at place `d < n` is a prefix of `W j` with `i ≠ j`, the overlap
`n - d` is at most `a i + b j`. Then every word that contains all `W i` as factors has at least
`n * (number of words) - ∑ (a i + b i)` letters. -/
theorem length_lower_bound {α ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (W : ι → List α) (hW : ∀ i, (W i).length = n) (a b : ι → ℕ)
    (hab : ∀ i j, i ≠ j → ∀ d < n, (W i).drop d = (W j).take (n - d) → n ≤ d + a i + b j)
    (s : List α) (hs : ∀ i, W i <:+: s) :
    n * Fintype.card ι ≤ s.length + ∑ i, (a i + b i) := by
  choose p hp hpw using fun i => exists_position (hW i) (hs i)
  -- two different words at positions `p i ≤ p j`
  have key : ∀ i j, i ≠ j → p i ≤ p j → p i + n ≤ p j + a i + b j := by
    intro i j hij hle
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    by_cases hdn : d < n
    · have := hab i j hij d hdn (by
        rw [← hpw i, ← hpw j, List.drop_take, List.drop_drop, List.take_take, hd,
          Nat.min_eq_left (Nat.sub_le _ _)])
      omega
    · omega
  have main : ∀ S : Finset ι, S.Nonempty → ∃ v ∈ S, (∀ x ∈ S, p x ≤ p v) ∧
      n * S.card + a v ≤ p v + n + ∑ i ∈ S, (a i + b i) := by
    intro S
    induction S using Finset.induction_on_max_value p with
    | empty => intro h; exact absurd h (by simp)
    | insert x S hx hmax ih =>
      intro _
      refine ⟨x, Finset.mem_insert_self _ _, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact le_rfl
        · exact hmax y hy
      · rw [Finset.card_insert_of_notMem hx, Finset.sum_insert hx, Nat.mul_succ]
        rcases S.eq_empty_or_nonempty with rfl | hne
        · simp; omega
        · obtain ⟨u, huS, _, hu⟩ := ih hne
          have := key u x (fun h => hx (h ▸ huS)) (hmax u huS)
          omega
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  · obtain ⟨v, _, _, hv⟩ := main Finset.univ Finset.univ_nonempty
    have := hp v
    rw [Finset.card_univ] at hv
    omega

/-- The eight binary digits of `k`, most significant first. -/
def bits (k : ℕ) : List Bool := [k.testBit 7, k.testBit 6, k.testBit 5, k.testBit 4,
  k.testBit 3, k.testBit 2, k.testBit 1, k.testBit 0]

/-- The 30 binary Lyndon words of length 8, as numbers. -/
def code : Fin 30 → ℕ := ![1, 3, 5, 7, 9, 11, 13, 15, 19, 21, 23, 25, 27, 29, 31, 37, 39, 43, 45, 47, 53, 55, 59, 61, 63, 87, 91, 95, 111, 127]

/-- Weight of a word as the left one of two neighbours. -/
def wa : Fin 30 → ℕ := ![7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 7, 7, 7, 5, 5, 3, 3, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0]

/-- Weight of a word as the right one of two neighbours. -/
def wb : Fin 30 → ℕ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 6, 6, 6]

lemma code_lyndon : ∀ i, IsLyndon (bits (code i)) := by decide +kernel

lemma weights_ok : ∀ i j : Fin 30, i ≠ j → ∀ d < 8,
    (bits (code i)).drop d = (bits (code j)).take (8 - d) → 8 ≤ d + wa i + wb j := by
  decide +kernel

lemma weights_sum : ∑ i, (wa i + wb i) = 146 := by decide +kernel

/-- A word with 94 letters that contains all of them. -/
def witness : List Bool :=
  "0000000111111100000101111100001001111010000110111100010101110001100100101101100011101100110101".toList.map (· == '1')

lemma witness_length : witness.length = 94 := by decide +kernel

lemma witness_contains : ∀ x : Fin 8 → Bool, IsLyndon (List.ofFn x) →
    List.ofFn x <:+: witness := by
  decide +kernel

/-- Check of the definition: there are exactly 30 binary Lyndon words of length 8. -/
theorem card_lyndon :
    (Finset.univ.filter fun x : Fin 8 → Bool => IsLyndon (List.ofFn x)).card = 30 := by
  decide +kernel

/-- **TheoremDB P2600.** The minimum length of a binary word that contains every binary Lyndon
word of length 8 as a contiguous factor is 94. -/
theorem shortest_superstring_lyndon_eight :
    IsLeast {n | ∃ s : List Bool, s.length = n ∧
      ∀ w : List Bool, w.length = 8 → IsLyndon w → w <:+: s} 94 := by
  constructor
  · refine ⟨witness, witness_length, fun w hw hl => ?_⟩
    have h : List.ofFn (fun i : Fin 8 => w[i]) = w := by
      refine List.ext_getElem (by simp [hw]) fun i h₁ h₂ => ?_
      rw [List.getElem_ofFn]; rfl
    have := witness_contains (fun i : Fin 8 => w[i])
    rw [h] at this
    exact this hl
  · rintro n ⟨s, rfl, hs⟩
    have := length_lower_bound (fun i => bits (code i)) (fun _ => rfl) wa wb weights_ok s
      (fun i => hs _ rfl (code_lyndon i))
    rw [weights_sum, Fintype.card_fin] at this
    omega

end Lyndon066
