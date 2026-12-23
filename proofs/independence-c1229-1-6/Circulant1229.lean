module

public import Mathlib

@[expose] public section

/-!
# The independence number of the circulant graph C(1229; 1, 6)

TheoremDB P5068: let `G` have vertex set `ℤ/1229ℤ`, with two vertices adjacent exactly when
their difference is congruent to `±1` or `±6`. Determine the independence number `α(G)`.

Answer: `α(G) = 526`.
-/

namespace Circulant1229

/-- The graph of the question: vertices `ZMod n`, and `x`, `y` adjacent exactly when they are
distinct and their difference is `±1` or `±6`. For `n = 1229` the word "distinct" is automatic,
see `adj_iff`. -/
def G (n : ℕ) : SimpleGraph (ZMod n) where
  Adj x y := x ≠ y ∧ (x - y = 1 ∨ x - y = -1 ∨ x - y = 6 ∨ x - y = -6)
  symm := ⟨by
    rintro x y ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    have e : y - x = -(x - y) := by ring
    rw [e]
    rcases h with h | h | h | h <;> simp [h]⟩
  loopless := ⟨fun x h => h.1 rfl⟩

/-- For `n = 1229` adjacency is literally the condition in the question. -/
theorem adj_iff (x y : ZMod 1229) :
    (G 1229).Adj x y ↔ (x - y = 1 ∨ x - y = -1 ∨ x - y = 6 ∨ x - y = -6) := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rintro rfl
  rw [sub_self] at h
  revert h
  decide

/-- The same graph in Mathlib's own notation for circulant graphs. -/
theorem eq_circulantGraph : G 1229 = SimpleGraph.circulantGraph ({1, 6} : Set (ZMod 1229)) := by
  ext x y
  rw [adj_iff, SimpleGraph.circulantGraph_adj]
  have key : ∀ a : ZMod 1229, (x - y = -a ↔ y - x = a) := fun a => by
    constructor <;> intro h
    · rw [← neg_sub, h, neg_neg]
    · rw [← neg_sub, h]
  have h0 : (x - y = 1 ∨ x - y = -1 ∨ x - y = 6 ∨ x - y = -6) → x ≠ y := fun h =>
    ((adj_iff x y).2 h).1
  constructor
  · intro h
    refine ⟨h0 h, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases h with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl ((key 1).1 h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr ((key 6).1 h))
  · rintro ⟨-, h⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with (h | h) | (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl ((key 1).2 h))
    · exact Or.inr (Or.inr (Or.inr ((key 6).2 h)))

/-! ### Upper bound: the seven vertices `x, x+1, …, x+6` form a 7-cycle -/

/-- A 0/1 sequence of length seven with no two cyclically consecutive ones has at most three
ones. -/
theorem seven_cycle (b : Fin 7 → Bool)
    (h : ∀ i : Fin 7, ¬ (b i = true ∧ b (i + 1) = true)) :
    (∑ i, if b i = true then 1 else 0) ≤ 3 := by
  revert b
  decide +kernel

/-- Upper bound for every modulus with `1 ≠ 0` and `6 ≠ 0`: `7 |S| ≤ 3 n`. -/
theorem seven_mul_card_le (n : ℕ) [NeZero n] (h1 : (1 : ZMod n) ≠ 0) (h6 : (6 : ZMod n) ≠ 0)
    (S : Finset (ZMod n)) (hS : (G n).IsIndepSet (S : Set (ZMod n))) :
    7 * S.card ≤ 3 * n := by
  classical
  have adj1 : ∀ x : ZMod n, x ∈ S → x + 1 ∈ S → False := by
    intro x hx hx'
    have hne : x + 1 ≠ x := fun h => h1 (by simpa using h)
    exact hS hx' hx hne ⟨hne, Or.inl (by ring)⟩
  have adj6 : ∀ x : ZMod n, x ∈ S → x + 6 ∈ S → False := by
    intro x hx hx'
    have hne : x + 6 ≠ x := fun h => h6 (by simpa using h)
    exact hS hx' hx hne ⟨hne, Or.inr (Or.inr (Or.inl (by ring)))⟩
  -- every window has at most three members
  have window : ∀ x : ZMod n,
      (∑ i : Fin 7, if x + ((i : ℕ) : ZMod n) ∈ S then 1 else 0) ≤ 3 := by
    intro x
    have := seven_cycle (fun i => decide (x + ((i : ℕ) : ZMod n) ∈ S)) (by
      intro i
      simp only [decide_eq_true_eq]
      rintro ⟨ha, hb⟩
      fin_cases i
      · exact adj1 _ ha (by convert hb using 1; norm_num)
      · exact adj1 _ ha (by convert hb using 1; push_cast; norm_num; ring)
      · exact adj1 _ ha (by convert hb using 1; push_cast; norm_num; ring)
      · exact adj1 _ ha (by convert hb using 1; push_cast; norm_num; ring)
      · exact adj1 _ ha (by convert hb using 1; push_cast; norm_num; ring)
      · exact adj1 _ ha (by convert hb using 1; push_cast; norm_num; ring)
      · exact adj6 x (by convert hb using 1; norm_num) (by convert ha using 1))
    simpa only [decide_eq_true_eq] using this
  -- every member lies in seven windows
  have count : ∑ x : ZMod n, (∑ i : Fin 7, if x + ((i : ℕ) : ZMod n) ∈ S then 1 else 0)
      = 7 * S.card := by
    rw [Finset.sum_comm]
    have : ∀ i : Fin 7, (∑ x : ZMod n, if x + ((i : ℕ) : ZMod n) ∈ S then 1 else 0)
        = S.card := by
      intro i
      rw [Fintype.sum_equiv (Equiv.addRight ((i : ℕ) : ZMod n))
        (fun x => if x + ((i : ℕ) : ZMod n) ∈ S then 1 else 0)
        (fun x => if x ∈ S then 1 else 0) (fun x => rfl)]
      simp
    simp [this]
  calc 7 * S.card = _ := count.symm
    _ ≤ ∑ _x : ZMod n, 3 := Finset.sum_le_sum fun x _ => window x
    _ = 3 * n := by simp [ZMod.card, mul_comm]

/-! ### Lower bound: gaps `2, 2, 3` repeated 172 times, then `2, 3` repeated 5 times -/

/-- Membership test for the example, on representatives `0 ≤ v < 1229`. -/
def inT (v : ℕ) : Bool :=
  if v < 1204 then v % 7 == 0 || v % 7 == 2 || v % 7 == 4
  else (v - 1204) % 5 == 0 || (v - 1204) % 5 == 2

/-- The example. -/
def T : Finset (ZMod 1229) := Finset.univ.filter fun x => inT x.val = true

theorem T_check : ∀ v < 1229, inT v = true →
    inT ((v + 1) % 1229) = false ∧ inT ((v + 6) % 1229) = false := by
  decide +kernel

theorem T_count : ((List.range 1229).filter fun v => inT v).length = 526 := by
  decide +kernel

theorem card_T : T.card = 526 := by
  have h : T.card = ((Finset.range 1229).filter fun v => inT v = true).card := by
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨ZMod.val_lt x, hx⟩
    · intro x _ y _ hxy
      exact ZMod.val_injective 1229 hxy
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_range] at hv
      have hval : ((v : ℕ) : ZMod 1229).val = v := ZMod.val_natCast_of_lt hv.1
      refine ⟨(v : ZMod 1229), ?_, hval⟩
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, hval]
      exact hv.2
  rw [h]
  have h2 : ((Finset.range 1229).filter fun v => inT v = true).card
      = ((List.range 1229).filter fun v => inT v).length := by
    simp [Finset.card, Finset.filter, Finset.range, Multiset.range]
  rw [h2, T_count]

theorem T_indep : (G 1229).IsIndepSet (T : Set (ZMod 1229)) := by
  have mem : ∀ x : ZMod 1229, x ∈ T ↔ inT x.val = true := fun x => by simp [T]
  have e1 : ∀ x : ZMod 1229, x ∈ T → x + 1 ∉ T := by
    intro x hx hx'
    rw [mem] at hx hx'
    have hv : (x + 1).val = (x.val + 1) % 1229 := ZMod.val_add x 1
    rw [hv, (T_check x.val (ZMod.val_lt x) hx).1] at hx'
    exact Bool.noConfusion hx'
  have e6 : ∀ x : ZMod 1229, x ∈ T → x + 6 ∉ T := by
    intro x hx hx'
    rw [mem] at hx hx'
    have hv : (x + 6).val = (x.val + 6) % 1229 := ZMod.val_add x 6
    rw [hv, (T_check x.val (ZMod.val_lt x) hx).2] at hx'
    exact Bool.noConfusion hx'
  intro x hx y hy _ hadj
  have hx : x ∈ T := hx
  have hy : y ∈ T := hy
  rcases (adj_iff x y).1 hadj with h | h | h | h
  · exact e1 y hy (by rwa [← h, add_sub_cancel])
  · exact e1 x hx (by rw [show x + 1 = y by linear_combination h]; exact hy)
  · exact e6 y hy (by rwa [← h, add_sub_cancel])
  · exact e6 x hx (by rw [show x + 6 = y by linear_combination h]; exact hy)

/-! ### The answer -/

/-- **TheoremDB P5068.** The independence number of the circulant graph `C(1229; 1, 6)`
is `526`. -/
theorem indepNum_eq : (G 1229).indepNum = 526 := by
  apply le_antisymm
  · obtain ⟨S, hS⟩ := (G 1229).exists_isNIndepSet_indepNum
    have h := seven_mul_card_le 1229 (by decide) (by decide) S hS.isIndepSet
    rw [hS.card_eq] at h
    omega
  · rw [← card_T]
    exact T_indep.card_le_indepNum

/-- The same statement for Mathlib's `SimpleGraph.circulantGraph`. -/
theorem indepNum_circulantGraph :
    (SimpleGraph.circulantGraph ({1, 6} : Set (ZMod 1229))).indepNum = 526 := by
  rw [← eq_circulantGraph]
  exact indepNum_eq

end Circulant1229
