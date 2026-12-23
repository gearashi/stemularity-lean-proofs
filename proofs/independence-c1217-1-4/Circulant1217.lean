module

public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# The independence number of the circulant graph `C_1217(1, 4)` is 486

TheoremDB P5064. Let `G` have vertex set `ℤ/1217ℤ`, with two vertices adjacent exactly when their
difference is congruent to `±1` or `±4`. Determine the independence number of `G`.

* Upper bound, for every `n ≥ 5`: the vertices `x, x+1, x+2, x+3, x+4` form a 5-cycle
  (`x+4` and `x` differ by 4), so an independent set contains at most two of them. Summing over
  all `x` counts every vertex of the set five times, hence `5 α ≤ 2 n`.
* Lower bound for `n = 1217`: gaps `2, 3` repeated 241 times, then `3, 3, 3, 3`.
-/

namespace Circulant1217

open Finset

/-- Vertices of `ℤ/nℤ`, adjacent when they are distinct and differ by `±1` or `±4`. -/
def G (n : ℕ) : SimpleGraph (ZMod n) where
  Adj x y := x ≠ y ∧ (x - y = 1 ∨ x - y = -1 ∨ x - y = 4 ∨ x - y = -4)
  symm := ⟨by
    rintro x y ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    have e : y - x = -(x - y) := by ring
    rcases h with h | h | h | h <;> simp [e, h]⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- For `n = 1217` the condition `x ≠ y` is automatic, so adjacency is exactly the condition in
the question. -/
theorem adj_iff (x y : ZMod 1217) :
    (G 1217).Adj x y ↔ (x - y = 1 ∨ x - y = -1 ∨ x - y = 4 ∨ x - y = -4) := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rintro rfl
  rw [sub_self] at h
  revert h
  decide

/-- The graph agrees with Mathlib's circulant graph with jumps `1` and `4`. -/
theorem G_eq_circulantGraph (n : ℕ) :
    G n = SimpleGraph.circulantGraph ({1, 4} : Set (ZMod n)) := by
  ext x y
  have e : ∀ c : ZMod n, y - x = c ↔ x - y = -c := fun c => by
    rw [← neg_sub x y, neg_eq_iff_eq_neg]
  simp only [G, SimpleGraph.circulantGraph, SimpleGraph.fromRel_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff, e]
  tauto

/-- Among five consecutive vertices an independent set has at most two. -/
theorem window {n : ℕ} (h1 : (1 : ZMod n) ≠ 0) (h4 : (4 : ZMod n) ≠ 0) {S : Finset (ZMod n)}
    (hS : (G n).IsIndepSet (S : Set (ZMod n))) (x : ZMod n) :
    ∑ i ∈ range 5, (if x + (i : ZMod n) ∈ S then 1 else 0) ≤ 2 := by
  have key : ∀ a b : ZMod n, (b - a = 1 ∨ b - a = 4) →
      (if a ∈ S then 1 else 0) + (if b ∈ S then 1 else 0) ≤ 1 := by
    intro a b hab
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp only [ha, hb, ite_true, ite_false] <;>
      try omega
    exfalso
    have hne : b ≠ a := by
      rintro rfl
      rw [sub_self] at hab
      rcases hab with h | h
      · exact h1 h.symm
      · exact h4 h.symm
    exact hS (Finset.mem_coe.2 hb) (Finset.mem_coe.2 ha) hne
      ⟨hne, by rcases hab with h | h <;> simp [h]⟩
  have k01 := key (x + (0 : ℕ)) (x + (1 : ℕ)) (Or.inl (by push_cast; ring))
  have k12 := key (x + (1 : ℕ)) (x + (2 : ℕ)) (Or.inl (by push_cast; ring))
  have k23 := key (x + (2 : ℕ)) (x + (3 : ℕ)) (Or.inl (by push_cast; ring))
  have k34 := key (x + (3 : ℕ)) (x + (4 : ℕ)) (Or.inl (by push_cast; ring))
  have k04 := key (x + (0 : ℕ)) (x + (4 : ℕ)) (Or.inr (by push_cast; ring))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  omega

/-- `5 |S| ≤ 2 n` for every independent set `S`, for every `n ≥ 5`. -/
theorem five_mul_card_le {n : ℕ} (hn : 5 ≤ n) {S : Finset (ZMod n)}
    (hS : (G n).IsIndepSet (S : Set (ZMod n))) : 5 * S.card ≤ 2 * n := by
  have : NeZero n := ⟨by omega⟩
  have cast_ne : ∀ k : ℕ, 0 < k → k < n → (k : ZMod n) ≠ 0 := fun k h0 hk h =>
    absurd (Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff k n).1 h)) (by omega)
  have h1 : (1 : ZMod n) ≠ 0 := by simpa using cast_ne 1 (by omega) (by omega)
  have h4 : (4 : ZMod n) ≠ 0 := by simpa using cast_ne 4 (by omega) (by omega)
  have shift : ∀ c : ZMod n, ∑ x : ZMod n, (if x + c ∈ S then 1 else 0) = S.card := by
    intro c
    have h := Equiv.sum_comp (Equiv.addRight c) (fun y : ZMod n => if y ∈ S then (1 : ℕ) else 0)
    have h' : ∑ y : ZMod n, (if y ∈ S then (1 : ℕ) else 0) = S.card := by simp
    exact h.trans h'
  calc 5 * S.card = ∑ i ∈ range 5, ∑ x : ZMod n, (if x + (i : ZMod n) ∈ S then 1 else 0) := by
        simp [shift]
    _ = ∑ x : ZMod n, ∑ i ∈ range 5, (if x + (i : ZMod n) ∈ S then 1 else 0) :=
        Finset.sum_comm
    _ ≤ ∑ _x : ZMod n, 2 := Finset.sum_le_sum fun x _ => window h1 h4 hS x
    _ = 2 * n := by simp [ZMod.card, mul_comm]

/-- `α(C_n(1,4)) ≤ ⌊2n/5⌋` for every `n ≥ 5`. -/
theorem indepNum_le {n : ℕ} (hn : 5 ≤ n) : (G n).indepNum ≤ 2 * n / 5 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨S, hS⟩ := (G n).exists_isNIndepSet_indepNum
  have := five_mul_card_le hn hS.isIndepSet
  rw [hS.card_eq] at this
  omega

/-- Membership in the set `{5k, 5k+2 : k < 241} ∪ {1205, 1208, 1211, 1214}`, described by residues. -/
def InT (x : ZMod 1217) : Prop :=
  (x.val < 1205 ∧ (x.val % 5 = 0 ∨ x.val % 5 = 2)) ∨
    x.val = 1205 ∨ x.val = 1208 ∨ x.val = 1211 ∨ x.val = 1214

instance : DecidablePred InT := fun x => by unfold InT; infer_instance

/-- The set `{5k, 5k+2 : k < 241} ∪ {1205, 1208, 1211, 1214}`. -/
def T : Finset (ZMod 1217) := univ.filter InT

theorem T_card : T.card = 486 := by decide +kernel

theorem InT_step : ∀ x : ZMod 1217, InT x → ¬ InT (x + 1) ∧ ¬ InT (x + 4) := by decide +kernel

/-- No vertex of `T` has a vertex of `T` one or four steps to its right. -/
theorem T_step (x : ZMod 1217) (hx : x ∈ T) : x + 1 ∉ T ∧ x + 4 ∉ T := by
  simp only [T, mem_filter, mem_univ, true_and] at hx ⊢
  exact InT_step x hx

theorem T_indep : (G 1217).IsIndepSet (T : Set (ZMod 1217)) := by
  intro x hx y hy _ hadj
  have hx' : x ∈ T := hx
  have hy' : y ∈ T := hy
  rcases hadj.2 with h | h | h | h
  · exact (T_step y hy').1 (by rwa [show y + 1 = x by rw [← h]; ring])
  · exact (T_step x hx').1 (by rwa [show x + 1 = y by linear_combination h])
  · exact (T_step y hy').2 (by rwa [show y + 4 = x by rw [← h]; ring])
  · exact (T_step x hx').2 (by rwa [show x + 4 = y by linear_combination h])

/-- **The independence number of `C_1217(1,4)` is 486.** -/
theorem indepNum_eq : (G 1217).indepNum = 486 := by
  refine le_antisymm ((indepNum_le (by norm_num)).trans (by norm_num)) ?_
  rw [← T_card]
  exact T_indep.card_le_indepNum

/-- The same statement for Mathlib's `circulantGraph`. -/
theorem indepNum_circulantGraph :
    (SimpleGraph.circulantGraph ({1, 4} : Set (ZMod 1217))).indepNum = 486 := by
  rw [← G_eq_circulantGraph]
  exact indepNum_eq

end Circulant1217
