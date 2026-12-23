module

public import Mathlib

@[expose] public section

/-!
# The independence number of the circulant graph `C_457(1,3)`

TheoremDB P4510: let `G` have vertex set `ℤ/457ℤ`, with two vertices adjacent exactly when their
difference is congruent to `±1` or `±3`. Determine the independence number `α(G)`.

Answer: `α(G) = 227`. More generally `α(C_n(1,3)) = (n - 3) / 2` for every odd `n ≥ 5`.
-/

namespace Circulant457

/-- The graph on `ℤ/nℤ` in which two distinct vertices are adjacent exactly when their difference
is congruent to `±1` or `±3`. -/
def C13 (n : ℕ) : SimpleGraph (ZMod n) where
  Adj u v := u ≠ v ∧ (u - v = 1 ∨ u - v = -1 ∨ u - v = 3 ∨ u - v = -3)
  symm := ⟨by
    rintro u v ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rw [← neg_sub u v]
    rcases h with h | h | h | h <;> simp [h]⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `C13 n` is Mathlib's circulant graph with connection set `{1, 3}`. -/
theorem C13_eq_circulantGraph (n : ℕ) :
    C13 n = SimpleGraph.circulantGraph ({1, 3} : Set (ZMod n)) := by
  ext u v
  simp only [C13, SimpleGraph.circulantGraph, SimpleGraph.fromRel_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  have h1 : v - u = 1 ↔ u - v = -1 := by rw [← neg_sub u v, neg_eq_iff_eq_neg]
  have h3 : v - u = 3 ↔ u - v = -3 := by rw [← neg_sub u v, neg_eq_iff_eq_neg]
  rw [h1, h3]
  tauto

/-- For `n = 457` adjacency is exactly the condition in the problem: the difference is congruent to
`±1` or `±3` (the clause `u ≠ v` is automatic). -/
theorem C457_adj_iff (u v : ZMod 457) :
    (C13 457).Adj u v ↔ (u - v = 1 ∨ u - v = -1 ∨ u - v = 3 ∨ u - v = -3) := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rintro rfl
  rw [sub_self] at h
  revert h
  decide

/-- Upper bound: an independent set `s` of `C_n(1,3)`, `n ≥ 5` odd, has `2 |s| + 3 ≤ n`.

`s` and `s + 1` are disjoint, so `2 |s| ≤ n`. If `2 |s| + 1 = n`, exactly one vertex `t` lies
outside `s ∪ (s + 1)`; then `t - 2 ∈ s` and `t + 1 ∈ s`, two vertices that differ by `3`. -/
theorem two_mul_card_add_three_le {n : ℕ} (hodd : Odd n) (hn : 5 ≤ n) (s : Finset (ZMod n))
    (hs : (C13 n).IsIndepSet (s : Set (ZMod n))) : 2 * s.card + 3 ≤ n := by
  classical
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  have h3 : (3 : ZMod n) ≠ 0 := by
    intro h
    have : ((3 : ℕ) : ZMod n) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  -- independence: no two members differ by 1 or 3
  have key1 : ∀ x ∈ s, x + 1 ∉ s := by
    intro x hx hx1
    have hne : x + 1 ≠ x := by simp
    exact hs (Finset.mem_coe.2 hx1) (Finset.mem_coe.2 hx) hne ⟨hne, Or.inl (by ring)⟩
  have key3 : ∀ x ∈ s, x + 3 ∉ s := by
    intro x hx hx3
    have hne : x + 3 ≠ x := by simpa using h3
    exact hs (Finset.mem_coe.2 hx3) (Finset.mem_coe.2 hx) hne ⟨hne, Or.inr (Or.inr (Or.inl (by ring)))⟩
  set s' : Finset (ZMod n) := s.image (· + 1) with hs'
  have hcard' : s'.card = s.card :=
    Finset.card_image_of_injective _ (add_left_injective 1)
  have hdisj : Disjoint s s' := by
    rw [Finset.disjoint_right]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact key1 x hx
  have hunion : (s ∪ s').card = 2 * s.card := by
    rw [Finset.card_union_of_disjoint hdisj, hcard']; ring
  have hcompl : (s ∪ s')ᶜ.card = n - 2 * s.card := by
    rw [Finset.card_compl, hunion, ZMod.card]
  have hle : 2 * s.card ≤ n := by
    have := Finset.card_le_univ (s ∪ s')
    rwa [hunion, ZMod.card] at this
  by_contra hcon
  obtain ⟨m, hm⟩ := hodd
  have hone : (s ∪ s')ᶜ.card = 1 := by omega
  obtain ⟨t, ht⟩ := Finset.card_eq_one.1 hone
  have hmem : ∀ x, x ≠ t → x ∈ s ∨ x - 1 ∈ s := by
    intro x hx
    have : x ∉ (s ∪ s')ᶜ := by rw [ht]; simpa using hx
    rw [Finset.mem_compl, not_not, Finset.mem_union] at this
    refine this.imp_right fun h => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
    simpa using hy
  have htc : t ∈ (s ∪ s')ᶜ := by rw [ht]; simp
  rw [Finset.mem_compl, Finset.mem_union, not_or] at htc
  have ht0 : t ∉ s := htc.1
  have ht1 : t - 1 ∉ s := fun h => htc.2 (Finset.mem_image.2 ⟨t - 1, h, by ring⟩)
  have hA : t + 1 ∈ s := by
    rcases hmem (t + 1) (by simp) with h | h
    · exact h
    · exact absurd (by simpa using h) ht0
  have hB : t - 2 ∈ s := by
    rcases hmem (t - 1) (by simp) with h | h
    · exact absurd h ht1
    · have e : t - 1 - 1 = t - 2 := by ring
      rwa [e] at h
  exact key3 _ hB (by have e : t - 2 + 3 = t + 1 := by ring
                      rwa [e])

/-- Lower bound: `{0, 2, 4, …, 2 (m - 2)}` is an independent set of size `m - 1` in
`C_{2m+1}(1,3)`. -/
theorem exists_indep (m : ℕ) (hm : 2 ≤ m) :
    ∃ s : Finset (ZMod (2 * m + 1)),
      (C13 (2 * m + 1)).IsIndepSet (s : Set (ZMod (2 * m + 1))) ∧ s.card = m - 1 := by
  classical
  -- an odd integer of absolute value below `2m+1` is not `0` mod `2m+1`
  have hz : ∀ z : ℤ, z % 2 = 1 → |z| < 2 * m + 1 → ((z : ℤ) : ZMod (2 * m + 1)) ≠ 0 := by
    intro z hz hlt h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have := Int.eq_zero_of_abs_lt_dvd h (by push_cast; exact hlt)
    omega
  refine ⟨(Finset.range (m - 1)).image fun i : ℕ => ((2 * i : ℕ) : ZMod (2 * m + 1)), ?_, ?_⟩
  · intro x hx y hy hne hadj
    simp only [Finset.coe_image, Set.mem_image, Finset.coe_range, Set.mem_Iio] at hx hy
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨j, hj, rfl⟩ := hy
    obtain ⟨-, h | h | h | h⟩ := hadj
    · refine hz (2 * i - 2 * j - 1) (by omega) (by rw [abs_lt]; omega) ?_
      push_cast at h ⊢; rw [h]; ring
    · refine hz (2 * i - 2 * j + 1) (by omega) (by rw [abs_lt]; omega) ?_
      push_cast at h ⊢; rw [h]; ring
    · refine hz (2 * i - 2 * j - 3) (by omega) (by rw [abs_lt]; omega) ?_
      push_cast at h ⊢; rw [h]; ring
    · refine hz (2 * i - 2 * j + 3) (by omega) (by rw [abs_lt]; omega) ?_
      push_cast at h ⊢; rw [h]; ring
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have hij' : ((2 * i : ℕ) : ZMod (2 * m + 1)) = ((2 * j : ℕ) : ZMod (2 * m + 1)) := hij
    rw [ZMod.natCast_eq_natCast_iff'] at hij'
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hij'
    omega

/-- For every odd `n ≥ 5`, the independence number of `C_n(1,3)` is `(n - 3) / 2`. -/
theorem indepNum_C13_of_odd {n : ℕ} (hodd : Odd n) (hn : 5 ≤ n) :
    (C13 n).indepNum = (n - 3) / 2 := by
  have : NeZero n := ⟨by omega⟩
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (C13 n).exists_isNIndepSet_indepNum
    have := two_mul_card_add_three_le hodd hn s hs.isIndepSet
    rw [hs.card_eq] at this
    omega
  · obtain ⟨m, rfl⟩ := hodd
    obtain ⟨s, hs, hc⟩ := exists_indep m (by omega)
    have := hs.card_le_indepNum
    omega

/-- **TheoremDB P4510.** The independence number of the circulant graph `C_457(1,3)` is `227`. -/
theorem indepNum_C457 : (C13 457).indepNum = 227 :=
  indepNum_C13_of_odd (by decide) (by norm_num)

/-- The same statement for Mathlib's `SimpleGraph.circulantGraph`. -/
theorem indepNum_circulantGraph_457 :
    (SimpleGraph.circulantGraph ({1, 3} : Set (ZMod 457))).indepNum = 227 :=
  C13_eq_circulantGraph 457 ▸ indepNum_C457

end Circulant457

#print axioms Circulant457.C457_adj_iff
#print axioms Circulant457.indepNum_C457
#print axioms Circulant457.indepNum_circulantGraph_457
#print axioms Circulant457.indepNum_C13_of_odd
