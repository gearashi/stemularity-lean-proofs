module

public import Circulant101.Exact
public import Circulant101.CosTable
public import Circulant101.SearchSound
public import Circulant101.Chunks1
public import Circulant101.Chunks2
public import Circulant101.Chunks3
public import Circulant101.Chunks4

@[expose] public section

/-!
# Most spanning trees in a 10-regular circulant graph on 101 vertices

`isGreatest_numSpanningTrees` is the answer to the question, written with Mathlib definitions only.
`eq_max_iff` says that the maximizing step sets are exactly the fifty multiples of
`{1, 15, 18, 22, 27}`.
-/

open Finset

namespace Circulant101

/-- The maximum number of spanning trees. -/
def maxTrees : ℕ :=
  2708274425686971438523646018073797918175286202944373217379948692092215150697249050994964490229261

theorem all_chunks (a : ℕ) (h2 : 2 ≤ a) (h48 : a ≤ 48) : Chunk a := by
  interval_cases a
  · exact chunk_2
  · exact chunk_3
  · exact chunk_4
  · exact chunk_5
  · exact chunk_6
  · exact chunk_7
  · exact chunk_8
  · exact chunk_9
  · exact chunk_10
  · exact chunk_11
  · exact chunk_12
  · exact chunk_13
  · exact chunk_14
  · exact chunk_15
  · exact chunk_16
  · exact chunk_17
  · exact chunk_18
  · exact chunk_19
  · exact chunk_20
  · exact chunk_21
  · exact chunk_22
  · exact chunk_23
  · exact chunk_24
  · exact chunk_25
  · exact chunk_26
  · exact chunk_27
  · exact chunk_28
  · exact chunk_29
  · exact chunk_30
  · exact chunk_31
  · exact chunk_32
  · exact chunk_33
  · exact chunk_34
  · exact chunk_35
  · exact chunk_36
  · exact chunk_37
  · exact chunk_38
  · exact chunk_39
  · exact chunk_40
  · exact chunk_41
  · exact chunk_42
  · exact chunk_43
  · exact chunk_44
  · exact chunk_45
  · exact chunk_46
  · exact chunk_47
  · exact chunk_48

theorem numSpanningTrees_best : numSpanningTrees (circ best) = maxTrees := by
  have h := numSpanningTrees_sq (S := best) (by decide)
  rw [sqrtProd_best] at h
  have h1 : 101 * numSpanningTrees (circ best) = sqrtMax ^ 2 := by exact_mod_cast h
  have h2 : 101 * maxTrees = sqrtMax ^ 2 := by norm_num [maxTrees, sqrtMax]
  omega

theorem fold_neg (x : ZMod 101) : fold (-x) = fold x := ZMod.natAbs_valMinAbs_neg x

theorem scale_mul (v u : ZMod 101) (S : Finset ℕ) : scale v (scale u S) = scale (v * u) S := by
  rw [scale, scale, scale, image_image]
  refine image_congr fun s _ => ?_
  simp only [Function.comp]
  rcases fold_cast (u * s) with h | h
  · rw [h, mul_assoc]
  · rw [h, mul_neg, fold_neg, mul_assoc]

theorem c_nonneg (x : ZMod 101) : 0 ≤ c x := by
  have := Real.cos_le_one (2 * Real.pi * x.val / 101)
  rw [c]; linarith

/-- The table entry that bounds `c (a (i + 1))`. -/
def entry (a i : ℕ) : ℕ := uTable.getD (a * (i + 1) % 101) 0

theorem c_le_entry (a i : ℕ) :
    2 ^ 20 * c ((a : ZMod 101) * ((i + 1 : ℕ) : ZMod 101)) ≤ entry a i := by
  have h := c_le (a * (i + 1) % 101) (Nat.mod_lt _ (by norm_num))
  rwa [ZMod.natCast_mod, Nat.cast_mul] at h

theorem entry_lt (a i : ℕ) : entry a i < 2 ^ 23 :=
  uTable_lt _ (List.mem_range.2 (Nat.mod_lt _ (by norm_num)))

theorem vec_eq_sum {a : ℕ} (ha : a ≤ 50) : vec a = ∑ i ∈ range 50, entry a i * (2 ^ 32) ^ i := by
  rw [vec_eq a (List.mem_range.2 (by omega)), list_sum_range_nat]
  rfl

theorem bound_eq : bound = sqrtMax * (2 ^ 20) ^ 50 := by decide +kernel

theorem cast_mul_pow_pow (m b i j : ℕ) :
    ((m * (b ^ i) ^ j : ℕ) : ℝ) = ((b : ℝ) ^ i) ^ j * m := by push_cast; ring

theorem lt_aux {K s p q m : ℝ} (h1 : K * s ≤ p) (h2 : p < q) (h3 : q = K * m) (hK : 0 ≤ K) :
    s < m := lt_of_mul_lt_mul_left (h1.trans_lt (h3 ▸ h2)) hK

/-- A packed product below the bound means that `sqrtProd` is below `sqrtMax`. -/
theorem sqrtProd_lt {R : Finset ℕ} {a b c' d : ℕ} (ha : a ≤ 50) (hb : b ≤ 50) (hc : c' ≤ 50)
    (hd : d ≤ 50) (hR : ∀ f : ℕ → ℝ, ∑ s ∈ R, f s = f 1 + f a + f b + f c' + f d)
    (h : prodLimbs (vec 1 + vec a + vec b + vec c' + vec d) < bound) :
    sqrtProd R < sqrtMax := by
  have h1 : vec 1 + vec a + vec b + vec c' + vec d = ∑ i ∈ range 50,
      (entry 1 i + entry a i + entry b i + entry c' i + entry d i) * (2 ^ 32) ^ i := by
    simp only [vec_eq_sum ha, vec_eq_sum hb, vec_eq_sum hc, vec_eq_sum hd,
      vec_eq_sum (show 1 ≤ 50 by norm_num), add_mul, sum_add_distrib]
  rw [h1, prodLimbs_sum, bound_eq] at h
  · have h2 : ((2 : ℝ) ^ 20) ^ 50 * sqrtProd R ≤ ∏ i ∈ range 50,
        ((entry 1 i + entry a i + entry b i + entry c' i + entry d i : ℕ) : ℝ) := by
      have h3 : ((2 : ℝ) ^ 20) ^ 50 = ∏ _i ∈ range 50, (2 : ℝ) ^ 20 := by
        rw [prod_const, card_range]
      rw [h3, sqrtProd, ← prod_mul_distrib]
      refine prod_le_prod₀ (fun i _ => mul_nonneg (by positivity)
        (sum_nonneg fun s _ => c_nonneg _)) (fun i _ => ?_)
      rw [hR fun s => c (s * ((i + 1 : ℕ) : ZMod 101))]
      have e1 := c_le_entry 1 i
      have e2 := c_le_entry a i
      have e3 := c_le_entry b i
      have e4 := c_le_entry c' i
      have e5 := c_le_entry d i
      push_cast at e1 e2 e3 e4 e5 ⊢
      linarith
    rw [← Nat.cast_prod] at h2
    exact lt_aux h2 (Nat.cast_lt.2 h) (cast_mul_pow_pow sqrtMax 2 20 50)
      (pow_nonneg (pow_nonneg zero_le_two _) _)
  · intro i
    have e1 := entry_lt 1 i
    have e2 := entry_lt a i
    have e3 := entry_lt b i
    have e4 := entry_lt c' i
    have e5 := entry_lt d i
    omega

theorem sqrtProd_nonneg (S : Finset ℕ) : 0 ≤ sqrtProd S :=
  prod_nonneg fun _ _ => sum_nonneg fun _ _ => c_nonneg _

theorem exceptional_orbit {a b c' d : ℕ} (h : exceptional a b c' d = true) :
    ∃ v : ZMod 101, v ≠ 0 ∧ ({1, a, b, c', d} : Finset ℕ) = scale v best := by
  simp only [exceptional, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (((⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩) | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩) |
    ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩) | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  · exact ⟨23, by decide, by decide +kernel⟩
  · exact ⟨28, by decide, by decide +kernel⟩
  · exact ⟨27, by decide, by decide +kernel⟩
  · exact ⟨1, by decide, by decide +kernel⟩
  · exact ⟨15, by decide, by decide +kernel⟩

/-- Step sets that contain 1. -/
theorem dichotomy_one {R : Finset ℕ} (hR : R ⊆ Icc 1 50) (hcard : R.card = 5) (h1 : 1 ∈ R) :
    numSpanningTrees (circ R) < maxTrees ∨ ∃ v : ZMod 101, v ≠ 0 ∧ R = scale v best := by
  set l := (List.range' 2 49).filter (· ∈ R) with hl
  have hsub : List.Sublist l (List.range' 2 49) := List.filter_sublist
  have hnd : l.Nodup := hsub.nodup List.nodup_range'
  have hset : l.toFinset = R.erase 1 := by
    ext x
    simp only [hl, List.mem_toFinset, List.mem_filter, List.mem_range'_1, decide_eq_true_eq,
      mem_erase]
    constructor
    · rintro ⟨h2, h3⟩; exact ⟨by omega, h3⟩
    · rintro ⟨h2, h3⟩
      have := mem_Icc.1 (hR h3)
      exact ⟨by omega, h3⟩
  have hlen : l.length = 4 := by
    rw [← List.toFinset_card_of_nodup hnd, hset, card_erase_of_mem h1, hcard]
  have hRl : R = insert 1 l.toFinset := by rw [hset, insert_erase h1]
  have h1l : 1 ∉ l.toFinset := by rw [hset]; exact notMem_erase _ _
  clear_value l
  match l, hlen with
  | [a, b, c', d], _ =>
    have hmem : ∀ x ∈ [a, b, c', d], x ≤ 50 := fun x hx => by
      have := List.mem_range'_1.1 (hsub.subset hx); omega
    rcases search_sound all_chunks hsub with h | h
    · left
      have h2 := sqrtProd_lt (R := R) (hmem a (by simp)) (hmem b (by simp)) (hmem c' (by simp))
        (hmem d (by simp)) (fun f => by
          rw [hRl, sum_insert h1l, List.sum_toFinset _ hnd]; simp; ring) h
      have h3 : (101 : ℝ) * numSpanningTrees (circ R) < (sqrtMax : ℝ) ^ 2 := by
        rw [numSpanningTrees_sq hR]
        exact pow_lt_pow_left₀ h2 (sqrtProd_nonneg R) (by norm_num)
      have h4 : 101 * numSpanningTrees (circ R) < sqrtMax ^ 2 := by exact_mod_cast h3
      have h5 : 101 * maxTrees = sqrtMax ^ 2 := by norm_num [maxTrees, sqrtMax]
      omega
    · right
      obtain ⟨v, hv, h2⟩ := exceptional_orbit h
      refine ⟨v, hv, ?_⟩
      rw [← h2, hRl]
      simp

theorem dichotomy {S : Finset ℕ} (hS : S ⊆ Icc 1 50) (hcard : S.card = 5) :
    numSpanningTrees (circ S) < maxTrees ∨ ∃ v : ZMod 101, v ≠ 0 ∧ S = scale v best := by
  obtain ⟨s, hs⟩ : S.Nonempty := card_pos.1 (by omega)
  have hs0 := cast_ne_zero (hS hs)
  have hu : (s : ZMod 101)⁻¹ ≠ 0 := inv_ne_zero hs0
  have h1 : 1 ∈ scale (s : ZMod 101)⁻¹ S := by
    refine mem_image.2 ⟨s, hs, ?_⟩
    rw [inv_mul_cancel₀ hs0]
    have := fold_natCast (s := 1) (by decide)
    rwa [Nat.cast_one] at this
  rcases dichotomy_one (scale_subset hu hS) ((card_scale hu hS).trans hcard) h1 with h | ⟨v, hv, h⟩
  · left; rwa [numSpanningTrees_scale hu hS] at h
  · right
    refine ⟨s * v, mul_ne_zero hs0 hv, ?_⟩
    rw [← scale_mul, ← h, scale_scale (mul_inv_cancel₀ hs0) hS]

/-- The maximizing step sets are exactly the multiples of `{1, 15, 18, 22, 27}`. -/
theorem eq_max_iff {S : Finset ℕ} (hS : S ⊆ Icc 1 50) (hcard : S.card = 5) :
    numSpanningTrees (circ S) = maxTrees ↔ ∃ v : ZMod 101, v ≠ 0 ∧ S = scale v best := by
  constructor
  · intro h
    exact (dichotomy hS hcard).resolve_left (by omega)
  · rintro ⟨v, hv, rfl⟩
    rw [numSpanningTrees_scale hv (by decide), numSpanningTrees_best]

theorem le_max {S : Finset ℕ} (hS : S ⊆ Icc 1 50) (hcard : S.card = 5) :
    numSpanningTrees (circ S) ≤ maxTrees := by
  rcases dichotomy hS hcard with h | h
  · exact h.le
  · exact ((eq_max_iff hS hcard).2 h).le

/-- **Main theorem.** Over all 5-element sets `S ⊆ {1, ..., 50}`, the largest number of spanning
trees of the circulant graph `Cay(Z/101, ± S)` is
`2708274425686971438523646018073797918175286202944373217379948692092215150697249050994964490229261`.
A spanning tree is a graph `T` on the same vertices with `T ≤ G` and `T.IsTree`. -/
theorem isGreatest_numSpanningTrees :
    IsGreatest {t : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 50 ∧ S.card = 5 ∧
      t = Nat.card {T : SimpleGraph (ZMod 101) //
        T ≤ SimpleGraph.circulantGraph ((fun s : ℕ => (s : ZMod 101)) '' (S : Set ℕ)) ∧ T.IsTree}}
      2708274425686971438523646018073797918175286202944373217379948692092215150697249050994964490229261 := by
  constructor
  · exact ⟨best, by decide, by decide, numSpanningTrees_best.symm⟩
  · rintro t ⟨S, hS, hcard, rfl⟩
    exact le_max hS hcard

/-- Every graph in the family is 10-regular. -/
theorem circ_degree {S : Finset ℕ} (hS : S ⊆ Icc 1 50) (hcard : S.card = 5)
    [DecidableRel (circ S).Adj] : (circ S).IsRegularOfDegree 10 := fun i => by
  rw [degree_circ hS, hcard]

end Circulant101

#print axioms Circulant101.isGreatest_numSpanningTrees
#print axioms Circulant101.eq_max_iff
#print axioms Circulant101.circ_degree
