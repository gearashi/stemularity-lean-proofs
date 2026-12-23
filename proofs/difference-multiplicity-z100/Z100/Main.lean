module

public import Z100.Lift
public import Z100.Stage1
public import Z100.Stage2
public import Z100.Stage3p0
public import Z100.Stage3p1
public import Z100.Stage3p2
public import Z100.Stage3p3
public import Z100.Stage3p4
public import Z100.Stage3p5
public import Z100.Stage3p6

@[expose] public section

/-!
# The largest set in `ZMod 100` with every nonzero difference occurring at most twice has 13 elements

TheoremDB P2624 asks for a 14-element set. There is none, and 13 elements are possible.
-/

open Finset

set_option maxRecDepth 100000

namespace Z100

theorem stage1_all : go t1 (leaf1 table10 cert1) (idx10.map o1) 0 0 = true := by
  have h : idx10.map o1 = o1 0 :: [1, 2, 3, 4, 5, 6, 7, 8, 9].map o1 := rfl
  rw [h, go_cons]
  have h0 : o1 0 = [(0, 0 * 256 ^ 10), (1, 1 * 256 ^ 10), (2, 2 * 256 ^ 10), (3, 3 * 256 ^ 10),
    (4, 4 * 256 ^ 10), (5, 5 * 256 ^ 10)] := by decide +kernel
  rw [h0]
  intro x hx _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s1_0
  · exact s1_1
  · exact s1_2
  · exact s1_3
  · exact s1_4
  · exact s1_5

theorem table_wf : (seqs.all fun ch => ch.all wf) = true := by decide +kernel

theorem zero_not (A : Finset (ZMod 100)) (hc : A.card = 14)
    (h : ∀ i < 10, cnt 10 A i = dig 0 i) : False := by
  have h1 : ∀ i < 10, cnt 10 A i = 0 := by
    intro i hi
    rw [h i hi]
    change 0 / 256 ^ i % 256 = 0
    simp
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < A.card by omega)
  have h2 := h1 (a.val % 10) (Nat.mod_lt _ (by norm_num))
  unfold cnt at h2
  rw [Finset.card_eq_zero] at h2
  have : a ∈ A.filter fun b => b.val % 10 = a.val % 10 := mem_filter.2 ⟨ha, rfl⟩
  rw [h2] at this
  simp at this

theorem stage3_all : ∀ ch ∈ seqs, ch.all (ref tab0 tab1) = true := by
  intro ch h
  unfold seqs at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s3_0
  · exact s3_1
  · exact s3_2
  · exact s3_3
  · exact s3_4
  · exact s3_5
  · exact s3_6
  · exact s3_7
  · exact s3_8
  · exact s3_9
  · exact s3_10
  · exact s3_11
  · exact s3_12
  · exact s3_13
  · exact s3_14
  · exact s3_15
  · exact s3_16
  · exact s3_17
  · exact s3_18
  · exact s3_19
  · exact s3_20
  · exact s3_21
  · exact s3_22
  · exact s3_23
  · exact s3_24
  · exact s3_25
  · exact s3_26
  · exact s3_27
  · exact s3_28
  · exact s3_29
  · exact s3_30
  · exact s3_31
  · exact s3_32
  · exact s3_33
  · exact s3_34
  · exact s3_35
  · exact s3_36
  · exact s3_37
  · exact s3_38
  · exact s3_39
  · exact s3_40
  · exact s3_41

/-- No good set has exactly 14 elements. -/
theorem no_good_14 (A : Finset (ZMod 100)) (hA : Good A) : A.card ≠ 14 := by
  intro hc
  obtain ⟨e, he, A1, hA1, hc1, h1⟩ := stage1_sound table10 cert1 stage1_all A hA hc
  rcases he with he | rfl
  · have h2 := List.all_eq_true.1 s2_all e he
    obtain ⟨s, ⟨ch, hch, hs⟩, A2, hA2, hc2, h3⟩ := stage2_sound seqs cert2 e h2 A1 hA1 hc1 h1
    have hw := List.all_eq_true.1 (List.all_eq_true.1 table_wf ch hch) s hs
    have hr := List.all_eq_true.1 (stage3_all ch hch) s hs
    exact stage3_sound s hw hr A2 hA2 hc2 h3
  · exact zero_not A1 hc1 h1

/-- **TheoremDB P2624**, answered in the negative: no 14-element `A ⊆ ℤ/100ℤ` has
`r_A(t) = |{(a, b) ∈ A × A : a ≠ b, a - b = t}| ≤ 2` for every nonzero `t`. -/
theorem theoremDB_P2624 :
    ¬ ∃ A : Finset (ZMod 100), A.card = 14 ∧
      ∀ t : ZMod 100, t ≠ 0 → ((A ×ˢ A).filter fun p => p.1 ≠ p.2 ∧ p.1 - p.2 = t).card ≤ 2 := by
  rintro ⟨A, hc, hA⟩
  exact no_good_14 A hA hc

/-- the 13-element set of TheoremDB record R47 -/
def A13 : Finset (ZMod 100) := {8, 13, 18, 28, 29, 47, 68, 71, 82, 83, 91, 95, 99}

theorem A13_card : A13.card = 13 := by decide +kernel

theorem A13_good : ∀ t : ZMod 100, t ≠ 0 →
    ((A13 ×ˢ A13).filter fun p => p.1 ≠ p.2 ∧ p.1 - p.2 = t).card ≤ 2 := by decide +kernel

/-- The largest size of such a set is 13. -/
theorem maximum_is_13 :
    IsGreatest {n : ℕ | ∃ A : Finset (ZMod 100), A.card = n ∧
      ∀ t : ZMod 100, t ≠ 0 → ((A ×ˢ A).filter fun p => p.1 ≠ p.2 ∧ p.1 - p.2 = t).card ≤ 2} 13 := by
  constructor
  · exact ⟨A13, A13_card, A13_good⟩
  · rintro n ⟨A, hn, hA⟩
    by_contra h
    obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq (show 14 ≤ A.card by omega)
    exact no_good_14 B (Good.mono (A := A) hA hB) hBc

end Z100

#print axioms Z100.theoremDB_P2624
#print axioms Z100.maximum_is_13
