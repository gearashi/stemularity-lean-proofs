module

public import Z127.Assemble
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# The difference size of the cyclic group `Z/127` is 13

`difference_size_Z127` is the statement for finite sets, `difference_size_Z127_set` the same for
arbitrary subsets of `Z/127Z`.
-/

open scoped Pointwise

namespace Z127

/-- a 13-element difference basis (TheoremDB P2636) -/
def B13 : Finset (ZMod 127) := {0, 1, 5, 11, 19, 38, 61, 78, 80, 81, 93, 102, 109}

theorem B13_card : B13.card = 13 := by decide +kernel

theorem B13_basis : B13 - B13 = Finset.univ := by decide +kernel

/-- There is no difference basis with 12 elements. -/
theorem no_twelve (A : Finset (ZMod 127)) (hc : A.card = 12) : A - A ≠ Finset.univ := by
  intro h
  have h' : ∀ d : ZMod 127, ∃ x ∈ A, x + d ∈ A := by
    intro d
    have hd : d ∈ A - A := h ▸ Finset.mem_univ d
    obtain ⟨y, hy, x, hx, e⟩ := Finset.mem_sub.mp hd
    exact ⟨x, hx, by rw [← e]; simpa using hy⟩
  obtain ⟨B, hB, h0, h1⟩ := exists_valid hc h'
  refine closed_01 B hB ?_
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact ⟨by norm_num, by simpa using h0⟩
  · exact ⟨by norm_num, by simpa using h1⟩

theorem thirteen_le (A : Finset (ZMod 127)) (h : A - A = Finset.univ) : 13 ≤ A.card := by
  by_contra hlt
  obtain ⟨B, hAB, hB⟩ := Finset.exists_superset_card_eq (s := A) (n := 12) (by omega)
    (by rw [ZMod.card]; norm_num)
  refine no_twelve B hB (Finset.univ_subset_iff.mp ?_)
  rw [← h]; exact Finset.sub_subset_sub hAB hAB

/-- **The least size of a set `A` in `Z/127Z` with `A - A = Z/127Z` is 13** (finite sets). -/
theorem difference_size_Z127 :
    IsLeast {n : ℕ | ∃ A : Finset (ZMod 127), A.card = n ∧ A - A = Finset.univ} 13 :=
  ⟨⟨B13, B13_card, B13_basis⟩, by rintro n ⟨A, rfl, h⟩; exact thirteen_le A h⟩

/-- **The least size of a set `A ⊆ Z/127Z` with `A - A = Z/127Z` is 13** (arbitrary sets). -/
theorem difference_size_Z127_set :
    IsLeast {n : ℕ | ∃ A : Set (ZMod 127), A.ncard = n ∧ A - A = Set.univ} 13 := by
  constructor
  · refine ⟨(B13 : Set (ZMod 127)), by rw [Set.ncard_coe_finset, B13_card], ?_⟩
    rw [← Finset.coe_sub, B13_basis, Finset.coe_univ]
  · rintro n ⟨A, rfl, h⟩
    classical
    have e : ((A.toFinite.toFinset : Finset (ZMod 127)) : Set (ZMod 127)) = A := A.toFinite.coe_toFinset
    rw [← e, Set.ncard_coe_finset]
    refine thirteen_le _ ?_
    rw [← Finset.coe_inj, Finset.coe_sub, e, h, Finset.coe_univ]

end Z127

#print axioms Z127.difference_size_Z127
#print axioms Z127.difference_size_Z127_set
