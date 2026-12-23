/-
Problem 056 (STEMularity), TheoremDB P2662:
for nonzero a, b in F_101 let N(a, b) be the number of c in F_101 such that
x^5 + a x^2 + b x + c is irreducible over F_101. Then max N(a, b) = 29, and
N(a, b) = 29 exactly when a^4 = 62 b^3 (100 ordered pairs, one of them (1, 32)).
No `sorry`, no extra axioms, no `native_decide`: the finite checks run in the kernel
(`decide +kernel`).
-/
module

public import Quintic056.Data

@[expose] public section

open Polynomial

namespace Quintic056

abbrev F := ZMod 101

instance : Fact (Nat.Prime 101) := ⟨by norm_num⟩

/-- `N a b` = number of constants `c` with `x^5 + a x^2 + b x + c` irreducible over F_101. -/
noncomputable def N (a b : F) : ℕ := by
  classical
  exact (Finset.univ.filter fun c : F => Irreducible (quint a b c)).card

/-! ### Checking the certificate table -/

/-- Is the certificate valid for `x^5 + a x^2 + b x + c`? -/
def Wit.ok (a b c : F) : Wit → Bool
  | .root r => decide ((r : F) ^ 5 + a * (r : F) ^ 2 + b * (r : F) + c = 0)
  | .quad p q => decide (rem1 a b (p : F) (q : F) = 0) && decide (rem0 a c (p : F) (q : F) = 0)

lemma Wit.not_irreducible {a b c : F} {w : Wit} (h : w.ok a b c = true) :
    ¬ Irreducible (quint a b c) := by
  cases w with
  | root r =>
    exact not_irreducible_of_root (r : F) (by simpa [Wit.ok] using h)
  | quad p q =>
    simp only [Wit.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    exact not_irreducible_of_quad (p : F) (q : F) h.1 h.2

/-- The certificate for the constant `c` in the slice `a = 1`, `b = β`. -/
def cert (β c : F) : Option Wit := (table.getD (β.val - 1) []).getD c.val none

def certOk (β c : F) : Bool :=
  match cert β c with
  | some w => w.ok 1 β c
  | none => true

/-- The bound the table should give in the slice `a = 1`, `b = β`. -/
def bound (β : F) : ℕ := if β = 32 then 29 else 28

/-- The whole table, checked by the kernel: every certificate is valid, and in each slice at most
`bound β` constants are left without a certificate. -/
theorem table_ok :
    ∀ β : F, β ≠ 0 → (∀ c : F, certOk β c = true) ∧
      (Finset.univ.filter fun c : F => cert β c = none).card ≤ bound β := by
  decide +kernel

theorem N_one_le (β : F) (hβ : β ≠ 0) : N 1 β ≤ bound β := by
  classical
  obtain ⟨hok, hcard⟩ := table_ok β hβ
  refine le_trans (Finset.card_le_card ?_) hcard
  intro c hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  cases hw : cert β c with
  | none => rfl
  | some w =>
    have := hok c
    simp only [certOk, hw] at this
    exact absurd hc (Wit.not_irreducible this)

/-! ### The 29 irreducible quintics in the slice (1, 32) -/

/-- The 29 constants recorded by TheoremDB for `(a, b) = (1, 32)`. -/
def good32 : List F :=
  [2, 3, 7, 8, 11, 12, 13, 15, 16, 19, 26, 29, 30, 33, 38, 39, 41, 43, 61, 65, 72, 74, 79, 83, 88,
    89, 96, 98, 99]

theorem good32_roots : ∀ r : F, ∀ c ∈ good32, r ^ 5 + 1 * r ^ 2 + 32 * r + c ≠ 0 := by
  decide +kernel

theorem good32_quads : ∀ p q : F, rem1 1 32 p q = 0 → ∀ c ∈ good32, rem0 1 c p q ≠ 0 := by
  decide +kernel

theorem good32_card : good32.toFinset.card = 29 := by
  decide +kernel

theorem irreducible_of_mem_good32 {c : F} (hc : c ∈ good32) : Irreducible (quint 1 32 c) := by
  rw [irreducible_quint_iff]
  exact ⟨fun r => good32_roots r c hc,
    fun p q h => good32_quads p q h.1 c hc h.2⟩

theorem N_one_32 : N 1 32 = 29 := by
  classical
  apply le_antisymm
  · simpa [bound] using N_one_le 32 (by decide)
  · rw [← good32_card]
    unfold N
    apply Finset.card_le_card
    intro c hc
    simp only [List.mem_toFinset] at hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    convert irreducible_of_mem_good32 hc

/-- The irreducible members of the slice (1, 32) are exactly the 29 listed ones. -/
theorem irreducible_one_32_iff (c : F) : Irreducible (quint 1 32 c) ↔ c ∈ good32 := by
  classical
  refine ⟨fun h => ?_, irreducible_of_mem_good32⟩
  by_contra hc
  have hsub : insert c good32.toFinset ⊆ Finset.univ.filter fun c : F => Irreducible (quint 1 32 c) := by
    intro d hd
    rcases Finset.mem_insert.1 hd with rfl | hd
    · simpa using h
    · simpa using irreducible_of_mem_good32 (List.mem_toFinset.1 hd)
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simpa using hc), good32_card] at this
  have h29 := N_one_32
  unfold N at h29
  convert this using 0
  omega

/-! ### Scaling: every slice is a copy of a slice with a = 1 -/

theorem N_scale (a b : F) {u : F} (hu : u ≠ 0) : N (u ^ 3 * a) (u ^ 4 * b) = N a b := by
  classical
  unfold N
  have hu5 : u ^ 5 ≠ 0 := pow_ne_zero 5 hu
  refine Finset.card_nbij' (fun c => (u ^ 5)⁻¹ * c) (fun c => u ^ 5 * c) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc ⊢
    rw [← irreducible_scale_iff a b _ hu]
    rwa [mul_inv_cancel_left₀ hu5]
  · intro c hc
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc ⊢
    rwa [irreducible_scale_iff a b c hu]
  · intro c _
    simp [hu5]
  · intro c _
    simp [hu5]

/-- Every nonzero element of F_101 is a cube: `(a^67)^3 = a`. -/
lemma cube_root (a : F) : (a ^ 67) ^ 3 = a := by
  rw [← pow_mul, show 67 * 3 = 101 + 100 by norm_num, pow_add, ZMod.pow_card]
  by_cases ha : a = 0
  · simp [ha]
  · have : a ^ 100 = 1 := by
      have := ZMod.pow_card_sub_one_eq_one (p := 101) ha
      simpa using this
    rw [this, mul_one]

/-- Reduction to `a = 1`. -/
lemma reduce (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ u β : F, u ≠ 0 ∧ β ≠ 0 ∧ a = u ^ 3 * 1 ∧ b = u ^ 4 * β := by
  refine ⟨a ^ 67, ((a ^ 67) ^ 4)⁻¹ * b, pow_ne_zero _ ha, ?_, by rw [cube_root, mul_one], ?_⟩
  · exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ (pow_ne_zero _ ha))) hb
  · rw [mul_inv_cancel_left₀ (pow_ne_zero _ (pow_ne_zero _ ha))]

lemma inv62 : ∀ β : F, 62 * β ^ 3 = 1 ↔ β = 32 := by
  decide +kernel

/-! ### Main results -/

/-- Upper bound: `N(a, b) ≤ 29` for all nonzero `a, b`. -/
theorem N_le_29 (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) : N a b ≤ 29 := by
  obtain ⟨u, β, hu, hβ, rfl, rfl⟩ := reduce a b ha hb
  rw [N_scale 1 β hu]
  refine le_trans (N_one_le β hβ) ?_
  unfold bound; split_ifs <;> norm_num

/-- Exactly the pairs with `a^4 = 62 b^3` attain 29. -/
theorem N_eq_29_iff (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) : N a b = 29 ↔ a ^ 4 = 62 * b ^ 3 := by
  obtain ⟨u, β, hu, hβ, rfl, rfl⟩ := reduce a b ha hb
  rw [N_scale 1 β hu]
  have hu12 : u ^ 12 ≠ 0 := pow_ne_zero _ hu
  have e : (u ^ 3 * 1) ^ 4 = 62 * (u ^ 4 * β) ^ 3 ↔ 62 * β ^ 3 = 1 := by
    constructor
    · intro h
      have h' : u ^ 12 * 1 = u ^ 12 * (62 * β ^ 3) := by
        rw [mul_one]; linear_combination h
      exact (mul_left_cancel₀ hu12 h').symm
    · intro h
      linear_combination (-(u ^ 12)) * h
  rw [e, inv62]
  constructor
  · intro h
    by_contra hne
    have := N_one_le β hβ
    simp only [bound, hne, ite_false] at this
    omega
  · rintro rfl
    exact N_one_32

/-- **Answer to P2662**: the maximum of `N(a, b)` over nonzero `a, b ∈ F_101` is 29. -/
theorem max_N_eq_29 :
    IsGreatest {n : ℕ | ∃ a b : F, a ≠ 0 ∧ b ≠ 0 ∧ N a b = n} 29 :=
  ⟨⟨1, 32, one_ne_zero, by decide, N_one_32⟩, by
    rintro n ⟨a, b, ha, hb, rfl⟩
    exact N_le_29 a b ha hb⟩

/-- Exactly 100 ordered pairs `(a, b)` of nonzero elements attain the maximum. -/
theorem card_maximizers :
    (Finset.univ.filter fun ab : F × F => ab.1 ≠ 0 ∧ ab.2 ≠ 0 ∧ N ab.1 ab.2 = 29).card = 100 := by
  classical
  have h : (Finset.univ.filter fun ab : F × F => ab.1 ≠ 0 ∧ ab.2 ≠ 0 ∧ N ab.1 ab.2 = 29) =
      Finset.univ.filter fun ab : F × F => ab.1 ≠ 0 ∧ ab.2 ≠ 0 ∧ ab.1 ^ 4 = 62 * ab.2 ^ 3 := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ha, hb, h⟩; exact ⟨ha, hb, (N_eq_29_iff a b ha hb).1 h⟩
    · rintro ⟨ha, hb, h⟩; exact ⟨ha, hb, (N_eq_29_iff a b ha hb).2 h⟩
  rw [h]
  decide +kernel

end Quintic056
