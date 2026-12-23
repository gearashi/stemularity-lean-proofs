/-
Rank counts of symmetric matrices over a finite field are strictly log-concave.

Problem (TheoremDB P2598): for 1 <= n <= 50 let R(n,r) be the number of symmetric n x n
matrices over F_2 of rank r (diagonal entries unrestricted, rank taken over F_2).
Is (R(n,0), ..., R(n,n)) log-concave for every such n?

Answer proved here: yes, strictly, for every n and over every finite field.

Nothing is assumed: the counts are cardinalities of sets of matrices, the rank is Mathlib's
`Matrix.rank`, and the counting formula (F. J. MacWilliams 1969, Theorem 2) is proved, not quoted.

Route: write a symmetric matrix of size n+1 as a symmetric matrix `M` of size n with a new first
row and column `v` and a corner `a`.  If `v` is outside the column space of `M` the rank goes up
by 2.  If `v = M x`, the rank stays for exactly one `a` and goes up by 1 for all others.  This gives
a recursion in n, the recursion gives the quotients of neighbouring counts, and the quotients
decrease.
-/
module

public import Mathlib

@[expose] public section

open Matrix Module

namespace SymmetricRank

/-- The number of symmetric `n × n` matrices over `K` of rank `r`. -/
noncomputable def rankCount (K : Type*) [Field K] (n r : ℕ) : ℕ :=
  Nat.card {M : Matrix (Fin n) (Fin n) K // M.IsSymm ∧ M.rank = r}

section Rank

variable {K : Type*} [Field K]

/-- `A` with an extra first column `c`. -/
def consCol {m : Type*} {n : ℕ} (c : m → K) (A : Matrix m (Fin n) K) : Matrix m (Fin (n + 1)) K :=
  Matrix.of fun i => Fin.cons (c i) (A i)

/-- `A` with an extra first row `v`. -/
def consRow {n : Type*} {m : ℕ} (v : n → K) (A : Matrix (Fin m) n K) : Matrix (Fin (m + 1)) n K :=
  Matrix.of (Fin.cons v A : Fin (m + 1) → n → K)

/-- The symmetric border of `M` by the corner `a` and the vector `v`. -/
def border {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (v : Fin n → K) (a : K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  consCol (Fin.cons a v : Fin (n + 1) → K) (consRow v M)

omit [Field K] in
@[simp] lemma border_zero_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (v : Fin n → K) (a : K) :
    border M v a 0 0 = a := rfl

omit [Field K] in
@[simp] lemma border_zero_succ {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (v : Fin n → K) (a : K)
    (j : Fin n) : border M v a 0 j.succ = v j := rfl

omit [Field K] in
@[simp] lemma border_succ_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (v : Fin n → K) (a : K)
    (i : Fin n) : border M v a i.succ 0 = v i := rfl

omit [Field K] in
@[simp] lemma border_succ_succ {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (v : Fin n → K) (a : K)
    (i j : Fin n) : border M v a i.succ j.succ = M i j := rfl

lemma range_consCol {m : Type*} [Fintype m] {n : ℕ} (c : m → K) (A : Matrix m (Fin n) K) :
    LinearMap.range (consCol c A).mulVecLin
      = LinearMap.range A.mulVecLin ⊔ Submodule.span K {c} := by
  rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin, sup_comm, ← Submodule.span_insert]
  congr 1
  ext w
  simp only [Set.mem_range, Set.mem_insert_iff, Fin.exists_fin_succ]
  constructor
  · rintro (h | ⟨i, h⟩)
    · left; rw [← h]; ext j; simp [consCol, Matrix.col]
    · right; exact ⟨i, by rw [← h]; ext j; simp [consCol, Matrix.col]⟩
  · rintro (h | ⟨i, h⟩)
    · left; rw [h]; ext j; simp [consCol, Matrix.col]
    · right; exact ⟨i, by rw [← h]; ext j; simp [consCol, Matrix.col]⟩

lemma rank_consCol_of_mem {m : Type*} [Fintype m] {n : ℕ} {c : m → K} {A : Matrix m (Fin n) K}
    (h : c ∈ LinearMap.range A.mulVecLin) : (consCol c A).rank = A.rank := by
  have : LinearMap.range (consCol c A).mulVecLin = LinearMap.range A.mulVecLin := by
    rw [range_consCol, sup_eq_left, Submodule.span_singleton_le_iff_mem]; exact h
  rw [← Matrix.finrank_range_mulVecLin, this, Matrix.finrank_range_mulVecLin]

lemma rank_consCol_of_notMem {m : Type*} [Fintype m] {n : ℕ} {c : m → K} {A : Matrix m (Fin n) K}
    (h : c ∉ LinearMap.range A.mulVecLin) : (consCol c A).rank = A.rank + 1 := by
  rw [← Matrix.finrank_range_mulVecLin, range_consCol, Submodule.finrank_sup_span_singleton h,
    Matrix.finrank_range_mulVecLin]

omit [Field K] in
lemma transpose_consRow {n : ℕ} (v : Fin n → K) {M : Matrix (Fin n) (Fin n) K} (hM : M.IsSymm) :
    (consRow v M)ᵀ = consCol v M := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · exact hM.apply i j

lemma rank_consRow {n : ℕ} (v : Fin n → K) {M : Matrix (Fin n) (Fin n) K} (hM : M.IsSymm) :
    (consRow v M).rank = (consCol v M).rank := by
  rw [← transpose_consRow v hM, Matrix.rank_transpose]

lemma cons_mem_range_iff {n : ℕ} (v : Fin n → K) (a : K) (M : Matrix (Fin n) (Fin n) K) :
    (Fin.cons a v : Fin (n + 1) → K) ∈ LinearMap.range (consRow v M).mulVecLin
      ↔ ∃ y, v ⬝ᵥ y = a ∧ M *ᵥ y = v := by
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
  refine exists_congr fun y => ?_
  constructor
  · intro h
    exact ⟨congrFun h 0, funext fun i => congrFun h i.succ⟩
  · rintro ⟨h1, h2⟩
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact h1
    · exact congrFun h2 i

/-- New vector outside the column space: the rank goes up by two, whatever the corner is. -/
lemma rank_border_of_notMem {n : ℕ} {M : Matrix (Fin n) (Fin n) K} (hM : M.IsSymm)
    {v : Fin n → K} (hv : v ∉ LinearMap.range M.mulVecLin) (a : K) :
    (border M v a).rank = M.rank + 2 := by
  rw [border, rank_consCol_of_notMem, rank_consRow v hM, rank_consCol_of_notMem hv]
  rw [cons_mem_range_iff]
  rintro ⟨y, -, hy⟩
  exact hv ⟨y, hy⟩

/-- New vector `v = M x`: the rank stays exactly for the corner `a = v ⬝ᵥ x`. -/
lemma rank_border_of_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) K} (hM : M.IsSymm)
    {v x : Fin n → K} (hx : M *ᵥ x = v) [DecidableEq K] (a : K) :
    (border M v a).rank = if a = v ⬝ᵥ x then M.rank else M.rank + 1 := by
  have hv : v ∈ LinearMap.range M.mulVecLin := ⟨x, hx⟩
  have key : ∀ y, M *ᵥ y = v → v ⬝ᵥ y = v ⬝ᵥ x := by
    intro y hy
    calc v ⬝ᵥ y = (M *ᵥ x) ⬝ᵥ y := by rw [hx]
      _ = x ⬝ᵥ (M *ᵥ y) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq]
      _ = v ⬝ᵥ x := by rw [hy, dotProduct_comm]
  split_ifs with h
  · rw [border, rank_consCol_of_mem, rank_consRow v hM, rank_consCol_of_mem hv]
    rw [cons_mem_range_iff]
    exact ⟨x, h.symm, hx⟩
  · rw [border, rank_consCol_of_notMem, rank_consRow v hM, rank_consCol_of_mem hv]
    rw [cons_mem_range_iff]
    rintro ⟨y, h1, h2⟩
    exact h (by rw [← h1, key y h2])

end Rank

section Recursion

variable (K : Type*) [Field K]

/-- Symmetric matrices of size `n`. -/
abbrev Sym (n : ℕ) := {M : Matrix (Fin n) (Fin n) K // M.IsSymm}

omit [Field K] in
lemma border_isSymm {n : ℕ} {M : Matrix (Fin n) (Fin n) K} (hM : M.IsSymm) (v : Fin n → K) (a : K) :
    (border M v a).IsSymm := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · rfl
  · rfl
  · simpa using hM.apply i j

/-- A symmetric matrix of size `n + 1` is a symmetric matrix of size `n` with a border. -/
def borderEquiv (n : ℕ) : Sym K n × (Fin n → K) × K ≃ Sym K (n + 1) where
  toFun p := ⟨border p.1.1 p.2.1 p.2.2, border_isSymm K p.1.2 _ _⟩
  invFun M := (⟨M.1.submatrix Fin.succ Fin.succ, M.2.submatrix _⟩, fun i => M.1 0 i.succ, M.1 0 0)
  left_inv := by
    rintro ⟨⟨M, hM⟩, v, a⟩
    refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ ?_)
    · ext i j; simp
    · ext i; simp
    · simp
  right_inv := by
    rintro ⟨M, hM⟩
    refine Subtype.ext ?_
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simp
    · simpa using hM.apply i.succ 0
    · simp

variable [Fintype K] [DecidableEq K]

open Classical in
lemma rankCount_eq_sum (n r : ℕ) :
    (rankCount K n r : ℚ) = ∑ M : Sym K n, if M.1.rank = r then 1 else 0 := by
  rw [Finset.sum_boole, rankCount, Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun M : Matrix (Fin n) (Fin n) K => M.IsSymm) (fun M => M.rank = r)).symm,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

open Classical in
/-- For a fixed `M` of size `n`, how many borders give rank `r`. -/
lemma sum_border {n : ℕ} (M : Sym K n) (r : ℕ) :
    (∑ p : (Fin n → K) × K, if (border M.1 p.1 p.2).rank = r then (1 : ℚ) else 0)
      = (Fintype.card K : ℚ) ^ M.1.rank * ((if M.1.rank = r then 1 else 0)
          + ((Fintype.card K : ℚ) - 1) * (if M.1.rank + 1 = r then 1 else 0))
        + ((Fintype.card K : ℚ) ^ n - (Fintype.card K : ℚ) ^ M.1.rank)
          * ((Fintype.card K : ℚ) * (if M.1.rank + 2 = r then 1 else 0)) := by
  obtain ⟨M, hM⟩ := M
  simp only
  set q : ℚ := (Fintype.card K : ℚ) with hq
  set W := LinearMap.range M.mulVecLin with hW
  have hin : ∀ v ∈ W, (∑ a : K, if (border M v a).rank = r then (1 : ℚ) else 0)
      = (if M.rank = r then 1 else 0) + (q - 1) * (if M.rank + 1 = r then 1 else 0) := by
    rintro v ⟨x, hx⟩
    have hx : M *ᵥ x = v := hx
    simp only [rank_border_of_eq hM hx]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (v ⬝ᵥ x)), ite_eq_left rfl]
    congr 1
    rw [Finset.sum_congr rfl (g := fun _ => if M.rank + 1 = r then (1 : ℚ) else 0)]
    · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    · intro a ha
      rw [ite_eq_right (Finset.ne_of_mem_erase ha)]
  have hout : ∀ v, v ∉ W → (∑ a : K, if (border M v a).rank = r then (1 : ℚ) else 0)
      = q * (if M.rank + 2 = r then 1 else 0) := by
    intro v hv
    simp only [rank_border_of_notMem hM hv]
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hcW : ((Finset.univ.filter fun v : Fin n → K => v ∈ W).card : ℚ) = q ^ M.rank := by
    rw [← Fintype.card_subtype]
    have : Fintype.card {v // v ∈ W} = Fintype.card K ^ finrank K W :=
      Module.card_eq_pow_finrank (K := K) (V := W)
    rw [this, hq, ← Matrix.finrank_range_mulVecLin]; push_cast; rfl
  have hcW' : ((Finset.univ.filter fun v : Fin n → K => ¬ v ∈ W).card : ℚ)
      = q ^ n - q ^ M.rank := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n → K)))
      (fun v => v ∈ W)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h
    have h' : ((Finset.univ.filter fun v : Fin n → K => v ∈ W).card : ℚ)
        + ((Finset.univ.filter fun v : Fin n → K => ¬ v ∈ W).card : ℚ) = q ^ n := by
      rw [hq]; exact_mod_cast h
    rw [hcW] at h'; linarith
  rw [Fintype.sum_prod_type, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => v ∈ W),
    Finset.sum_congr rfl (fun v hv => hin v (Finset.mem_filter.mp hv).2),
    Finset.sum_congr rfl (fun v hv => hout v (Finset.mem_filter.mp hv).2),
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcW, hcW']

open Classical in
lemma rankCount_succ_eq_sum (n r : ℕ) :
    (rankCount K (n + 1) r : ℚ) = ∑ M : Sym K n,
      ((Fintype.card K : ℚ) ^ M.1.rank * ((if M.1.rank = r then 1 else 0)
          + ((Fintype.card K : ℚ) - 1) * (if M.1.rank + 1 = r then 1 else 0))
        + ((Fintype.card K : ℚ) ^ n - (Fintype.card K : ℚ) ^ M.1.rank)
          * ((Fintype.card K : ℚ) * (if M.1.rank + 2 = r then 1 else 0))) := by
  rw [rankCount_eq_sum, ← (borderEquiv K n).sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun M _ => sum_border K M r

lemma rankCount_succ_zero (n : ℕ) : (rankCount K (n + 1) 0 : ℚ) = rankCount K n 0 := by
  classical
  rw [rankCount_succ_eq_sum, rankCount_eq_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  by_cases h : M.1.rank = 0 <;> simp [h]

lemma rankCount_succ_one (n : ℕ) : (rankCount K (n + 1) 1 : ℚ)
    = Fintype.card K * rankCount K n 1 + ((Fintype.card K : ℚ) - 1) * rankCount K n 0 := by
  classical
  rw [rankCount_succ_eq_sum, rankCount_eq_sum, rankCount_eq_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun M _ => ?_
  rcases Nat.lt_trichotomy M.1.rank 1 with h | h | h
  · have h : M.1.rank = 0 := by omega
    simp [h]
  · simp [h]
  · have h0 : M.1.rank ≠ 0 := by omega
    have h1 : M.1.rank ≠ 1 := by omega
    simp [h0, h1]

/-- The bordering recursion. -/
lemma rankCount_succ_add_two (n r : ℕ) : (rankCount K (n + 1) (r + 2) : ℚ)
    = (Fintype.card K : ℚ) ^ (r + 2) * rankCount K n (r + 2)
      + ((Fintype.card K : ℚ) - 1) * (Fintype.card K : ℚ) ^ (r + 1) * rankCount K n (r + 1)
      + Fintype.card K * ((Fintype.card K : ℚ) ^ n - (Fintype.card K : ℚ) ^ r)
        * rankCount K n r := by
  classical
  rw [rankCount_succ_eq_sum, rankCount_eq_sum, rankCount_eq_sum, rankCount_eq_sum,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun M _ => ?_
  by_cases h0 : M.1.rank = r
  · simp [h0]; ring
  by_cases h1 : M.1.rank = r + 1
  · simp [h1]; ring
  by_cases h2 : M.1.rank = r + 2
  · simp [h2]
  · have h1' : M.1.rank + 1 ≠ r + 2 := by omega
    have h2' : M.1.rank + 2 ≠ r + 2 := by omega
    simp [h0, h1, h2]

omit [Fintype K] [DecidableEq K] in
lemma rankCount_eq_zero {n r : ℕ} (h : n < r) : rankCount K n r = 0 := by
  rw [rankCount]
  have : IsEmpty {M : Matrix (Fin n) (Fin n) K // M.IsSymm ∧ M.rank = r} := by
    refine ⟨fun ⟨M, _, hr⟩ => ?_⟩
    have := M.rank_le_width
    omega
  exact Nat.card_of_isEmpty

omit [Fintype K] [DecidableEq K] in
lemma rankCount_zero_zero : rankCount K 0 0 = 1 := by
  rw [rankCount, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩, ⟨⟨0, ?_, ?_⟩⟩⟩
  · exact Matrix.isSymm_zero
  · simp

end Recursion

section Quotients

variable (K : Type*) [Field K] [Fintype K]

lemma two_le_card : (2 : ℚ) ≤ Fintype.card K := by
  exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card K)

/-- The quotients of neighbouring rank counts, written without division. -/
theorem rankCount_quotients (n : ℕ) : ∀ s : ℕ,
    (rankCount K n (2 * s + 1) : ℚ) * (Fintype.card K : ℚ) ^ (2 * s)
        = ((Fintype.card K : ℚ) ^ n - (Fintype.card K : ℚ) ^ (2 * s)) * rankCount K n (2 * s) ∧
    (rankCount K n (2 * s + 2) : ℚ) * ((Fintype.card K : ℚ) ^ (2 * s + 2) - 1)
        = Fintype.card K * ((Fintype.card K : ℚ) ^ n - (Fintype.card K : ℚ) ^ (2 * s + 1))
          * rankCount K n (2 * s + 1) := by
  classical
  have hq := two_le_card K
  induction n with
  | zero =>
    intro s
    have h1 : rankCount K 0 (2 * s + 1) = 0 := rankCount_eq_zero K (by omega)
    have h2 : rankCount K 0 (2 * s + 2) = 0 := rankCount_eq_zero K (by omega)
    rw [h1, h2]
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    · rw [rankCount_eq_zero K (by omega : 0 < 2 * s)]; simp
  | succ n ih =>
    set q : ℚ := (Fintype.card K : ℚ)
    set X : ℚ := q ^ n with hX
    have hq0 : q ≠ 0 := by linarith
    intro s
    cases s with
    | zero =>
      obtain ⟨a1, a2⟩ := ih 0
      simp only [Nat.mul_zero, Nat.zero_add, pow_zero, mul_one, pow_one] at a1 a2 ⊢
      have r2 := rankCount_succ_add_two K n 0
      simp only [Nat.zero_add, pow_zero, pow_one] at r2
      have hd : q ^ 2 - 1 ≠ 0 := by nlinarith
      have a2' : (rankCount K n 2 : ℚ) = q * (X - q) * rankCount K n 1 / (q ^ 2 - 1) := by
        rw [eq_div_iff hd, a2]
      rw [rankCount_succ_zero, rankCount_succ_one, r2, a2', a1, pow_succ]
      constructor
      · ring
      · field_simp; ring
    | succ t =>
      obtain ⟨a1, a2⟩ := ih t
      obtain ⟨a3, a4⟩ := ih (t + 1)
      have e0 : 2 * (t + 1) = 2 * t + 2 := by ring
      rw [e0] at a3 a4 ⊢
      set Y : ℚ := q ^ (2 * t) with hY
      have hY1 : 1 ≤ Y := one_le_pow₀ (by linarith)
      have hY0 : Y ≠ 0 := by linarith
      have p1 : q ^ (2 * t + 1) = q * Y := by rw [hY]; ring
      have p2 : q ^ (2 * t + 2) = q ^ 2 * Y := by rw [hY]; ring
      have p3 : q ^ (2 * t + 2 + 1) = q ^ 3 * Y := by rw [hY]; ring
      have p4 : q ^ (2 * t + 2 + 2) = q ^ 4 * Y := by rw [hY]; ring
      have r2 := rankCount_succ_add_two K n (2 * t)
      have r3 := rankCount_succ_add_two K n (2 * t + 1)
      have r4 := rankCount_succ_add_two K n (2 * t + 2)
      have e3 : 2 * t + 1 + 2 = 2 * t + 2 + 1 := by ring
      have e2 : 2 * t + 1 + 1 = 2 * t + 2 := by ring
      rw [e3, e2] at r3
      change _ = q ^ (2 * t + 2) * _ + (q - 1) * q ^ (2 * t + 1) * _ + q * (X - Y) * _ at r2
      change _ = q ^ (2 * t + 2 + 1) * _ + (q - 1) * q ^ (2 * t + 2) * _
        + q * (X - q ^ (2 * t + 1)) * _ at r3
      change _ = q ^ (2 * t + 2 + 2) * _ + (q - 1) * q ^ (2 * t + 2 + 1) * _
        + q * (X - q ^ (2 * t + 2)) * _ at r4
      rw [p1] at a2 r2 r3
      rw [p2] at a2 a3 r2 r3 r4
      rw [p3] at a4 r3 r4
      rw [p4] at a4 r4
      rw [p2, p3, p4, r2, r3, r4, pow_succ q n, ← hX]
      have hd2 : q ^ 2 * Y - 1 ≠ 0 := by nlinarith
      have hd4 : q ^ 4 * Y - 1 ≠ 0 := by
        have h4 : (4 : ℚ) ≤ q ^ 2 := by nlinarith
        have h16 : (4 : ℚ) ≤ q ^ 4 := by nlinarith [sq_nonneg (q ^ 2)]
        nlinarith
      have b1 : (rankCount K n (2 * t + 1) : ℚ) = (X - Y) * rankCount K n (2 * t) / Y := by
        rw [eq_div_iff hY0, a1]
      have b2 : (rankCount K n (2 * t + 2) : ℚ)
          = q * (X - q * Y) * rankCount K n (2 * t + 1) / (q ^ 2 * Y - 1) := by
        rw [eq_div_iff hd2, a2]
      have b3 : (rankCount K n (2 * t + 2 + 1) : ℚ)
          = (X - q ^ 2 * Y) * rankCount K n (2 * t + 2) / (q ^ 2 * Y) := by
        rw [eq_div_iff (by positivity), a3]
      have b4 : (rankCount K n (2 * t + 2 + 2) : ℚ)
          = q * (X - q ^ 3 * Y) * rankCount K n (2 * t + 2 + 1) / (q ^ 4 * Y - 1) := by
        rw [eq_div_iff hd4, a4]
      rw [b4, b3, b2, b1]
      constructor
      · field_simp; ring
      · field_simp; ring

/-- There are symmetric matrices of every rank `r ≤ n`. -/
theorem rankCount_pos {n : ℕ} : ∀ {r : ℕ}, r ≤ n → 0 < rankCount K n r := by
  have hq := two_le_card K
  have hq1 : (1 : ℚ) < Fintype.card K := by linarith
  intro r
  induction r with
  | zero =>
    intro _
    rw [rankCount, Nat.card_pos_iff]
    exact ⟨⟨⟨0, Matrix.isSymm_zero, by simp⟩⟩, inferInstance⟩
  | succ r ih =>
    intro hr
    have hp : (0 : ℚ) < rankCount K n r := by exact_mod_cast ih (by omega)
    have hX : (Fintype.card K : ℚ) ^ r < (Fintype.card K : ℚ) ^ n :=
      pow_lt_pow_right₀ hq1 (by omega)
    have hgoal : (0 : ℚ) < rankCount K n (r + 1) := by
      rcases Nat.even_or_odd' r with ⟨s, rfl | rfl⟩
      · have h := (rankCount_quotients K n s).1
        have : (0 : ℚ) < rankCount K n (2 * s + 1) * (Fintype.card K : ℚ) ^ (2 * s) := by
          rw [h]; exact mul_pos (by linarith) hp
        exact pos_of_mul_pos_left this (by positivity)
      · have h := (rankCount_quotients K n s).2
        have h1 : (1 : ℚ) < (Fintype.card K : ℚ) ^ (2 * s + 2) := one_lt_pow₀ hq1 (by omega)
        have : (0 : ℚ) < rankCount K n (2 * s + 2) * ((Fintype.card K : ℚ) ^ (2 * s + 2) - 1) := by
          rw [h]; exact mul_pos (mul_pos (by linarith) (by linarith)) hp
        exact pos_of_mul_pos_left this (by linarith)
    exact_mod_cast hgoal

/-- **Strict log-concavity**, for every finite field and every size.  At the last index `r = n`
the right neighbour `rankCount K n (n + 1)` is `0`. -/
theorem rankCount_strict_logConcave {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    rankCount K n (r - 1) * rankCount K n (r + 1) < rankCount K n r ^ 2 := by
  have hq := two_le_card K
  have hq1 : (1 : ℚ) < Fintype.card K := by linarith
  have hpos := rankCount_pos K hrn
  rcases hrn.eq_or_lt with rfl | hlt
  · rw [rankCount_eq_zero K (Nat.lt_succ_self r)]; simpa using pow_pos hpos 2
  have hcpos : (0 : ℚ) < rankCount K n r := by exact_mod_cast hpos
  suffices h : (rankCount K n (r - 1) : ℚ) * rankCount K n (r + 1) < (rankCount K n r : ℚ) ^ 2 by
    exact_mod_cast h
  have hX : (Fintype.card K : ℚ) ^ (r + 1) ≤ (Fintype.card K : ℚ) ^ n :=
    pow_le_pow_right₀ hq1.le (by omega)
  set q : ℚ := (Fintype.card K : ℚ)
  set X : ℚ := q ^ n
  rcases Nat.even_or_odd' r with ⟨s, rfl | rfl⟩
  · -- `r = 2 t + 2`
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    have a2 := (rankCount_quotients K n t).2
    have a3 := (rankCount_quotients K n (t + 1)).1
    have e0 : 2 * (t + 1) = 2 * t + 2 := by ring
    have e1 : 2 * t + 2 - 1 = 2 * t + 1 := by omega
    rw [e0] at a3 hcpos hX ⊢
    rw [e1]
    change _ * (q ^ (2 * t + 2) - 1) = q * (X - q ^ (2 * t + 1)) * _ at a2
    change _ * q ^ (2 * t + 2) = (X - q ^ (2 * t + 2)) * _ at a3
    have hY1 : (1 : ℚ) ≤ q ^ (2 * t) := one_le_pow₀ hq1.le
    have p1 : q ^ (2 * t + 1) = q * q ^ (2 * t) := by ring
    have p2 : q ^ (2 * t + 2) = q ^ 2 * q ^ (2 * t) := by ring
    have p3 : q ^ (2 * t + 2 + 1) = q ^ 3 * q ^ (2 * t) := by ring
    rw [p1, p2] at a2
    rw [p2] at a3
    rw [p3] at hX
    set Y : ℚ := q ^ (2 * t)
    set A : ℚ := (rankCount K n (2 * t + 1) : ℚ)
    set B : ℚ := (rankCount K n (2 * t + 2) : ℚ)
    set C : ℚ := (rankCount K n (2 * t + 2 + 1) : ℚ)
    have hYpos : 0 < Y := by linarith
    have hq2 : (4 : ℚ) ≤ q ^ 2 := by nlinarith
    have hd2 : 0 < q ^ 2 * Y - 1 := by nlinarith
    have hq3 : q ^ 2 * Y ≤ q ^ 3 * Y := by
      have : q ^ 2 * 1 ≤ q ^ 2 * q := by nlinarith
      nlinarith
    have hXY : q * Y < X := by nlinarith
    have hu : 0 < q * (X - q * Y) := mul_pos (by linarith) (by linarith)
    have hA : A = (q ^ 2 * Y - 1) * B / (q * (X - q * Y)) := by
      rw [eq_div_iff hu.ne']; linarith
    have hC : C = (X - q ^ 2 * Y) * B / (q ^ 2 * Y) := by
      rw [eq_div_iff (by positivity), a3]
    have hlin : (q ^ 2 * Y - 1) * (X - q ^ 2 * Y) < q * (X - q * Y) * (q ^ 2 * Y) := by
      have h1 : 0 ≤ (q - 1) * (q ^ 2 * Y * X) := by
        have : 0 < X := by nlinarith
        exact mul_nonneg (by linarith) (by positivity)
      nlinarith
    rw [hA, hC, div_mul_div_comm, div_lt_iff₀ (by positivity)]
    have hB2 : 0 < B ^ 2 := by positivity
    calc (q ^ 2 * Y - 1) * B * ((X - q ^ 2 * Y) * B)
        = (q ^ 2 * Y - 1) * (X - q ^ 2 * Y) * B ^ 2 := by ring
      _ < q * (X - q * Y) * (q ^ 2 * Y) * B ^ 2 := mul_lt_mul_of_pos_right hlin hB2
      _ = B ^ 2 * (q * (X - q * Y) * (q ^ 2 * Y)) := by ring
  · -- `r = 2 s + 1`
    obtain ⟨a1, a2⟩ := rankCount_quotients K n s
    have e1 : 2 * s + 1 - 1 = 2 * s := by omega
    have e2 : 2 * s + 1 + 1 = 2 * s + 2 := by ring
    rw [e2] at hX ⊢
    rw [e1]
    change _ * q ^ (2 * s) = (X - q ^ (2 * s)) * _ at a1
    change _ * (q ^ (2 * s + 2) - 1) = q * (X - q ^ (2 * s + 1)) * _ at a2
    have hY1 : (1 : ℚ) ≤ q ^ (2 * s) := one_le_pow₀ hq1.le
    have p1 : q ^ (2 * s + 1) = q * q ^ (2 * s) := by ring
    have p2 : q ^ (2 * s + 2) = q ^ 2 * q ^ (2 * s) := by ring
    rw [p1, p2] at a2
    rw [p2] at hX
    set Y : ℚ := q ^ (2 * s)
    set A : ℚ := (rankCount K n (2 * s) : ℚ)
    set B : ℚ := (rankCount K n (2 * s + 1) : ℚ)
    set C : ℚ := (rankCount K n (2 * s + 2) : ℚ)
    have hYpos : 0 < Y := by linarith
    have hq2 : (4 : ℚ) ≤ q ^ 2 := by nlinarith
    have hd2 : 0 < q ^ 2 * Y - 1 := by nlinarith
    have hXY : 0 < X - Y := by nlinarith
    have hXpos : 0 < X := by linarith
    have hA : A = Y * B / (X - Y) := by
      rw [eq_div_iff hXY.ne']; linarith
    have hC : C = q * (X - q * Y) * B / (q ^ 2 * Y - 1) := by
      rw [eq_div_iff hd2.ne', a2]
    have hlin : Y * (q * (X - q * Y)) < (X - Y) * (q ^ 2 * Y - 1) := by
      have h1 : X * 1 ≤ X * ((q ^ 2 - q) * Y) := by
        apply mul_le_mul_of_nonneg_left _ hXpos.le
        nlinarith
      nlinarith
    rw [hA, hC, div_mul_div_comm, div_lt_iff₀ (by positivity)]
    have hB2 : 0 < B ^ 2 := by positivity
    calc Y * B * (q * (X - q * Y) * B)
        = Y * (q * (X - q * Y)) * B ^ 2 := by ring
      _ < (X - Y) * (q ^ 2 * Y - 1) * B ^ 2 := mul_lt_mul_of_pos_right hlin hB2
      _ = B ^ 2 * ((X - Y) * (q ^ 2 * Y - 1)) := by ring

/-- MacWilliams' formula for the rank counts, valid over every finite field, even `q` included. -/
theorem rankCount_formula (n r : ℕ) :
    (rankCount K n r : ℚ)
      = (∏ i ∈ Finset.range (r / 2),
          (Fintype.card K : ℚ) ^ (2 * (i + 1)) / ((Fintype.card K : ℚ) ^ (2 * (i + 1)) - 1))
        * ∏ i ∈ Finset.range r,
            ((Fintype.card K : ℚ) ^ n / (Fintype.card K : ℚ) ^ i - 1) := by
  have hq := two_le_card K
  have hq1 : (1 : ℚ) < Fintype.card K := by linarith
  have hq0 : (Fintype.card K : ℚ) ≠ 0 := by linarith
  have h0 : ∀ n, rankCount K n 0 = 1 := by
    intro n
    classical
    induction n with
    | zero => exact rankCount_zero_zero K
    | succ n ih => have := rankCount_succ_zero K n; rw [ih] at this; exact_mod_cast this
  induction r with
  | zero => simp [h0]
  | succ r ih =>
    rw [Finset.prod_range_succ _ r]
    rcases Nat.even_or_odd' r with ⟨s, rfl | rfl⟩
    · have h := (rankCount_quotients K n s).1
      have d1 : (2 * s + 1) / 2 = s := by omega
      have d0 : 2 * s / 2 = s := by omega
      rw [d0] at ih
      rw [d1, ← mul_assoc, ← ih]
      have hp : (Fintype.card K : ℚ) ^ (2 * s) ≠ 0 := pow_ne_zero _ hq0
      field_simp
      linarith
    · have h := (rankCount_quotients K n s).2
      have d1 : (2 * s + 1 + 1) / 2 = s + 1 := by omega
      have d0 : (2 * s + 1) / 2 = s := by omega
      rw [d0] at ih
      have hd : (Fintype.card K : ℚ) ^ (2 * s + 2) - 1 ≠ 0 := by
        have : (1 : ℚ) < (Fintype.card K : ℚ) ^ (2 * s + 2) := one_lt_pow₀ hq1 (by omega)
        linarith
      have hp : (Fintype.card K : ℚ) ^ (2 * s + 1) ≠ 0 := pow_ne_zero _ hq0
      have e : 2 * (s + 1) = 2 * s + 2 := by ring
      have e2 : 2 * s + 1 + 1 = 2 * s + 2 := by ring
      rw [d1, Finset.prod_range_succ _ s, e, e2]
      have : (rankCount K n (2 * s + 2) : ℚ)
          = rankCount K n (2 * s + 1) * ((Fintype.card K : ℚ) ^ (2 * s + 2)
            / ((Fintype.card K : ℚ) ^ (2 * s + 2) - 1)
            * ((Fintype.card K : ℚ) ^ n / (Fintype.card K : ℚ) ^ (2 * s + 1) - 1)) := by
        have hs : (Fintype.card K : ℚ) ^ (2 * s + 2)
            = Fintype.card K * (Fintype.card K : ℚ) ^ (2 * s + 1) := by ring
        have h2 : (rankCount K n (2 * s + 2) : ℚ)
            = Fintype.card K * ((Fintype.card K : ℚ) ^ n - (Fintype.card K : ℚ) ^ (2 * s + 1))
              * rankCount K n (2 * s + 1) / ((Fintype.card K : ℚ) ^ (2 * s + 2) - 1) := by
          rw [eq_div_iff hd, h]
        rw [h2, div_sub_one hp, hs]
        rw [hs] at hd
        field_simp
      rw [this, ih]; ring

end Quotients

/-- **TheoremDB P2598**, answered yes with strict inequalities: for `1 ≤ n ≤ 50` the numbers of
symmetric `n × n` matrices over the field with two elements of rank `0, 1, …, n` satisfy
`R(n,r-1) R(n,r+1) < R(n,r)^2` at every inner index. -/
theorem theoremDB_P2598 (n : ℕ) (_ : 1 ≤ n) (_ : n ≤ 50) (r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n - 1) :
    Nat.card {M : Matrix (Fin n) (Fin n) (ZMod 2) // M.IsSymm ∧ M.rank = r - 1}
      * Nat.card {M : Matrix (Fin n) (Fin n) (ZMod 2) // M.IsSymm ∧ M.rank = r + 1}
      < Nat.card {M : Matrix (Fin n) (Fin n) (ZMod 2) // M.IsSymm ∧ M.rank = r} ^ 2 :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rankCount_strict_logConcave (ZMod 2) hr (by omega)

/-- The same for every size, not only up to 50. -/
theorem symmetric_binary_strict_logConcave (n r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n) :
    rankCount (ZMod 2) n (r - 1) * rankCount (ZMod 2) n (r + 1) < rankCount (ZMod 2) n r ^ 2 :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rankCount_strict_logConcave (ZMod 2) hr hrn

/-- All the counts in range are positive, so the sequence has no internal zeros. -/
theorem symmetric_binary_pos (n r : ℕ) (hrn : r ≤ n) : 0 < rankCount (ZMod 2) n r :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rankCount_pos (ZMod 2) hrn

/-- Sanity check against the exhaustive count: 4340 symmetric `5 × 5` matrices have rank 3. -/
theorem rankCount_two_five_three : rankCount (ZMod 2) 5 3 = 4340 := by
  have h : (rankCount (ZMod 2) 5 3 : ℚ) = 4340 := by
    rw [rankCount_formula, ZMod.card]
    norm_num [Finset.prod_range_succ]
  exact_mod_cast h

end SymmetricRank

#print axioms SymmetricRank.theoremDB_P2598
#print axioms SymmetricRank.rankCount_strict_logConcave
#print axioms SymmetricRank.rankCount_formula
#print axioms SymmetricRank.symmetric_binary_pos
#print axioms SymmetricRank.symmetric_binary_strict_logConcave
#print axioms SymmetricRank.rankCount_two_five_three
