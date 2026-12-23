module

public import Toeplitz20.Correct
public import Toeplitz20.Runs0
public import Toeplitz20.Runs1
public import Toeplitz20.Runs2
public import Toeplitz20.Runs3
public import Toeplitz20.Runs4
public import Toeplitz20.Runs5
public import Toeplitz20.Runs6
public import Toeplitz20.Runs7

@[expose] public section

/-!
# The largest determinant of a zero-diagonal symmetric 0/1 Toeplitz matrix of order 20

TheoremDB P2440: determine the largest `|det T|` over all `20 × 20` symmetric Toeplitz matrices `T` whose
diagonal entries are `0` and whose other entries lie in `{0, 1}`. The answer is `23003136`, and exactly one
matrix attains it.
-/

namespace Toeplitz20

open Matrix

/-- `T` is a Toeplitz matrix: the entry depends only on the difference of the indices. -/
def IsToeplitz {R : Type*} {n : ℕ} (T : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j k l : Fin n, (i : ℤ) - (j : ℤ) = (k : ℤ) - (l : ℤ) → T i j = T k l

/-- The `20 × 20` symmetric Toeplitz matrices with zero diagonal and all entries in `{0, 1}`. -/
def Family (R : Type*) [CommRing R] : Set (Matrix (Fin 20) (Fin 20) R) :=
  {T | T.IsSymm ∧ IsToeplitz T ∧ (∀ i, T i i = 0) ∧ ∀ i j, T i j = 0 ∨ T i j = 1}

theorem all_runs (c : ℕ) (hc : c < 256) : run c = true := by
  have h : c < 32 ∨ (32 ≤ c ∧ c < 64) ∨ (64 ≤ c ∧ c < 96) ∨ (96 ≤ c ∧ c < 128) ∨ (128 ≤ c ∧ c < 160) ∨
    (160 ≤ c ∧ c < 192) ∨ (192 ≤ c ∧ c < 224) ∨ (224 ≤ c ∧ c < 256) := by omega
  rcases h with h | h | h | h | h | h | h | h
  · exact runs_0 c (Nat.zero_le c) h
  · exact runs_1 c h.1 h.2
  · exact runs_2 c h.1 h.2
  · exact runs_3 c h.1 h.2
  · exact runs_4 c h.1 h.2
  · exact runs_5 c h.1 h.2
  · exact runs_6 c h.1 h.2
  · exact runs_7 c h.1 h.2

/-- The whole search, for every code `n` of a first row. -/
theorem search (n : ℕ) (hn : n < 2 ^ 19) :
    if n = m0 then (toe (tv n)).det.natAbs = D else (toe (tv n)).det.natAbs < D := by
  have h := run_spec (n / 2 ^ kk) (all_runs _ (by show n / 2 ^ 11 < 256; omega)) (n % 2 ^ kk)
    (Nat.mod_lt _ (by norm_num))
  rwa [Nat.div_add_mod'] at h

theorem toe_mem (n : ℕ) : toe (tv n) ∈ Family ℤ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    show tv n (ad j i) = tv n (ad i j)
    congr 1; unfold ad; omega
  · intro i j k l h
    show tv n (ad i j) = tv n (ad k l)
    congr 1; unfold ad; omega
  · intro i
    show tv n (ad i i) = 0
    have : ad i i = 0 := by unfold ad; omega
    rw [this]; rfl
  · intro i j
    show tv n (ad i j) = 0 ∨ tv n (ad i j) = 1
    unfold tv bi
    split_ifs <;> simp

/-- Every matrix of the family comes from a code below `2 ^ 19`. -/
theorem exists_code {T : Matrix (Fin 20) (Fin 20) ℤ} (hT : T ∈ Family ℤ) : ∃ n < 2 ^ 19, T = toe (tv n) := by
  obtain ⟨hs, ht, hd, h01⟩ := hT
  refine ⟨Nat.ofBits (fun d : Fin 19 => decide (T 0 d.succ = 1)), Nat.ofBits_lt_two_pow _, ?_⟩
  have key : ∀ j : Fin 20, T 0 j = tv (Nat.ofBits (fun d : Fin 19 => decide (T 0 d.succ = 1))) j := by
    intro j
    refine Fin.cases ?_ (fun d => ?_) j
    · exact hd 0
    · show T 0 d.succ = bi (Nat.testBit _ d)
      rw [Nat.testBit_ofBits_lt _ _ d.isLt]
      rcases h01 0 d.succ with h | h
      · simp [h, bi]
      · simp [h, bi]
  ext i j
  show T i j = tv _ (ad i j)
  rcases le_total i j with h | h
  · have h1 : T i j = T 0 ⟨j - i, by omega⟩ := by
      apply ht
      have : (i : ℕ) ≤ j := h
      simp only [Fin.val_zero]
      omega
    have h2 : ad i j = (j : ℕ) - i := by
      have : (i : ℕ) ≤ j := h
      unfold ad; omega
    rw [h1, key, h2]
  · have h1 : T i j = T 0 ⟨i - j, by omega⟩ := by
      rw [← hs.apply i j]
      apply ht
      have : (j : ℕ) ≤ i := h
      simp only [Fin.val_zero]
      omega
    have h2 : ad i j = (i : ℕ) - j := by
      have : (j : ℕ) ≤ i := h
      unfold ad; omega
    rw [h1, key, h2]

theorem abs_eq_iff (z : ℤ) : |z| = 23003136 ↔ z.natAbs = D := by
  rw [Int.abs_eq_natAbs]; exact_mod_cast Iff.rfl

theorem le_and_iff (n : ℕ) (hn : n < 2 ^ 19) :
    |(toe (tv n)).det| ≤ 23003136 ∧ (|(toe (tv n)).det| = 23003136 ↔ n = m0) := by
  have h := search n hn
  rw [abs_eq_iff]
  have hle : |(toe (tv n)).det| ≤ 23003136 ↔ (toe (tv n)).det.natAbs ≤ D := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast Iff.rfl
  rw [hle]
  split_ifs at h with h0
  · exact ⟨h.le, fun _ => h0, fun _ => h⟩
  · exact ⟨h.le, fun h' => absurd h' h.ne, fun h' => absurd h' h0⟩

/-- **Answer to TheoremDB P2440.** The largest `|det T|` is `23003136`. -/
theorem max_abs_det : IsGreatest ((fun T => |T.det|) '' Family ℤ) 23003136 := by
  constructor
  · exact ⟨toe (tv m0), toe_mem m0, (le_and_iff m0 (by norm_num)).2.2 rfl⟩
  · rintro _ ⟨T, hT, rfl⟩
    obtain ⟨n, hn, rfl⟩ := exists_code hT
    exact (le_and_iff n hn).1

/-- The entries `t_1, ..., t_19` of the first row of the maximizing matrix. -/
def best : Fin 19 → ℤ := ![1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1]

theorem toe_row (n : ℕ) (d : Fin 19) : toe (tv n) 0 d.succ = bi (n.testBit d) := by
  show tv n (ad 0 (d + 1)) = _
  have : ad 0 (d + 1) = d + 1 := by unfold ad; omega
  rw [this]
  rfl

/-- A matrix of the family attains the maximum exactly when its first row is `0` followed by `best`. -/
theorem attained_iff {T : Matrix (Fin 20) (Fin 20) ℤ} (hT : T ∈ Family ℤ) :
    |T.det| = 23003136 ↔ ∀ d : Fin 19, T 0 d.succ = best d := by
  obtain ⟨n, hn, rfl⟩ := exists_code hT
  rw [(le_and_iff n hn).2]
  have hb : ∀ d : Fin 19, bi (m0.testBit d) = best d := by decide
  constructor
  · rintro rfl d
    exact (toe_row m0 d).trans (hb d)
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 19
    · have h1 : bi (n.testBit i) = bi (m0.testBit i) :=
        (toe_row n ⟨i, hi⟩).symm.trans ((h ⟨i, hi⟩).trans (hb ⟨i, hi⟩).symm)
      revert h1
      cases n.testBit i <;> cases m0.testBit i <;> simp [bi]
    · have h2 : 2 ^ 19 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (hn.trans_le h2),
        Nat.testBit_lt_two_pow ((by norm_num : m0 < 2 ^ 19).trans_le h2)]

/-- Exactly one matrix attains the maximum. -/
theorem unique_maximizer : ∃! T : Matrix (Fin 20) (Fin 20) ℤ, T ∈ Family ℤ ∧ |T.det| = 23003136 := by
  refine ⟨toe (tv m0), ⟨toe_mem m0, (le_and_iff m0 (by norm_num)).2.2 rfl⟩, ?_⟩
  rintro T ⟨hT, h⟩
  obtain ⟨n, hn, rfl⟩ := exists_code hT
  rw [(le_and_iff n hn).2.1 h]

theorem family_real {T : Matrix (Fin 20) (Fin 20) ℝ} (hT : T ∈ Family ℝ) :
    ∃ Z ∈ Family ℤ, T.det = (Z.det : ℝ) := by
  classical
  obtain ⟨hs, ht, hd, h01⟩ := hT
  let Z : Matrix (Fin 20) (Fin 20) ℤ := Matrix.of fun i j => if T i j = 1 then 1 else 0
  have hZ : T = Z.map (Int.cast : ℤ → ℝ) := by
    ext i j
    rcases h01 i j with h | h <;> simp [Z, h]
  refine ⟨Z, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · ext i j
    show (if T j i = 1 then (1 : ℤ) else 0) = if T i j = 1 then 1 else 0
    rw [hs.apply i j]
  · intro i j k l h
    show (if T i j = 1 then (1 : ℤ) else 0) = if T k l = 1 then 1 else 0
    rw [ht i j k l h]
  · intro i
    show (if T i i = 1 then (1 : ℤ) else 0) = 0
    simp [hd i]
  · intro i j
    show (if T i j = 1 then (1 : ℤ) else 0) = 0 ∨ (if T i j = 1 then (1 : ℤ) else 0) = 1
    split_ifs <;> simp
  · conv_lhs => rw [hZ]
    exact (Int.cast_det Z).symm

/-- The same answer for matrices with real entries. -/
theorem max_abs_det_real : IsGreatest ((fun T => |T.det|) '' Family ℝ) 23003136 := by
  constructor
  · obtain ⟨T, ⟨hs, ht, hd, h01⟩, h⟩ := max_abs_det.1
    refine ⟨T.map (Int.cast : ℤ → ℝ), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · ext i j; simp [hs.apply i j]
    · intro i j k l hh; simp [ht i j k l hh]
    · intro i; simp [hd i]
    · intro i j; rcases h01 i j with h' | h' <;> simp [h']
    · show |(T.map (Int.cast : ℤ → ℝ)).det| = _
      rw [← Int.cast_det T, ← Int.cast_abs]
      exact_mod_cast h
  · rintro _ ⟨T, hT, rfl⟩
    obtain ⟨Z, hZ, h⟩ := family_real hT
    show |T.det| ≤ _
    rw [h, ← Int.cast_abs]
    exact_mod_cast max_abs_det.2 ⟨Z, hZ, rfl⟩

end Toeplitz20

#print axioms Toeplitz20.max_abs_det
#print axioms Toeplitz20.max_abs_det_real
#print axioms Toeplitz20.attained_iff
#print axioms Toeplitz20.unique_maximizer
