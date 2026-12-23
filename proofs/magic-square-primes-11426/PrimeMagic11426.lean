module

public import Mathlib

@[expose] public section

/-!
# A 10 × 10 magic square of the primes `p_139, …, p_238` with constant 11426

TheoremDB P11344: "The primes `p_139` through `p_238` are the 100 consecutive primes from 797 through
1493, and their sum is 114260. Determine whether they can be arranged in a 10 by 10 array whose ten
row sums, ten column sums, and two main diagonal sums all equal 11426."

Answer: yes (`exists_magic_square`). The square `square` is the one published by Byungwoong Yoo,
Zenodo, https://doi.org/10.5281/zenodo.22324922 (5 September 2026). The numerical facts in the first
sentence of the problem are proved as well: `p_139`, `p_238`, `block_eq` and `sum_block`.
-/

namespace PrimeMagic11426

/-- The `k`-th prime, counted from `p 1 = 2`. -/
noncomputable def p (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- All rows, all columns and both main diagonals of the 10 × 10 array `M` have sum `S`. -/
structure IsMagic (M : Matrix (Fin 10) (Fin 10) ℕ) (S : ℕ) : Prop where
  row : ∀ i, ∑ j, M i j = S
  col : ∀ j, ∑ i, M i j = S
  diag : ∑ i, M i i = S
  antidiag : ∑ i, M i (Fin.rev i) = S

/-- The array `M` contains each of the primes `p_139, …, p_238` exactly once and nothing else. -/
def UsesBlock (M : Matrix (Fin 10) (Fin 10) ℕ) : Prop :=
  Set.BijOn (fun c : Fin 10 × Fin 10 => M c.1 c.2) Set.univ (p '' Set.Icc 139 238)

/-- The square of B. Yoo, doi:10.5281/zenodo.22324922. -/
def square : Matrix (Fin 10) (Fin 10) ℕ :=
  !![1171,  929,  821, 1279,  947, 1277,  797, 1223, 1489, 1493;
      827, 1013, 1217, 1429, 1319, 1033, 1303, 1283,  983, 1019;
     1163, 1289,  811, 1249,  977, 1297, 1237, 1093,  859, 1451;
     1259, 1229, 1453,  823, 1481, 1051,  863, 1097, 1361,  809;
      971, 1021, 1409,  829, 1091, 1291, 1367, 1433, 1061,  953;
     1427, 1187, 1117, 1201, 1193, 1447,  907, 1039,  997,  911;
     1301, 1109, 1069, 1153, 1087,  881, 1423,  857, 1063, 1483;
     1327, 1129, 1009, 1373,  991, 1231, 1151,  839, 1439,  937;
     1103, 1471, 1213,  967,  941,  887, 1459, 1181, 1321,  883;
      877, 1049, 1307, 1123, 1399, 1031,  919, 1381,  853, 1487]

/-! ### Primes below 1521 by trial division up to 38 -/

/-- Trial division by the numbers `2, …, 38`; correct below `39 ^ 2 = 1521`. -/
def smallPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 39).all fun d => decide (d < 2) || decide (n ≤ d) || n % d != 0

theorem smallPrime_iff {n : ℕ} (hn : n < 1521) : smallPrime n = true ↔ n.Prime := by
  simp only [smallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne]
  constructor
  · rintro ⟨h2, h⟩
    refine Nat.prime_def_le_sqrt.2 ⟨h2, fun m hm hle hdvd => ?_⟩
    have hsq : m * m ≤ n := Nat.le_sqrt.1 hle
    have hm39 : m < 39 := by nlinarith
    have hmn : m < n := by nlinarith
    rcases h m hm39 with (h' | h') | h'
    · omega
    · omega
    · exact h' (Nat.mod_eq_zero_of_dvd hdvd)
  · intro hp
    refine ⟨hp.two_le, fun d _ => ?_⟩
    by_cases hd : d < 2
    · exact .inl (.inl hd)
    by_cases hnd : n ≤ d
    · exact .inl (.inr hnd)
    refine .inr fun h0 => ?_
    rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega

theorem count_prime_eq {n : ℕ} (hn : n ≤ 1521) :
    Nat.count Nat.Prime n = Nat.count (fun k => smallPrime k = true) n := by
  simp only [Nat.count_eq_card_filter_range]
  congr 1
  refine Finset.filter_congr fun k hk => ?_
  exact (smallPrime_iff (by have := Finset.mem_range.1 hk; omega)).symm

theorem prime_797 : Nat.Prime 797 := by norm_num

theorem prime_1493 : Nat.Prime 1493 := by norm_num

/-- There are 138 primes below 797. -/
theorem count_797 : Nat.count Nat.Prime 797 = 138 := by
  rw [count_prime_eq (by norm_num)]
  decide +kernel

/-- There are 237 primes below 1493. -/
theorem count_1493 : Nat.count Nat.Prime 1493 = 237 := by
  rw [count_prime_eq (by norm_num)]
  decide +kernel

/-! ### The block of primes in the problem -/

theorem p_139 : p 139 = 797 := by
  have h := Nat.nth_count prime_797
  rwa [count_797] at h

theorem p_238 : p 238 = 1493 := by
  have h := Nat.nth_count prime_1493
  rwa [count_1493] at h

theorem p_strictMonoOn : StrictMonoOn p (Set.Icc 139 238) := by
  intro a ha b _ hab
  have h1 := ha.1
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

/-- The primes `p_139, …, p_238` are exactly the primes from 797 through 1493. -/
theorem block_eq : p '' Set.Icc 139 238 = {q | q.Prime ∧ 797 ≤ q ∧ q ≤ 1493} := by
  ext q
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _, ?_, ?_⟩
    · rw [← p_139]
      exact p_strictMonoOn.monotoneOn ⟨le_rfl, by norm_num⟩ hk hk.1
    · rw [← p_238]
      exact p_strictMonoOn.monotoneOn hk ⟨by norm_num, le_rfl⟩ hk.2
  · rintro ⟨hq, h1, h2⟩
    refine ⟨Nat.count Nat.Prime q + 1, ⟨?_, ?_⟩, ?_⟩
    · have := Nat.count_monotone Nat.Prime h1
      rw [count_797] at this
      omega
    · have := Nat.count_monotone Nat.Prime h2
      rw [count_1493] at this
      omega
    · simp only [p, Nat.add_sub_cancel]
      exact Nat.nth_count hq

/-- The same block as a computable finite set. -/
def blockFinset : Finset ℕ := (Finset.Icc 797 1493).filter fun q => smallPrime q = true

theorem coe_blockFinset : (blockFinset : Set ℕ) = p '' Set.Icc 139 238 := by
  rw [block_eq]
  ext q
  simp only [blockFinset, Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h, hq⟩
    exact ⟨(smallPrime_iff (by omega)).1 hq, h⟩
  · rintro ⟨hq, h⟩
    exact ⟨h, (smallPrime_iff (by omega)).2 hq⟩

/-- `p_139 + … + p_238 = 114260`. -/
theorem sum_block : ∑ k ∈ Finset.Icc 139 238, p k = 114260 := by
  have himage : (Finset.Icc 139 238).image p = blockFinset := by
    rw [← Finset.coe_inj, coe_blockFinset, Finset.coe_image, Finset.coe_Icc]
  have hinj : Set.InjOn p (Finset.Icc 139 238 : Finset ℕ) := by
    rw [Finset.coe_Icc]
    exact p_strictMonoOn.injOn
  rw [← Finset.sum_image (f := fun q => q) hinj, himage]
  decide +kernel

/-! ### The square -/

theorem isMagic_square : IsMagic square 11426 where
  row := by decide +kernel
  col := by decide +kernel
  diag := by decide +kernel
  antidiag := by decide +kernel

theorem usesBlock_square : UsesBlock square := by
  have himage : Finset.univ.image (fun c : Fin 10 × Fin 10 => square c.1 c.2) = blockFinset := by
    decide +kernel
  have hinj : Set.InjOn (fun c : Fin 10 × Fin 10 => square c.1 c.2)
      (Finset.univ : Finset (Fin 10 × Fin 10)) :=
    Finset.card_image_iff.1 (by rw [himage]; decide +kernel)
  have h := hinj.bijOn_image
  rwa [← Finset.coe_image, himage, coe_blockFinset, Finset.coe_univ] at h

/-- **TheoremDB P11344.** The primes `p_139, …, p_238` can be arranged in a 10 × 10 array, each used
exactly once, so that all rows, all columns and both main diagonals have sum 11426. -/
theorem exists_magic_square :
    ∃ M : Matrix (Fin 10) (Fin 10) ℕ, UsesBlock M ∧ IsMagic M 11426 :=
  ⟨square, usesBlock_square, isMagic_square⟩

end PrimeMagic11426

#print axioms PrimeMagic11426.exists_magic_square
#print axioms PrimeMagic11426.block_eq
#print axioms PrimeMagic11426.sum_block
