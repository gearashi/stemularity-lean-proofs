module

public import Mathlib

@[expose] public section

/-!
# Longest cycle of `x ↦ x ^ 5 + b` on `F_65537` (TheoremDB P3638)

Question: "Determine the largest cycle length among the 65537 permutations `f_b(x) = x^5 + b`
of `F_65537`, as `b` ranges over the field."

Answer: `65537`, attained at `b = 7460`, where the permutation is one single cycle.

Idea.  `65537` is prime.  If `f_b` returns `0` to itself after exactly `65537` steps, the
length of the cycle through `0` divides `65537`, so it is `1` or `65537`; it is not `1`
because `f_b 0 = b ≠ 0`.  The only computation is therefore the walk of `65537` steps from `0`,
which is evaluated by the Lean kernel (no `native_decide`).
-/

namespace Quintic055

instance fact_prime : Fact (Nat.Prime 65537) := ⟨by norm_num⟩

/-- The field `F_65537`. -/
abbrev F : Type := ZMod 65537

/-- The map `x ↦ x ^ 5 + b`. -/
def f (b x : F) : F := x ^ 5 + b

/-- Every `f b` is a permutation, because `gcd(5, 65536) = 1`: the inverse of `x ↦ x ^ 5`
is `x ↦ x ^ 52429`. -/
theorem f_injective (b : F) : Function.Injective (f b) := by
  have key : ∀ x : F, (x ^ 5) ^ 52429 = x := by
    intro x
    rw [← pow_mul, show 5 * 52429 = 65537 + 65536 * 3 by norm_num, pow_add, pow_mul,
      ZMod.pow_card]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [ZMod.pow_card_sub_one_eq_one (p := 65537) hx, one_pow, mul_one]
  intro x y h
  have h' : x ^ 5 = y ^ 5 := by simpa [f] using h
  rw [← key x, h', key y]

theorem f_bijective (b : F) : Function.Bijective (f b) :=
  Finite.injective_iff_bijective.mp (f_injective b)

/-- `f_b` as a permutation of the field. -/
noncomputable def perm (b : F) : Equiv.Perm F := Equiv.ofBijective (f b) (f_bijective b)

@[simp] theorem perm_apply (b x : F) : perm b x = x ^ 5 + b := rfl

/-! ### The computation, on natural numbers -/

/-- One step on residues `0 ≤ x < 65537`. -/
def step (b x : ℕ) : ℕ := (x ^ 5 + b) % 65537

/-- `n` steps from `x`.  The `match` makes the kernel evaluate the residue at each step. -/
def run (b : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | n + 1, x => match step b x with
    | 0 => run b n 0
    | y + 1 => run b n (y + 1)

/-- `m` blocks of `256` steps. -/
def blocks (b : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | m + 1, x => match run b 256 x with
    | 0 => blocks b m 0
    | y + 1 => blocks b m (y + 1)

theorem run_succ (b n x : ℕ) : run b (n + 1) x = run b n (step b x) := by
  rw [run]; split <;> simp_all

theorem blocks_succ (b m x : ℕ) : blocks b (m + 1) x = blocks b m (run b 256 x) := by
  rw [blocks]; split <;> simp_all

theorem cast_step (b x : ℕ) : ((step b x : ℕ) : F) = f b x := by
  unfold step f
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_pow]

theorem cast_run (b n x : ℕ) : ((run b n x : ℕ) : F) = (f b)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [run_succ, ih, cast_step, Function.iterate_succ_apply]

theorem cast_blocks (b m x : ℕ) : ((blocks b m x : ℕ) : F) = (f b)^[256 * m] x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [blocks_succ, ih, cast_run, ← Function.iterate_add_apply, Nat.mul_succ]

/-- The walk from `0` under `x ↦ x ^ 5 + 7460` is back at `0` after `256 * 256 + 1` steps. -/
theorem walk_7460 : step 7460 (blocks 7460 256 0) = 0 := by decide +kernel

theorem iterate_7460 : (f 7460)^[65537] 0 = 0 := by
  have h := congrArg (Nat.cast : ℕ → F) walk_7460
  rw [cast_step, cast_blocks, ← Function.iterate_succ_apply' (f _), Nat.cast_zero] at h
  exact h

/-! ### Cycle lengths -/

/-- Criterion: since `65537` is prime, a nonzero `b` whose walk returns to `0` after `65537`
steps gives one cycle through the whole field. -/
theorem minimalPeriod_zero_of_iterate {b : F} (hb : b ≠ 0) (h : (f b)^[65537] 0 = 0) :
    Function.minimalPeriod (f b) 0 = 65537 := by
  refine Function.minimalPeriod_eq_prime h ?_
  simpa [Function.IsFixedPt, f] using hb

/-- If the cycle through `0` has length `65537`, every element lies on it. -/
theorem exists_iterate_eq {b : F} (h : Function.minimalPeriod (f b) 0 = 65537) (x : F) :
    ∃ n < 65537, (f b)^[n] 0 = x := by
  have hinj : Set.InjOn (fun n => (f b)^[n] 0) (Finset.range 65537 : Set ℕ) := by
    have := Function.iterate_injOn_Iio_minimalPeriod (f := f b) (x := 0)
    rw [h] at this
    simpa [Finset.coe_range] using this
  have hcard : ((Finset.range 65537).image fun n => (f b)^[n] 0).card = Fintype.card F := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, ZMod.card]
  have hx : x ∈ (Finset.range 65537).image fun n => (f b)^[n] 0 := by
    rw [Finset.eq_univ_of_card _ hcard]; exact Finset.mem_univ x
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨n, Finset.mem_range.mp hn, rfl⟩

theorem perm_pow_apply (b : F) (n : ℕ) (x : F) : (perm b ^ n) x = (f b)^[n] x := by
  rw [← Equiv.Perm.iterate_eq_pow]; rfl

/-- The complete cycle decomposition when the walk from `0` closes after `65537` steps:
one cycle, of length `65537`, moving every element. -/
theorem full_cycle {b : F} (hb : b ≠ 0) (h : (f b)^[65537] 0 = 0) :
    (perm b).IsCycle ∧ (∀ x, perm b x ≠ x) ∧ (perm b).cycleType = {65537} := by
  have hmin := minimalPeriod_zero_of_iterate hb h
  have hsame : ∀ x, (perm b).SameCycle 0 x := by
    intro x
    obtain ⟨n, -, hn⟩ := exists_iterate_eq hmin x
    exact ⟨n, by rw [zpow_natCast, perm_pow_apply, hn]⟩
  have h0 : perm b 0 ≠ 0 := by simpa using hb
  have hcyc : (perm b).IsCycle := ⟨0, h0, fun y _ => hsame y⟩
  have hmove : ∀ x, perm b x ≠ x := fun x hx => h0 ((hsame x).apply_eq_self_iff.mpr hx)
  refine ⟨hcyc, hmove, ?_⟩
  have hsupp : (perm b).supportFinset = Finset.univ := by
    ext x; simpa using hmove x
  rw [hcyc.cycleType, hsupp, Finset.card_univ, ZMod.card]

/-- `x ↦ x ^ 5 + 7460` is one single cycle on `F_65537`. -/
theorem cycleType_7460 :
    (perm 7460).IsCycle ∧ (∀ x, perm 7460 x ≠ x) ∧ (perm 7460).cycleType = {65537} :=
  full_cycle (by decide +kernel) iterate_7460

/-- **Answer to P3638.**  The numbers in `(perm b).partition.parts` are the cycle lengths of
`x ↦ x ^ 5 + b`, fixed points included as `1`.  Over all `b`, the largest is `65537`. -/
theorem longest_cycle :
    IsGreatest {n : ℕ | ∃ b : F, n ∈ (perm b).partition.parts} 65537 := by
  constructor
  · refine ⟨7460, ?_⟩
    rw [Equiv.Perm.parts_partition, cycleType_7460.2.2]
    simp
  · rintro n ⟨b, hn⟩
    have := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) n hn
    rwa [(perm b).partition.parts_sum, ZMod.card] at this

/-- The same answer without any definition of this file: the period of a point `x` under
`y ↦ y ^ 5 + b` is the length of the cycle containing `x`. -/
theorem longest_cycle' :
    (∀ b : ZMod 65537, Function.Bijective fun x : ZMod 65537 => x ^ 5 + b) ∧
    IsGreatest {n : ℕ | ∃ b x : ZMod 65537,
      n = Function.minimalPeriod (fun y : ZMod 65537 => y ^ 5 + b) x} 65537 := by
  refine ⟨f_bijective, ⟨7460, 0, ?_⟩, ?_⟩
  · exact (minimalPeriod_zero_of_iterate (by decide +kernel) iterate_7460).symm
  · rintro n ⟨b, x, rfl⟩
    have := Function.minimalPeriod_le_card (f := f b) (x := x)
    rwa [ZMod.card] at this

/-! ### The other coefficients with a full cycle -/

/-- If `c ^ 4 = 1`, then `x ↦ c * x` carries `f b` to `f (c * b)`. -/
theorem f_scale {c : F} (hc : c ^ 4 = 1) (b x : F) : f (c * b) (c * x) = c * f b x := by
  have : c ^ 5 = c := by rw [pow_succ, hc, one_mul]
  simp only [f, mul_pow, this, mul_add]

theorem iterate_scale {c : F} (hc : c ^ 4 = 1) (b x : F) (n : ℕ) :
    (f (c * b))^[n] (c * x) = c * (f b)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, f_scale hc, ih, ← Function.iterate_succ_apply]

theorem full_cycle_scale {c : F} (hc : c ^ 4 = 1) :
    (perm (c * 7460)).cycleType = {65537} := by
  refine (full_cycle ?_ ?_).2.2
  · refine mul_ne_zero ?_ (by decide +kernel)
    rintro rfl
    simp at hc
  · have := iterate_scale hc 7460 0 65537
    rwa [mul_zero, iterate_7460, mul_zero] at this

/-- The four coefficients found by the exhaustive search all give one single cycle.  That no
other coefficient does is a computation outside Lean; the answer does not depend on it. -/
theorem four_full_cycles : ∀ b ∈ ({7460, 9187, 56350, 58077} : Finset F),
    (perm b).cycleType = {65537} := by
  have h1 : (1 : F) * 7460 = 7460 := by decide +kernel
  have h2 : (256 : F) * 7460 = 9187 := by decide +kernel
  have h3 : (65281 : F) * 7460 = 56350 := by decide +kernel
  have h4 : (65536 : F) * 7460 = 58077 := by decide +kernel
  intro b hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact h1 ▸ full_cycle_scale (c := 1) (by decide +kernel)
  · exact h2 ▸ full_cycle_scale (c := 256) (by decide +kernel)
  · exact h3 ▸ full_cycle_scale (c := 65281) (by decide +kernel)
  · exact h4 ▸ full_cycle_scale (c := 65536) (by decide +kernel)

end Quintic055

#print axioms Quintic055.longest_cycle
#print axioms Quintic055.longest_cycle'
#print axioms Quintic055.cycleType_7460
#print axioms Quintic055.four_full_cycles
