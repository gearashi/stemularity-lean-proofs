module

public import Mathlib

@[expose] public section

/-- The Lean target published with TheoremDB record P2516, statement copied character for character
(it covers only the rational arithmetic; `DirichletPoincare.sharp_constant` is the full result). -/
theorem TheoremDB.TwoMomentPoincare.exactRationalCertificate : ∀ (zLo zHi : ℚ), zLo = 449340945790 / 10 ^ 11 → zHi = 449340945792 / 10 ^ 11 → 3 / 10 ^ 11 < ((∑ j ∈ Finset.range 25, (-1 : ℚ) ^ j * zLo ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℚ)) - zLo ^ 51 / (Nat.factorial 51 : ℚ)) - zLo * ((∑ j ∈ Finset.range 25, (-1 : ℚ) ^ j * zLo ^ (2 * j) / (Nat.factorial (2 * j) : ℚ)) + zLo ^ 50 / (Nat.factorial 50 : ℚ)) ∧ ((∑ j ∈ Finset.range 25, (-1 : ℚ) ^ j * zHi ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℚ)) + zHi ^ 51 / (Nat.factorial 51 : ℚ)) - zHi * ((∑ j ∈ Finset.range 25, (-1 : ℚ) ^ j * zHi ^ (2 * j) / (Nat.factorial (2 * j) : ℚ)) - zHi ^ 50 / (Nat.factorial 50 : ℚ)) < -(4 / 10 ^ 11) ∧ 4 * zLo ^ 2 = 2019072855634517187241 / 25000000000000000000 ∧ 4 * zHi ^ 2 = 12323442722488347321 / 152587890625000000 ∧ 4 * zHi ^ 2 - 4 * zLo ^ 2 = 449340945791 / 625000000000000000000 ∧ 4 * zHi ^ 2 - 4 * zLo ^ 2 < 1 / 10 ^ 8 := by
  rintro _ _ rfl rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num
