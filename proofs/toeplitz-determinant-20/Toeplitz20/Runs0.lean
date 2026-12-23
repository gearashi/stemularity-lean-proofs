module

public import Toeplitz20.Defs

@[expose] public section

/-! Runs 0 to 31: first rows with codes 0 to 65535, checked by Lean's kernel. -/

-- One theorem at a time: every run needs about 1.7 GB of memory while it is checked.
set_option Elab.async false

namespace Toeplitz20

theorem run_0 : run 0 = true := by decide +kernel
theorem run_1 : run 1 = true := by decide +kernel
theorem run_2 : run 2 = true := by decide +kernel
theorem run_3 : run 3 = true := by decide +kernel
theorem run_4 : run 4 = true := by decide +kernel
theorem run_5 : run 5 = true := by decide +kernel
theorem run_6 : run 6 = true := by decide +kernel
theorem run_7 : run 7 = true := by decide +kernel
theorem run_8 : run 8 = true := by decide +kernel
theorem run_9 : run 9 = true := by decide +kernel
theorem run_10 : run 10 = true := by decide +kernel
theorem run_11 : run 11 = true := by decide +kernel
theorem run_12 : run 12 = true := by decide +kernel
theorem run_13 : run 13 = true := by decide +kernel
theorem run_14 : run 14 = true := by decide +kernel
theorem run_15 : run 15 = true := by decide +kernel
theorem run_16 : run 16 = true := by decide +kernel
theorem run_17 : run 17 = true := by decide +kernel
theorem run_18 : run 18 = true := by decide +kernel
theorem run_19 : run 19 = true := by decide +kernel
theorem run_20 : run 20 = true := by decide +kernel
theorem run_21 : run 21 = true := by decide +kernel
theorem run_22 : run 22 = true := by decide +kernel
theorem run_23 : run 23 = true := by decide +kernel
theorem run_24 : run 24 = true := by decide +kernel
theorem run_25 : run 25 = true := by decide +kernel
theorem run_26 : run 26 = true := by decide +kernel
theorem run_27 : run 27 = true := by decide +kernel
theorem run_28 : run 28 = true := by decide +kernel
theorem run_29 : run 29 = true := by decide +kernel
theorem run_30 : run 30 = true := by decide +kernel
theorem run_31 : run 31 = true := by decide +kernel

theorem runs_0 (c : Nat) (h : 0 ≤ c) (h' : c < 32) : run c = true := by
  have h'' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨
      c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 ∨
      c = 16 ∨ c = 17 ∨ c = 18 ∨ c = 19 ∨ c = 20 ∨ c = 21 ∨ c = 22 ∨ c = 23 ∨
      c = 24 ∨ c = 25 ∨ c = 26 ∨ c = 27 ∨ c = 28 ∨ c = 29 ∨ c = 30 ∨ c = 31 := by omega
  rcases h'' with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact run_0
  · exact run_1
  · exact run_2
  · exact run_3
  · exact run_4
  · exact run_5
  · exact run_6
  · exact run_7
  · exact run_8
  · exact run_9
  · exact run_10
  · exact run_11
  · exact run_12
  · exact run_13
  · exact run_14
  · exact run_15
  · exact run_16
  · exact run_17
  · exact run_18
  · exact run_19
  · exact run_20
  · exact run_21
  · exact run_22
  · exact run_23
  · exact run_24
  · exact run_25
  · exact run_26
  · exact run_27
  · exact run_28
  · exact run_29
  · exact run_30
  · exact run_31

end Toeplitz20
