module

public import Toeplitz20.Defs

@[expose] public section

/-! Runs 32 to 63: first rows with codes 65536 to 131071, checked by Lean's kernel. -/

-- One theorem at a time: every run needs about 1.7 GB of memory while it is checked.
set_option Elab.async false

namespace Toeplitz20

theorem run_32 : run 32 = true := by decide +kernel
theorem run_33 : run 33 = true := by decide +kernel
theorem run_34 : run 34 = true := by decide +kernel
theorem run_35 : run 35 = true := by decide +kernel
theorem run_36 : run 36 = true := by decide +kernel
theorem run_37 : run 37 = true := by decide +kernel
theorem run_38 : run 38 = true := by decide +kernel
theorem run_39 : run 39 = true := by decide +kernel
theorem run_40 : run 40 = true := by decide +kernel
theorem run_41 : run 41 = true := by decide +kernel
theorem run_42 : run 42 = true := by decide +kernel
theorem run_43 : run 43 = true := by decide +kernel
theorem run_44 : run 44 = true := by decide +kernel
theorem run_45 : run 45 = true := by decide +kernel
theorem run_46 : run 46 = true := by decide +kernel
theorem run_47 : run 47 = true := by decide +kernel
theorem run_48 : run 48 = true := by decide +kernel
theorem run_49 : run 49 = true := by decide +kernel
theorem run_50 : run 50 = true := by decide +kernel
theorem run_51 : run 51 = true := by decide +kernel
theorem run_52 : run 52 = true := by decide +kernel
theorem run_53 : run 53 = true := by decide +kernel
theorem run_54 : run 54 = true := by decide +kernel
theorem run_55 : run 55 = true := by decide +kernel
theorem run_56 : run 56 = true := by decide +kernel
theorem run_57 : run 57 = true := by decide +kernel
theorem run_58 : run 58 = true := by decide +kernel
theorem run_59 : run 59 = true := by decide +kernel
theorem run_60 : run 60 = true := by decide +kernel
theorem run_61 : run 61 = true := by decide +kernel
theorem run_62 : run 62 = true := by decide +kernel
theorem run_63 : run 63 = true := by decide +kernel

theorem runs_1 (c : Nat) (h : 32 ≤ c) (h' : c < 64) : run c = true := by
  have h'' : c = 32 ∨ c = 33 ∨ c = 34 ∨ c = 35 ∨ c = 36 ∨ c = 37 ∨ c = 38 ∨ c = 39 ∨
      c = 40 ∨ c = 41 ∨ c = 42 ∨ c = 43 ∨ c = 44 ∨ c = 45 ∨ c = 46 ∨ c = 47 ∨
      c = 48 ∨ c = 49 ∨ c = 50 ∨ c = 51 ∨ c = 52 ∨ c = 53 ∨ c = 54 ∨ c = 55 ∨
      c = 56 ∨ c = 57 ∨ c = 58 ∨ c = 59 ∨ c = 60 ∨ c = 61 ∨ c = 62 ∨ c = 63 := by omega
  rcases h'' with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact run_32
  · exact run_33
  · exact run_34
  · exact run_35
  · exact run_36
  · exact run_37
  · exact run_38
  · exact run_39
  · exact run_40
  · exact run_41
  · exact run_42
  · exact run_43
  · exact run_44
  · exact run_45
  · exact run_46
  · exact run_47
  · exact run_48
  · exact run_49
  · exact run_50
  · exact run_51
  · exact run_52
  · exact run_53
  · exact run_54
  · exact run_55
  · exact run_56
  · exact run_57
  · exact run_58
  · exact run_59
  · exact run_60
  · exact run_61
  · exact run_62
  · exact run_63

end Toeplitz20
