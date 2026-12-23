module

public import Toeplitz20.Defs

@[expose] public section

/-! Runs 64 to 95: first rows with codes 131072 to 196607, checked by Lean's kernel. -/

-- One theorem at a time: every run needs about 1.7 GB of memory while it is checked.
set_option Elab.async false

namespace Toeplitz20

theorem run_64 : run 64 = true := by decide +kernel
theorem run_65 : run 65 = true := by decide +kernel
theorem run_66 : run 66 = true := by decide +kernel
theorem run_67 : run 67 = true := by decide +kernel
theorem run_68 : run 68 = true := by decide +kernel
theorem run_69 : run 69 = true := by decide +kernel
theorem run_70 : run 70 = true := by decide +kernel
theorem run_71 : run 71 = true := by decide +kernel
theorem run_72 : run 72 = true := by decide +kernel
theorem run_73 : run 73 = true := by decide +kernel
theorem run_74 : run 74 = true := by decide +kernel
theorem run_75 : run 75 = true := by decide +kernel
theorem run_76 : run 76 = true := by decide +kernel
theorem run_77 : run 77 = true := by decide +kernel
theorem run_78 : run 78 = true := by decide +kernel
theorem run_79 : run 79 = true := by decide +kernel
theorem run_80 : run 80 = true := by decide +kernel
theorem run_81 : run 81 = true := by decide +kernel
theorem run_82 : run 82 = true := by decide +kernel
theorem run_83 : run 83 = true := by decide +kernel
theorem run_84 : run 84 = true := by decide +kernel
theorem run_85 : run 85 = true := by decide +kernel
theorem run_86 : run 86 = true := by decide +kernel
theorem run_87 : run 87 = true := by decide +kernel
theorem run_88 : run 88 = true := by decide +kernel
theorem run_89 : run 89 = true := by decide +kernel
theorem run_90 : run 90 = true := by decide +kernel
theorem run_91 : run 91 = true := by decide +kernel
theorem run_92 : run 92 = true := by decide +kernel
theorem run_93 : run 93 = true := by decide +kernel
theorem run_94 : run 94 = true := by decide +kernel
theorem run_95 : run 95 = true := by decide +kernel

theorem runs_2 (c : Nat) (h : 64 ≤ c) (h' : c < 96) : run c = true := by
  have h'' : c = 64 ∨ c = 65 ∨ c = 66 ∨ c = 67 ∨ c = 68 ∨ c = 69 ∨ c = 70 ∨ c = 71 ∨
      c = 72 ∨ c = 73 ∨ c = 74 ∨ c = 75 ∨ c = 76 ∨ c = 77 ∨ c = 78 ∨ c = 79 ∨
      c = 80 ∨ c = 81 ∨ c = 82 ∨ c = 83 ∨ c = 84 ∨ c = 85 ∨ c = 86 ∨ c = 87 ∨
      c = 88 ∨ c = 89 ∨ c = 90 ∨ c = 91 ∨ c = 92 ∨ c = 93 ∨ c = 94 ∨ c = 95 := by omega
  rcases h'' with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact run_64
  · exact run_65
  · exact run_66
  · exact run_67
  · exact run_68
  · exact run_69
  · exact run_70
  · exact run_71
  · exact run_72
  · exact run_73
  · exact run_74
  · exact run_75
  · exact run_76
  · exact run_77
  · exact run_78
  · exact run_79
  · exact run_80
  · exact run_81
  · exact run_82
  · exact run_83
  · exact run_84
  · exact run_85
  · exact run_86
  · exact run_87
  · exact run_88
  · exact run_89
  · exact run_90
  · exact run_91
  · exact run_92
  · exact run_93
  · exact run_94
  · exact run_95

end Toeplitz20
