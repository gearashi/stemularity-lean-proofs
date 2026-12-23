module

public import Toeplitz20.Defs

@[expose] public section

/-! Runs 96 to 127: first rows with codes 196608 to 262143, checked by Lean's kernel. -/

-- One theorem at a time: every run needs about 1.7 GB of memory while it is checked.
set_option Elab.async false

namespace Toeplitz20

theorem run_96 : run 96 = true := by decide +kernel
theorem run_97 : run 97 = true := by decide +kernel
theorem run_98 : run 98 = true := by decide +kernel
theorem run_99 : run 99 = true := by decide +kernel
theorem run_100 : run 100 = true := by decide +kernel
theorem run_101 : run 101 = true := by decide +kernel
theorem run_102 : run 102 = true := by decide +kernel
theorem run_103 : run 103 = true := by decide +kernel
theorem run_104 : run 104 = true := by decide +kernel
theorem run_105 : run 105 = true := by decide +kernel
theorem run_106 : run 106 = true := by decide +kernel
theorem run_107 : run 107 = true := by decide +kernel
theorem run_108 : run 108 = true := by decide +kernel
theorem run_109 : run 109 = true := by decide +kernel
theorem run_110 : run 110 = true := by decide +kernel
theorem run_111 : run 111 = true := by decide +kernel
theorem run_112 : run 112 = true := by decide +kernel
theorem run_113 : run 113 = true := by decide +kernel
theorem run_114 : run 114 = true := by decide +kernel
theorem run_115 : run 115 = true := by decide +kernel
theorem run_116 : run 116 = true := by decide +kernel
theorem run_117 : run 117 = true := by decide +kernel
theorem run_118 : run 118 = true := by decide +kernel
theorem run_119 : run 119 = true := by decide +kernel
theorem run_120 : run 120 = true := by decide +kernel
theorem run_121 : run 121 = true := by decide +kernel
theorem run_122 : run 122 = true := by decide +kernel
theorem run_123 : run 123 = true := by decide +kernel
theorem run_124 : run 124 = true := by decide +kernel
theorem run_125 : run 125 = true := by decide +kernel
theorem run_126 : run 126 = true := by decide +kernel
theorem run_127 : run 127 = true := by decide +kernel

theorem runs_3 (c : Nat) (h : 96 ≤ c) (h' : c < 128) : run c = true := by
  have h'' : c = 96 ∨ c = 97 ∨ c = 98 ∨ c = 99 ∨ c = 100 ∨ c = 101 ∨ c = 102 ∨ c = 103 ∨
      c = 104 ∨ c = 105 ∨ c = 106 ∨ c = 107 ∨ c = 108 ∨ c = 109 ∨ c = 110 ∨ c = 111 ∨
      c = 112 ∨ c = 113 ∨ c = 114 ∨ c = 115 ∨ c = 116 ∨ c = 117 ∨ c = 118 ∨ c = 119 ∨
      c = 120 ∨ c = 121 ∨ c = 122 ∨ c = 123 ∨ c = 124 ∨ c = 125 ∨ c = 126 ∨ c = 127 := by omega
  rcases h'' with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact run_96
  · exact run_97
  · exact run_98
  · exact run_99
  · exact run_100
  · exact run_101
  · exact run_102
  · exact run_103
  · exact run_104
  · exact run_105
  · exact run_106
  · exact run_107
  · exact run_108
  · exact run_109
  · exact run_110
  · exact run_111
  · exact run_112
  · exact run_113
  · exact run_114
  · exact run_115
  · exact run_116
  · exact run_117
  · exact run_118
  · exact run_119
  · exact run_120
  · exact run_121
  · exact run_122
  · exact run_123
  · exact run_124
  · exact run_125
  · exact run_126
  · exact run_127

end Toeplitz20
