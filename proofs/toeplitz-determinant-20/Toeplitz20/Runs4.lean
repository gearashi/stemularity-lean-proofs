module

public import Toeplitz20.Defs

@[expose] public section

/-! Runs 128 to 159: first rows with codes 262144 to 327679, checked by Lean's kernel. -/

-- One theorem at a time: every run needs about 1.7 GB of memory while it is checked.
set_option Elab.async false

namespace Toeplitz20

theorem run_128 : run 128 = true := by decide +kernel
theorem run_129 : run 129 = true := by decide +kernel
theorem run_130 : run 130 = true := by decide +kernel
theorem run_131 : run 131 = true := by decide +kernel
theorem run_132 : run 132 = true := by decide +kernel
theorem run_133 : run 133 = true := by decide +kernel
theorem run_134 : run 134 = true := by decide +kernel
theorem run_135 : run 135 = true := by decide +kernel
theorem run_136 : run 136 = true := by decide +kernel
theorem run_137 : run 137 = true := by decide +kernel
theorem run_138 : run 138 = true := by decide +kernel
theorem run_139 : run 139 = true := by decide +kernel
theorem run_140 : run 140 = true := by decide +kernel
theorem run_141 : run 141 = true := by decide +kernel
theorem run_142 : run 142 = true := by decide +kernel
theorem run_143 : run 143 = true := by decide +kernel
theorem run_144 : run 144 = true := by decide +kernel
theorem run_145 : run 145 = true := by decide +kernel
theorem run_146 : run 146 = true := by decide +kernel
theorem run_147 : run 147 = true := by decide +kernel
theorem run_148 : run 148 = true := by decide +kernel
theorem run_149 : run 149 = true := by decide +kernel
theorem run_150 : run 150 = true := by decide +kernel
theorem run_151 : run 151 = true := by decide +kernel
theorem run_152 : run 152 = true := by decide +kernel
theorem run_153 : run 153 = true := by decide +kernel
theorem run_154 : run 154 = true := by decide +kernel
theorem run_155 : run 155 = true := by decide +kernel
theorem run_156 : run 156 = true := by decide +kernel
theorem run_157 : run 157 = true := by decide +kernel
theorem run_158 : run 158 = true := by decide +kernel
theorem run_159 : run 159 = true := by decide +kernel

theorem runs_4 (c : Nat) (h : 128 ≤ c) (h' : c < 160) : run c = true := by
  have h'' : c = 128 ∨ c = 129 ∨ c = 130 ∨ c = 131 ∨ c = 132 ∨ c = 133 ∨ c = 134 ∨ c = 135 ∨
      c = 136 ∨ c = 137 ∨ c = 138 ∨ c = 139 ∨ c = 140 ∨ c = 141 ∨ c = 142 ∨ c = 143 ∨
      c = 144 ∨ c = 145 ∨ c = 146 ∨ c = 147 ∨ c = 148 ∨ c = 149 ∨ c = 150 ∨ c = 151 ∨
      c = 152 ∨ c = 153 ∨ c = 154 ∨ c = 155 ∨ c = 156 ∨ c = 157 ∨ c = 158 ∨ c = 159 := by omega
  rcases h'' with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact run_128
  · exact run_129
  · exact run_130
  · exact run_131
  · exact run_132
  · exact run_133
  · exact run_134
  · exact run_135
  · exact run_136
  · exact run_137
  · exact run_138
  · exact run_139
  · exact run_140
  · exact run_141
  · exact run_142
  · exact run_143
  · exact run_144
  · exact run_145
  · exact run_146
  · exact run_147
  · exact run_148
  · exact run_149
  · exact run_150
  · exact run_151
  · exact run_152
  · exact run_153
  · exact run_154
  · exact run_155
  · exact run_156
  · exact run_157
  · exact run_158
  · exact run_159

end Toeplitz20
