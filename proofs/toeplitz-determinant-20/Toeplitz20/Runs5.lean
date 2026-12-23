module

public import Toeplitz20.Defs

@[expose] public section

/-! Runs 160 to 191: first rows with codes 327680 to 393215, checked by Lean's kernel. -/

-- One theorem at a time: every run needs about 1.7 GB of memory while it is checked.
set_option Elab.async false

namespace Toeplitz20

theorem run_160 : run 160 = true := by decide +kernel
theorem run_161 : run 161 = true := by decide +kernel
theorem run_162 : run 162 = true := by decide +kernel
theorem run_163 : run 163 = true := by decide +kernel
theorem run_164 : run 164 = true := by decide +kernel
theorem run_165 : run 165 = true := by decide +kernel
theorem run_166 : run 166 = true := by decide +kernel
theorem run_167 : run 167 = true := by decide +kernel
theorem run_168 : run 168 = true := by decide +kernel
theorem run_169 : run 169 = true := by decide +kernel
theorem run_170 : run 170 = true := by decide +kernel
theorem run_171 : run 171 = true := by decide +kernel
theorem run_172 : run 172 = true := by decide +kernel
theorem run_173 : run 173 = true := by decide +kernel
theorem run_174 : run 174 = true := by decide +kernel
theorem run_175 : run 175 = true := by decide +kernel
theorem run_176 : run 176 = true := by decide +kernel
theorem run_177 : run 177 = true := by decide +kernel
theorem run_178 : run 178 = true := by decide +kernel
theorem run_179 : run 179 = true := by decide +kernel
theorem run_180 : run 180 = true := by decide +kernel
theorem run_181 : run 181 = true := by decide +kernel
theorem run_182 : run 182 = true := by decide +kernel
theorem run_183 : run 183 = true := by decide +kernel
theorem run_184 : run 184 = true := by decide +kernel
theorem run_185 : run 185 = true := by decide +kernel
theorem run_186 : run 186 = true := by decide +kernel
theorem run_187 : run 187 = true := by decide +kernel
theorem run_188 : run 188 = true := by decide +kernel
theorem run_189 : run 189 = true := by decide +kernel
theorem run_190 : run 190 = true := by decide +kernel
theorem run_191 : run 191 = true := by decide +kernel

theorem runs_5 (c : Nat) (h : 160 ≤ c) (h' : c < 192) : run c = true := by
  have h'' : c = 160 ∨ c = 161 ∨ c = 162 ∨ c = 163 ∨ c = 164 ∨ c = 165 ∨ c = 166 ∨ c = 167 ∨
      c = 168 ∨ c = 169 ∨ c = 170 ∨ c = 171 ∨ c = 172 ∨ c = 173 ∨ c = 174 ∨ c = 175 ∨
      c = 176 ∨ c = 177 ∨ c = 178 ∨ c = 179 ∨ c = 180 ∨ c = 181 ∨ c = 182 ∨ c = 183 ∨
      c = 184 ∨ c = 185 ∨ c = 186 ∨ c = 187 ∨ c = 188 ∨ c = 189 ∨ c = 190 ∨ c = 191 := by omega
  rcases h'' with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact run_160
  · exact run_161
  · exact run_162
  · exact run_163
  · exact run_164
  · exact run_165
  · exact run_166
  · exact run_167
  · exact run_168
  · exact run_169
  · exact run_170
  · exact run_171
  · exact run_172
  · exact run_173
  · exact run_174
  · exact run_175
  · exact run_176
  · exact run_177
  · exact run_178
  · exact run_179
  · exact run_180
  · exact run_181
  · exact run_182
  · exact run_183
  · exact run_184
  · exact run_185
  · exact run_186
  · exact run_187
  · exact run_188
  · exact run_189
  · exact run_190
  · exact run_191

end Toeplitz20
