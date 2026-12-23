module

public import Toeplitz20.Defs

@[expose] public section

/-! Runs 192 to 223: first rows with codes 393216 to 458751, checked by Lean's kernel. -/

-- One theorem at a time: every run needs about 1.7 GB of memory while it is checked.
set_option Elab.async false

namespace Toeplitz20

theorem run_192 : run 192 = true := by decide +kernel
theorem run_193 : run 193 = true := by decide +kernel
theorem run_194 : run 194 = true := by decide +kernel
theorem run_195 : run 195 = true := by decide +kernel
theorem run_196 : run 196 = true := by decide +kernel
theorem run_197 : run 197 = true := by decide +kernel
theorem run_198 : run 198 = true := by decide +kernel
theorem run_199 : run 199 = true := by decide +kernel
theorem run_200 : run 200 = true := by decide +kernel
theorem run_201 : run 201 = true := by decide +kernel
theorem run_202 : run 202 = true := by decide +kernel
theorem run_203 : run 203 = true := by decide +kernel
theorem run_204 : run 204 = true := by decide +kernel
theorem run_205 : run 205 = true := by decide +kernel
theorem run_206 : run 206 = true := by decide +kernel
theorem run_207 : run 207 = true := by decide +kernel
theorem run_208 : run 208 = true := by decide +kernel
theorem run_209 : run 209 = true := by decide +kernel
theorem run_210 : run 210 = true := by decide +kernel
theorem run_211 : run 211 = true := by decide +kernel
theorem run_212 : run 212 = true := by decide +kernel
theorem run_213 : run 213 = true := by decide +kernel
theorem run_214 : run 214 = true := by decide +kernel
theorem run_215 : run 215 = true := by decide +kernel
theorem run_216 : run 216 = true := by decide +kernel
theorem run_217 : run 217 = true := by decide +kernel
theorem run_218 : run 218 = true := by decide +kernel
theorem run_219 : run 219 = true := by decide +kernel
theorem run_220 : run 220 = true := by decide +kernel
theorem run_221 : run 221 = true := by decide +kernel
theorem run_222 : run 222 = true := by decide +kernel
theorem run_223 : run 223 = true := by decide +kernel

theorem runs_6 (c : Nat) (h : 192 ≤ c) (h' : c < 224) : run c = true := by
  have h'' : c = 192 ∨ c = 193 ∨ c = 194 ∨ c = 195 ∨ c = 196 ∨ c = 197 ∨ c = 198 ∨ c = 199 ∨
      c = 200 ∨ c = 201 ∨ c = 202 ∨ c = 203 ∨ c = 204 ∨ c = 205 ∨ c = 206 ∨ c = 207 ∨
      c = 208 ∨ c = 209 ∨ c = 210 ∨ c = 211 ∨ c = 212 ∨ c = 213 ∨ c = 214 ∨ c = 215 ∨
      c = 216 ∨ c = 217 ∨ c = 218 ∨ c = 219 ∨ c = 220 ∨ c = 221 ∨ c = 222 ∨ c = 223 := by omega
  rcases h'' with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact run_192
  · exact run_193
  · exact run_194
  · exact run_195
  · exact run_196
  · exact run_197
  · exact run_198
  · exact run_199
  · exact run_200
  · exact run_201
  · exact run_202
  · exact run_203
  · exact run_204
  · exact run_205
  · exact run_206
  · exact run_207
  · exact run_208
  · exact run_209
  · exact run_210
  · exact run_211
  · exact run_212
  · exact run_213
  · exact run_214
  · exact run_215
  · exact run_216
  · exact run_217
  · exact run_218
  · exact run_219
  · exact run_220
  · exact run_221
  · exact run_222
  · exact run_223

end Toeplitz20
