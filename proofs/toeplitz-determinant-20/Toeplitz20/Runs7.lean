module

public import Toeplitz20.Defs

@[expose] public section

/-! Runs 224 to 255: first rows with codes 458752 to 524287, checked by Lean's kernel. -/

-- One theorem at a time: every run needs about 1.7 GB of memory while it is checked.
set_option Elab.async false

namespace Toeplitz20

theorem run_224 : run 224 = true := by decide +kernel
theorem run_225 : run 225 = true := by decide +kernel
theorem run_226 : run 226 = true := by decide +kernel
theorem run_227 : run 227 = true := by decide +kernel
theorem run_228 : run 228 = true := by decide +kernel
theorem run_229 : run 229 = true := by decide +kernel
theorem run_230 : run 230 = true := by decide +kernel
theorem run_231 : run 231 = true := by decide +kernel
theorem run_232 : run 232 = true := by decide +kernel
theorem run_233 : run 233 = true := by decide +kernel
theorem run_234 : run 234 = true := by decide +kernel
theorem run_235 : run 235 = true := by decide +kernel
theorem run_236 : run 236 = true := by decide +kernel
theorem run_237 : run 237 = true := by decide +kernel
theorem run_238 : run 238 = true := by decide +kernel
theorem run_239 : run 239 = true := by decide +kernel
theorem run_240 : run 240 = true := by decide +kernel
theorem run_241 : run 241 = true := by decide +kernel
theorem run_242 : run 242 = true := by decide +kernel
theorem run_243 : run 243 = true := by decide +kernel
theorem run_244 : run 244 = true := by decide +kernel
theorem run_245 : run 245 = true := by decide +kernel
theorem run_246 : run 246 = true := by decide +kernel
theorem run_247 : run 247 = true := by decide +kernel
theorem run_248 : run 248 = true := by decide +kernel
theorem run_249 : run 249 = true := by decide +kernel
theorem run_250 : run 250 = true := by decide +kernel
theorem run_251 : run 251 = true := by decide +kernel
theorem run_252 : run 252 = true := by decide +kernel
theorem run_253 : run 253 = true := by decide +kernel
theorem run_254 : run 254 = true := by decide +kernel
theorem run_255 : run 255 = true := by decide +kernel

theorem runs_7 (c : Nat) (h : 224 ≤ c) (h' : c < 256) : run c = true := by
  have h'' : c = 224 ∨ c = 225 ∨ c = 226 ∨ c = 227 ∨ c = 228 ∨ c = 229 ∨ c = 230 ∨ c = 231 ∨
      c = 232 ∨ c = 233 ∨ c = 234 ∨ c = 235 ∨ c = 236 ∨ c = 237 ∨ c = 238 ∨ c = 239 ∨
      c = 240 ∨ c = 241 ∨ c = 242 ∨ c = 243 ∨ c = 244 ∨ c = 245 ∨ c = 246 ∨ c = 247 ∨
      c = 248 ∨ c = 249 ∨ c = 250 ∨ c = 251 ∨ c = 252 ∨ c = 253 ∨ c = 254 ∨ c = 255 := by omega
  rcases h'' with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact run_224
  · exact run_225
  · exact run_226
  · exact run_227
  · exact run_228
  · exact run_229
  · exact run_230
  · exact run_231
  · exact run_232
  · exact run_233
  · exact run_234
  · exact run_235
  · exact run_236
  · exact run_237
  · exact run_238
  · exact run_239
  · exact run_240
  · exact run_241
  · exact run_242
  · exact run_243
  · exact run_244
  · exact run_245
  · exact run_246
  · exact run_247
  · exact run_248
  · exact run_249
  · exact run_250
  · exact run_251
  · exact run_252
  · exact run_253
  · exact run_254
  · exact run_255

end Toeplitz20
