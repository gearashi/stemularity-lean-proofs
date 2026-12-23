/-
Kernel computations: the number `cnt A` for A = 0, …, 31.  Each line is checked by the Lean
kernel's own arithmetic (`decide +kernel`); no compiled code is trusted.
-/
module

public import HamEight.Search

@[expose] public section

-- one case at a time, to keep memory use low
set_option Elab.async false

namespace HamEight

theorem cnt_0 : cnt 0 = 0 := by decide +kernel
theorem cnt_1 : cnt 1 = 0 := by decide +kernel
theorem cnt_2 : cnt 2 = 0 := by decide +kernel
theorem cnt_3 : cnt 3 = 907456 := by decide +kernel
theorem cnt_4 : cnt 4 = 0 := by decide +kernel
theorem cnt_5 : cnt 5 = 907456 := by decide +kernel
theorem cnt_6 : cnt 6 = 907456 := by decide +kernel
theorem cnt_7 : cnt 7 = 1185088 := by decide +kernel
theorem cnt_8 : cnt 8 = 0 := by decide +kernel
theorem cnt_9 : cnt 9 = 907456 := by decide +kernel
theorem cnt_10 : cnt 10 = 907456 := by decide +kernel
theorem cnt_11 : cnt 11 = 1185088 := by decide +kernel
theorem cnt_12 : cnt 12 = 907456 := by decide +kernel
theorem cnt_13 : cnt 13 = 1185088 := by decide +kernel
theorem cnt_14 : cnt 14 = 1185088 := by decide +kernel
theorem cnt_15 : cnt 15 = 1350994 := by decide +kernel
theorem cnt_16 : cnt 16 = 0 := by decide +kernel
theorem cnt_17 : cnt 17 = 907456 := by decide +kernel
theorem cnt_18 : cnt 18 = 907456 := by decide +kernel
theorem cnt_19 : cnt 19 = 1185088 := by decide +kernel
theorem cnt_20 : cnt 20 = 907456 := by decide +kernel
theorem cnt_21 : cnt 21 = 1185088 := by decide +kernel
theorem cnt_22 : cnt 22 = 1185088 := by decide +kernel
theorem cnt_23 : cnt 23 = 1350994 := by decide +kernel
theorem cnt_24 : cnt 24 = 907456 := by decide +kernel
theorem cnt_25 : cnt 25 = 1185088 := by decide +kernel
theorem cnt_26 : cnt 26 = 1185088 := by decide +kernel
theorem cnt_27 : cnt 27 = 1350994 := by decide +kernel
theorem cnt_28 : cnt 28 = 1185088 := by decide +kernel
theorem cnt_29 : cnt 29 = 1350994 := by decide +kernel
theorem cnt_30 : cnt 30 = 1350994 := by decide +kernel
theorem cnt_31 : cnt 31 = 1477346 := by decide +kernel

end HamEight
