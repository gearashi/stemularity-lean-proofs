/-
Kernel computations: the number `cnt A` for A = 32, …, 63.  Each line is checked by the Lean
kernel's own arithmetic (`decide +kernel`); no compiled code is trusted.
-/
module

public import HamEight.Count0

@[expose] public section

-- one case at a time, to keep memory use low
set_option Elab.async false

namespace HamEight

theorem cnt_32 : cnt 32 = 0 := by decide +kernel
theorem cnt_33 : cnt 33 = 907456 := by decide +kernel
theorem cnt_34 : cnt 34 = 907456 := by decide +kernel
theorem cnt_35 : cnt 35 = 1185088 := by decide +kernel
theorem cnt_36 : cnt 36 = 907456 := by decide +kernel
theorem cnt_37 : cnt 37 = 1185088 := by decide +kernel
theorem cnt_38 : cnt 38 = 1185088 := by decide +kernel
theorem cnt_39 : cnt 39 = 1350994 := by decide +kernel
theorem cnt_40 : cnt 40 = 907456 := by decide +kernel
theorem cnt_41 : cnt 41 = 1185088 := by decide +kernel
theorem cnt_42 : cnt 42 = 1185088 := by decide +kernel
theorem cnt_43 : cnt 43 = 1350994 := by decide +kernel
theorem cnt_44 : cnt 44 = 1185088 := by decide +kernel
theorem cnt_45 : cnt 45 = 1350994 := by decide +kernel
theorem cnt_46 : cnt 46 = 1350994 := by decide +kernel
theorem cnt_47 : cnt 47 = 1477346 := by decide +kernel
theorem cnt_48 : cnt 48 = 907456 := by decide +kernel
theorem cnt_49 : cnt 49 = 1185088 := by decide +kernel
theorem cnt_50 : cnt 50 = 1185088 := by decide +kernel
theorem cnt_51 : cnt 51 = 1350994 := by decide +kernel
theorem cnt_52 : cnt 52 = 1185088 := by decide +kernel
theorem cnt_53 : cnt 53 = 1350994 := by decide +kernel
theorem cnt_54 : cnt 54 = 1350994 := by decide +kernel
theorem cnt_55 : cnt 55 = 1477346 := by decide +kernel
theorem cnt_56 : cnt 56 = 1185088 := by decide +kernel
theorem cnt_57 : cnt 57 = 1350994 := by decide +kernel
theorem cnt_58 : cnt 58 = 1350994 := by decide +kernel
theorem cnt_59 : cnt 59 = 1477346 := by decide +kernel
theorem cnt_60 : cnt 60 = 1350994 := by decide +kernel
theorem cnt_61 : cnt 61 = 1477346 := by decide +kernel
theorem cnt_62 : cnt 62 = 1477346 := by decide +kernel
theorem cnt_63 : cnt 63 = 1590484 := by decide +kernel

end HamEight
