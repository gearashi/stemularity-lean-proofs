/-
Kernel computations: the number `cnt A` for A = 64, …, 95.  Each line is checked by the Lean
kernel's own arithmetic (`decide +kernel`); no compiled code is trusted.
-/
module

public import HamEight.Search

@[expose] public section

-- one case at a time, to keep memory use low
set_option Elab.async false

namespace HamEight

theorem cnt_64 : cnt 64 = 0 := by decide +kernel
theorem cnt_65 : cnt 65 = 907456 := by decide +kernel
theorem cnt_66 : cnt 66 = 907456 := by decide +kernel
theorem cnt_67 : cnt 67 = 1185088 := by decide +kernel
theorem cnt_68 : cnt 68 = 907456 := by decide +kernel
theorem cnt_69 : cnt 69 = 1185088 := by decide +kernel
theorem cnt_70 : cnt 70 = 1185088 := by decide +kernel
theorem cnt_71 : cnt 71 = 1350994 := by decide +kernel
theorem cnt_72 : cnt 72 = 907456 := by decide +kernel
theorem cnt_73 : cnt 73 = 1185088 := by decide +kernel
theorem cnt_74 : cnt 74 = 1185088 := by decide +kernel
theorem cnt_75 : cnt 75 = 1350994 := by decide +kernel
theorem cnt_76 : cnt 76 = 1185088 := by decide +kernel
theorem cnt_77 : cnt 77 = 1350994 := by decide +kernel
theorem cnt_78 : cnt 78 = 1350994 := by decide +kernel
theorem cnt_79 : cnt 79 = 1477346 := by decide +kernel
theorem cnt_80 : cnt 80 = 907456 := by decide +kernel
theorem cnt_81 : cnt 81 = 1185088 := by decide +kernel
theorem cnt_82 : cnt 82 = 1185088 := by decide +kernel
theorem cnt_83 : cnt 83 = 1350994 := by decide +kernel
theorem cnt_84 : cnt 84 = 1185088 := by decide +kernel
theorem cnt_85 : cnt 85 = 1350994 := by decide +kernel
theorem cnt_86 : cnt 86 = 1350994 := by decide +kernel
theorem cnt_87 : cnt 87 = 1477346 := by decide +kernel
theorem cnt_88 : cnt 88 = 1185088 := by decide +kernel
theorem cnt_89 : cnt 89 = 1350994 := by decide +kernel
theorem cnt_90 : cnt 90 = 1350994 := by decide +kernel
theorem cnt_91 : cnt 91 = 1477346 := by decide +kernel
theorem cnt_92 : cnt 92 = 1350994 := by decide +kernel
theorem cnt_93 : cnt 93 = 1477346 := by decide +kernel
theorem cnt_94 : cnt 94 = 1477346 := by decide +kernel
theorem cnt_95 : cnt 95 = 1590484 := by decide +kernel

end HamEight
