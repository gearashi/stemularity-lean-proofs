/-
Kernel computations: the number `cnt A` for A = 96, …, 127.  Each line is checked by the Lean
kernel's own arithmetic (`decide +kernel`); no compiled code is trusted.
-/
module

public import HamEight.Count2

@[expose] public section

-- one case at a time, to keep memory use low
set_option Elab.async false

namespace HamEight

theorem cnt_96 : cnt 96 = 907456 := by decide +kernel
theorem cnt_97 : cnt 97 = 1185088 := by decide +kernel
theorem cnt_98 : cnt 98 = 1185088 := by decide +kernel
theorem cnt_99 : cnt 99 = 1350994 := by decide +kernel
theorem cnt_100 : cnt 100 = 1185088 := by decide +kernel
theorem cnt_101 : cnt 101 = 1350994 := by decide +kernel
theorem cnt_102 : cnt 102 = 1350994 := by decide +kernel
theorem cnt_103 : cnt 103 = 1477346 := by decide +kernel
theorem cnt_104 : cnt 104 = 1185088 := by decide +kernel
theorem cnt_105 : cnt 105 = 1350994 := by decide +kernel
theorem cnt_106 : cnt 106 = 1350994 := by decide +kernel
theorem cnt_107 : cnt 107 = 1477346 := by decide +kernel
theorem cnt_108 : cnt 108 = 1350994 := by decide +kernel
theorem cnt_109 : cnt 109 = 1477346 := by decide +kernel
theorem cnt_110 : cnt 110 = 1477346 := by decide +kernel
theorem cnt_111 : cnt 111 = 1590484 := by decide +kernel
theorem cnt_112 : cnt 112 = 1185088 := by decide +kernel
theorem cnt_113 : cnt 113 = 1350994 := by decide +kernel
theorem cnt_114 : cnt 114 = 1350994 := by decide +kernel
theorem cnt_115 : cnt 115 = 1477346 := by decide +kernel
theorem cnt_116 : cnt 116 = 1350994 := by decide +kernel
theorem cnt_117 : cnt 117 = 1477346 := by decide +kernel
theorem cnt_118 : cnt 118 = 1477346 := by decide +kernel
theorem cnt_119 : cnt 119 = 1590484 := by decide +kernel
theorem cnt_120 : cnt 120 = 1350994 := by decide +kernel
theorem cnt_121 : cnt 121 = 1477346 := by decide +kernel
theorem cnt_122 : cnt 122 = 1477346 := by decide +kernel
theorem cnt_123 : cnt 123 = 1590484 := by decide +kernel
theorem cnt_124 : cnt 124 = 1477346 := by decide +kernel
theorem cnt_125 : cnt 125 = 1590484 := by decide +kernel
theorem cnt_126 : cnt 126 = 1590484 := by decide +kernel
theorem cnt_127 : cnt 127 = 1699012 := by decide +kernel

end HamEight
