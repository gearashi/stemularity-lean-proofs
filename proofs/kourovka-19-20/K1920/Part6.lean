module

public import K1920.Entry

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

/-! Part 7 of 8 of the table of all 374 subspaces: marks, basis, `r`, dimension of `Th`, and the
two counts. The kernel checks each line. -/

namespace K1920

def e282 : Ent := (1210140705, [5, 11, 16], 0, 3, 16, 0)
def e283 : Ent := (1212686625, [5, 8, 19], 0, 3, 64, 0)
def e284 : Ent := (1216614945, [5, 9, 18], 0, 3, 28, 0)
def e285 : Ent := (1342177285, [2, 28], 0, 2, 52, 0)
def e286 : Ent := (1342525445, [2, 12, 16], 0, 3, 20, 0)
def e287 : Ent := (1342873605, [2, 13, 17], 0, 2, 18, 0)
def e288 : Ent := (1347421445, [2, 8, 20], 0, 3, 14, 0)
def e289 : Ent := (1352665605, [2, 9, 21], 0, 2, 18, 0)
def e290 : Ent := (1426063445, [2, 4, 24], 0, 3, 8, 0)
def e291 : Ent := (1431655765, [2, 4, 8, 16], 0, 3, 2, 0)
def e292 : Ent := (1437248085, [2, 4, 9, 17], 0, 3, 4, 0)
def e293 : Ent := (1509949605, [2, 5, 25], 0, 3, 42, 0)
def e294 : Ent := (1515890085, [2, 5, 8, 17], 0, 3, 6, 0)
def e295 : Ent := (1520786085, [2, 5, 9, 16], 0, 3, 6, 0)
def e296 : Ent := (1610612745, [3, 29], 0, 2, 120, 0)
def e297 : Ent := (1611042825, [3, 12, 17], 0, 3, 64, 0)
def e298 : Ent := (1611227145, [3, 13, 16], 0, 3, 24, 0)
def e299 : Ent := (1616906505, [3, 8, 21], 0, 3, 64, 0)
def e300 : Ent := (1620051465, [3, 9, 20], 0, 3, 64, 0)
def e301 : Ent := (1711276185, [3, 4, 25], 0, 2, 20, 0)
def e302 : Ent := (1718000025, [3, 4, 8, 17], 0, 3, 4, 0)
def e303 : Ent := (1721329305, [3, 4, 9, 16], 0, 3, 4, 0)
def e304 : Ent := (1761607785, [3, 5, 24], 0, 3, 24, 0)
def e305 : Ent := (1768515945, [3, 5, 8, 16], 0, 3, 2, 0)
def e306 : Ent := (1771476585, [3, 5, 9, 17], 0, 3, 4, 0)
def e307 : Ent := (2147483649, [31], 0, 1, 29, 4)
def e308 : Ent := (2147581953, [15, 16], 0, 2, 120, 0)
def e309 : Ent := (2147631105, [14, 17], 0, 2, 120, 0)
def e310 : Ent := (2147753985, [13, 18], 0, 2, 120, 0)
def e311 : Ent := (2148012033, [12, 19], 0, 3, 288, 0)
def e312 : Ent := (2148534273, [11, 20], 0, 2, 102, 0)
def e313 : Ent := (2149581825, [10, 21], 0, 3, 288, 0)
def e314 : Ent := (2151678465, [9, 22], 0, 3, 288, 0)
def e315 : Ent := (2155872513, [8, 23], 0, 2, 102, 0)
def e316 : Ent := (2164260993, [7, 24], 0, 2, 120, 0)
def e317 : Ent := (2165840001, [7, 11, 19], 0, 3, 12, 0)
def e318 : Ent := (2166629505, [7, 10, 18], 0, 3, 64, 0)
def e319 : Ent := (2168603265, [7, 9, 17], 0, 3, 64, 0)
def e320 : Ent := (2172748161, [7, 8, 16], 0, 3, 64, 0)
def e321 : Ent := (2181038145, [6, 25], 0, 2, 120, 0)
def e322 : Ent := (2182359105, [6, 11, 18], 0, 3, 24, 0)
def e323 : Ent := (2183664705, [6, 10, 19], 0, 3, 28, 0)
def e324 : Ent := (2185331265, [6, 9, 16], 0, 3, 12, 0)
def e325 : Ent := (2189574465, [6, 8, 17], 0, 2, 20, 0)
def e326 : Ent := (2214592545, [5, 26], 0, 2, 120, 0)
def e327 : Ent := (2215790625, [5, 11, 17], 0, 3, 24, 0)
def e328 : Ent := (2216789025, [5, 10, 16], 0, 3, 12, 0)

theorem c282 : e282.ok = true := by decide +kernel
theorem c283 : e283.ok = true := by decide +kernel
theorem c284 : e284.ok = true := by decide +kernel
theorem c285 : e285.ok = true := by decide +kernel
theorem c286 : e286.ok = true := by decide +kernel
theorem c287 : e287.ok = true := by decide +kernel
theorem c288 : e288.ok = true := by decide +kernel
theorem c289 : e289.ok = true := by decide +kernel
theorem c290 : e290.ok = true := by decide +kernel
theorem c291 : e291.ok = true := by decide +kernel
theorem c292 : e292.ok = true := by decide +kernel
theorem c293 : e293.ok = true := by decide +kernel
theorem c294 : e294.ok = true := by decide +kernel
theorem c295 : e295.ok = true := by decide +kernel
theorem c296 : e296.ok = true := by decide +kernel
theorem c297 : e297.ok = true := by decide +kernel
theorem c298 : e298.ok = true := by decide +kernel
theorem c299 : e299.ok = true := by decide +kernel
theorem c300 : e300.ok = true := by decide +kernel
theorem c301 : e301.ok = true := by decide +kernel
theorem c302 : e302.ok = true := by decide +kernel
theorem c303 : e303.ok = true := by decide +kernel
theorem c304 : e304.ok = true := by decide +kernel
theorem c305 : e305.ok = true := by decide +kernel
theorem c306 : e306.ok = true := by decide +kernel
theorem c307 : e307.ok = true := by decide +kernel
theorem c308 : e308.ok = true := by decide +kernel
theorem c309 : e309.ok = true := by decide +kernel
theorem c310 : e310.ok = true := by decide +kernel
theorem c311 : e311.ok = true := by decide +kernel
theorem c312 : e312.ok = true := by decide +kernel
theorem c313 : e313.ok = true := by decide +kernel
theorem c314 : e314.ok = true := by decide +kernel
theorem c315 : e315.ok = true := by decide +kernel
theorem c316 : e316.ok = true := by decide +kernel
theorem c317 : e317.ok = true := by decide +kernel
theorem c318 : e318.ok = true := by decide +kernel
theorem c319 : e319.ok = true := by decide +kernel
theorem c320 : e320.ok = true := by decide +kernel
theorem c321 : e321.ok = true := by decide +kernel
theorem c322 : e322.ok = true := by decide +kernel
theorem c323 : e323.ok = true := by decide +kernel
theorem c324 : e324.ok = true := by decide +kernel
theorem c325 : e325.ok = true := by decide +kernel
theorem c326 : e326.ok = true := by decide +kernel
theorem c327 : e327.ok = true := by decide +kernel
theorem c328 : e328.ok = true := by decide +kernel

def EL6 : List Ent := [e282, e283, e284, e285, e286, e287, e288, e289, e290, e291, e292, e293, e294, e295, e296, e297, e298, e299, e300, e301, e302, e303, e304, e305, e306, e307, e308, e309, e310, e311, e312, e313, e314, e315, e316, e317, e318, e319, e320, e321, e322, e323, e324, e325, e326, e327, e328]

theorem ok6 : EL6.all Ent.ok = true := by
  simp only [EL6, List.all_cons, List.all_nil, Bool.and_true, c282, c283, c284, c285, c286, c287, c288, c289, c290, c291, c292, c293, c294, c295, c296, c297, c298, c299, c300, c301, c302, c303, c304, c305, c306, c307, c308, c309, c310, c311, c312, c313, c314, c315, c316, c317, c318, c319, c320, c321, c322, c323, c324, c325, c326, c327, c328]

theorem val6 : (EL6.map Ent.val).sum = 316243968 := by decide +kernel

theorem part6 : (EL6.map fun x => part x.1).sum = 316243968 := (sum_part EL6 ok6).trans val6

end K1920
