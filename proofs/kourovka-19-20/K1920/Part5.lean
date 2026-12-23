module

public import K1920.Entry

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

/-! Part 6 of 8 of the table of all 374 subspaces: marks, basis, `r`, dimension of `Th`, and the
two counts. The kernel checks each line. -/

namespace K1920

def e235 : Ent := (603979905, [7, 26], 0, 2, 120, 0)
def e236 : Ent := (605569665, [7, 9, 19], 0, 3, 12, 0)
def e237 : Ent := (606372225, [7, 8, 18], 0, 3, 64, 0)
def e238 : Ent := (608311425, [7, 11, 17], 0, 3, 64, 0)
def e239 : Ent := (612443265, [7, 10, 16], 0, 3, 64, 0)
def e240 : Ent := (671088705, [6, 27], 0, 3, 288, 0)
def e241 : Ent := (672432705, [6, 9, 18], 0, 3, 16, 0)
def e242 : Ent := (673726785, [6, 8, 19], 0, 3, 64, 0)
def e243 : Ent := (675358785, [6, 11, 16], 0, 3, 16, 0)
def e244 : Ent := (679613505, [6, 10, 17], 0, 3, 28, 0)
def e245 : Ent := (805306371, [1, 28], 0, 2, 52, 0)
def e246 : Ent := (805515267, [1, 12, 16], 0, 3, 20, 0)
def e247 : Ent := (806141955, [1, 14, 18], 0, 2, 18, 0)
def e248 : Ent := (808452867, [1, 8, 20], 0, 3, 14, 0)
def e249 : Ent := (817892355, [1, 10, 22], 0, 2, 18, 0)
def e250 : Ent := (855638067, [1, 4, 24], 0, 3, 8, 0)
def e251 : Ent := (858993459, [1, 4, 8, 16], 0, 3, 2, 0)
def e252 : Ent := (869059635, [1, 4, 10, 18], 0, 3, 4, 0)
def e253 : Ent := (1006633155, [1, 6, 26], 0, 3, 42, 0)
def e254 : Ent := (1010615235, [1, 6, 8, 18], 0, 3, 6, 0)
def e255 : Ent := (1019428035, [1, 6, 10, 16], 0, 3, 6, 0)
def e256 : Ent := (1073741825, [30], 0, 1, 29, 4)
def e257 : Ent := (1073823745, [14, 16], 0, 3, 288, 0)
def e258 : Ent := (1073905665, [15, 17], 0, 2, 120, 0)
def e259 : Ent := (1074008065, [12, 18], 0, 3, 288, 0)
def e260 : Ent := (1074274305, [13, 19], 0, 2, 102, 0)
def e261 : Ent := (1074791425, [10, 20], 0, 3, 288, 0)
def e262 : Ent := (1075841025, [11, 21], 0, 2, 120, 0)
def e263 : Ent := (1077936385, [8, 22], 0, 3, 288, 0)
def e264 : Ent := (1082130945, [9, 23], 0, 2, 120, 0)
def e265 : Ent := (1090519105, [6, 24], 0, 3, 288, 0)
def e266 : Ent := (1091834945, [6, 10, 18], 0, 3, 16, 0)
def e267 : Ent := (1093150785, [6, 11, 19], 0, 3, 12, 0)
def e268 : Ent := (1094795585, [6, 8, 16], 0, 3, 16, 0)
def e269 : Ent := (1099072065, [6, 9, 17], 0, 3, 28, 0)
def e270 : Ent := (1107296385, [7, 25], 0, 2, 120, 0)
def e271 : Ent := (1108878465, [7, 10, 19], 0, 3, 12, 0)
def e272 : Ent := (1109661825, [7, 11, 18], 0, 3, 64, 0)
def e273 : Ent := (1111654785, [7, 8, 17], 0, 3, 64, 0)
def e274 : Ent := (1115767425, [7, 9, 16], 0, 3, 64, 0)
def e275 : Ent := (1140850705, [4, 26], 0, 2, 120, 0)
def e276 : Ent := (1141982225, [4, 10, 16], 0, 3, 12, 0)
def e277 : Ent := (1143113745, [4, 11, 17], 0, 3, 28, 0)
def e278 : Ent := (1145311505, [4, 8, 18], 0, 3, 12, 0)
def e279 : Ent := (1149772305, [4, 9, 19], 0, 3, 64, 0)
def e280 : Ent := (1207959585, [5, 27], 0, 3, 288, 0)
def e281 : Ent := (1209173025, [5, 10, 17], 0, 3, 16, 0)

theorem c235 : e235.ok = true := by decide +kernel
theorem c236 : e236.ok = true := by decide +kernel
theorem c237 : e237.ok = true := by decide +kernel
theorem c238 : e238.ok = true := by decide +kernel
theorem c239 : e239.ok = true := by decide +kernel
theorem c240 : e240.ok = true := by decide +kernel
theorem c241 : e241.ok = true := by decide +kernel
theorem c242 : e242.ok = true := by decide +kernel
theorem c243 : e243.ok = true := by decide +kernel
theorem c244 : e244.ok = true := by decide +kernel
theorem c245 : e245.ok = true := by decide +kernel
theorem c246 : e246.ok = true := by decide +kernel
theorem c247 : e247.ok = true := by decide +kernel
theorem c248 : e248.ok = true := by decide +kernel
theorem c249 : e249.ok = true := by decide +kernel
theorem c250 : e250.ok = true := by decide +kernel
theorem c251 : e251.ok = true := by decide +kernel
theorem c252 : e252.ok = true := by decide +kernel
theorem c253 : e253.ok = true := by decide +kernel
theorem c254 : e254.ok = true := by decide +kernel
theorem c255 : e255.ok = true := by decide +kernel
theorem c256 : e256.ok = true := by decide +kernel
theorem c257 : e257.ok = true := by decide +kernel
theorem c258 : e258.ok = true := by decide +kernel
theorem c259 : e259.ok = true := by decide +kernel
theorem c260 : e260.ok = true := by decide +kernel
theorem c261 : e261.ok = true := by decide +kernel
theorem c262 : e262.ok = true := by decide +kernel
theorem c263 : e263.ok = true := by decide +kernel
theorem c264 : e264.ok = true := by decide +kernel
theorem c265 : e265.ok = true := by decide +kernel
theorem c266 : e266.ok = true := by decide +kernel
theorem c267 : e267.ok = true := by decide +kernel
theorem c268 : e268.ok = true := by decide +kernel
theorem c269 : e269.ok = true := by decide +kernel
theorem c270 : e270.ok = true := by decide +kernel
theorem c271 : e271.ok = true := by decide +kernel
theorem c272 : e272.ok = true := by decide +kernel
theorem c273 : e273.ok = true := by decide +kernel
theorem c274 : e274.ok = true := by decide +kernel
theorem c275 : e275.ok = true := by decide +kernel
theorem c276 : e276.ok = true := by decide +kernel
theorem c277 : e277.ok = true := by decide +kernel
theorem c278 : e278.ok = true := by decide +kernel
theorem c279 : e279.ok = true := by decide +kernel
theorem c280 : e280.ok = true := by decide +kernel
theorem c281 : e281.ok = true := by decide +kernel

def EL5 : List Ent := [e235, e236, e237, e238, e239, e240, e241, e242, e243, e244, e245, e246, e247, e248, e249, e250, e251, e252, e253, e254, e255, e256, e257, e258, e259, e260, e261, e262, e263, e264, e265, e266, e267, e268, e269, e270, e271, e272, e273, e274, e275, e276, e277, e278, e279, e280, e281]

theorem ok5 : EL5.all Ent.ok = true := by
  simp only [EL5, List.all_cons, List.all_nil, Bool.and_true, c235, c236, c237, c238, c239, c240, c241, c242, c243, c244, c245, c246, c247, c248, c249, c250, c251, c252, c253, c254, c255, c256, c257, c258, c259, c260, c261, c262, c263, c264, c265, c266, c267, c268, c269, c270, c271, c272, c273, c274, c275, c276, c277, c278, c279, c280, c281]

theorem val5 : (EL5.map Ent.val).sum = 215318528 := by decide +kernel

theorem part5 : (EL5.map fun x => part x.1).sum = 215318528 := (sum_part EL5 ok5).trans val5

end K1920
