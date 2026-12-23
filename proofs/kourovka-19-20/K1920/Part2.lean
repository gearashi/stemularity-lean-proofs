module

public import K1920.Entry

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

/-! Part 3 of 8 of the table of all 374 subspaces: marks, basis, `r`, dimension of `Th`, and the
two counts. The kernel checks each line. -/

namespace K1920

def e94 : Ent := (4456465, [4, 18], 0, 3, 288, 0)
def e95 : Ent := (4718625, [5, 19], 0, 2, 120, 0)
def e96 : Ent := (5242885, [2, 20], 0, 2, 52, 0)
def e97 : Ent := (5570645, [2, 4, 16], 0, 3, 16, 0)
def e98 : Ent := (5898405, [2, 5, 17], 0, 3, 14, 0)
def e99 : Ent := (6291465, [3, 21], 0, 2, 120, 0)
def e100 : Ent := (6684825, [3, 4, 17], 0, 3, 24, 0)
def e101 : Ent := (6881385, [3, 5, 16], 0, 3, 64, 0)
def e102 : Ent := (8388609, [23], 0, 1, 29, 4)
def e103 : Ent := (8454273, [7, 16], 0, 3, 288, 0)
def e104 : Ent := (8519745, [6, 17], 0, 2, 120, 0)
def e105 : Ent := (8650785, [5, 18], 0, 2, 120, 0)
def e106 : Ent := (8912913, [4, 19], 0, 3, 288, 0)
def e107 : Ent := (9437193, [3, 20], 0, 2, 102, 0)
def e108 : Ent := (9830505, [3, 5, 17], 0, 3, 64, 0)
def e109 : Ent := (10027161, [3, 4, 16], 0, 3, 48, 0)
def e110 : Ent := (10485765, [2, 21], 0, 2, 52, 0)
def e111 : Ent := (10813605, [2, 5, 16], 0, 3, 14, 0)
def e112 : Ent := (11141205, [2, 4, 17], 0, 3, 16, 0)
def e113 : Ent := (12582915, [1, 22], 0, 2, 52, 0)
def e114 : Ent := (12779715, [1, 6, 16], 0, 3, 14, 0)
def e115 : Ent := (13369395, [1, 4, 18], 0, 3, 16, 0)
def e116 : Ent := (15728655, [1, 2, 20], 0, 3, 24, 0)
def e117 : Ent := (16711935, [1, 2, 4, 16], 0, 3, 4, 0)
def e118 : Ent := (16777217, [24], 0, 1, 29, 4)
def e119 : Ent := (16843009, [8, 16], 0, 2, 120, 0)
def e120 : Ent := (16908801, [9, 17], 0, 2, 120, 0)
def e121 : Ent := (17040385, [10, 18], 0, 2, 120, 0)
def e122 : Ent := (17303553, [11, 19], 0, 3, 288, 0)
def e123 : Ent := (17829889, [12, 20], 0, 3, 288, 0)
def e124 : Ent := (18882561, [13, 21], 0, 3, 288, 0)
def e125 : Ent := (20987905, [14, 22], 0, 3, 288, 0)
def e126 : Ent := (25198593, [15, 23], 0, 3, 288, 0)
def e127 : Ent := (33554433, [25], 0, 1, 29, 4)
def e128 : Ent := (33620481, [9, 16], 0, 2, 102, 0)
def e129 : Ent := (33685761, [8, 17], 0, 2, 120, 0)
def e130 : Ent := (33818625, [11, 18], 0, 3, 288, 0)
def e131 : Ent := (34079745, [10, 19], 0, 3, 288, 0)
def e132 : Ent := (34611201, [13, 20], 0, 3, 288, 0)
def e133 : Ent := (35655681, [12, 21], 0, 2, 120, 0)
def e134 : Ent := (37781505, [15, 22], 0, 3, 288, 0)
def e135 : Ent := (41959425, [14, 23], 0, 2, 120, 0)
def e136 : Ent := (50331651, [1, 24], 0, 2, 52, 0)
def e137 : Ent := (50529027, [1, 8, 16], 0, 2, 18, 0)
def e138 : Ent := (51121155, [1, 10, 18], 0, 3, 20, 0)
def e139 : Ent := (53489667, [1, 12, 20], 0, 3, 20, 0)
def e140 : Ent := (62963715, [1, 14, 22], 0, 3, 20, 0)

theorem c94 : e94.ok = true := by decide +kernel
theorem c95 : e95.ok = true := by decide +kernel
theorem c96 : e96.ok = true := by decide +kernel
theorem c97 : e97.ok = true := by decide +kernel
theorem c98 : e98.ok = true := by decide +kernel
theorem c99 : e99.ok = true := by decide +kernel
theorem c100 : e100.ok = true := by decide +kernel
theorem c101 : e101.ok = true := by decide +kernel
theorem c102 : e102.ok = true := by decide +kernel
theorem c103 : e103.ok = true := by decide +kernel
theorem c104 : e104.ok = true := by decide +kernel
theorem c105 : e105.ok = true := by decide +kernel
theorem c106 : e106.ok = true := by decide +kernel
theorem c107 : e107.ok = true := by decide +kernel
theorem c108 : e108.ok = true := by decide +kernel
theorem c109 : e109.ok = true := by decide +kernel
theorem c110 : e110.ok = true := by decide +kernel
theorem c111 : e111.ok = true := by decide +kernel
theorem c112 : e112.ok = true := by decide +kernel
theorem c113 : e113.ok = true := by decide +kernel
theorem c114 : e114.ok = true := by decide +kernel
theorem c115 : e115.ok = true := by decide +kernel
theorem c116 : e116.ok = true := by decide +kernel
theorem c117 : e117.ok = true := by decide +kernel
theorem c118 : e118.ok = true := by decide +kernel
theorem c119 : e119.ok = true := by decide +kernel
theorem c120 : e120.ok = true := by decide +kernel
theorem c121 : e121.ok = true := by decide +kernel
theorem c122 : e122.ok = true := by decide +kernel
theorem c123 : e123.ok = true := by decide +kernel
theorem c124 : e124.ok = true := by decide +kernel
theorem c125 : e125.ok = true := by decide +kernel
theorem c126 : e126.ok = true := by decide +kernel
theorem c127 : e127.ok = true := by decide +kernel
theorem c128 : e128.ok = true := by decide +kernel
theorem c129 : e129.ok = true := by decide +kernel
theorem c130 : e130.ok = true := by decide +kernel
theorem c131 : e131.ok = true := by decide +kernel
theorem c132 : e132.ok = true := by decide +kernel
theorem c133 : e133.ok = true := by decide +kernel
theorem c134 : e134.ok = true := by decide +kernel
theorem c135 : e135.ok = true := by decide +kernel
theorem c136 : e136.ok = true := by decide +kernel
theorem c137 : e137.ok = true := by decide +kernel
theorem c138 : e138.ok = true := by decide +kernel
theorem c139 : e139.ok = true := by decide +kernel
theorem c140 : e140.ok = true := by decide +kernel

def EL2 : List Ent := [e94, e95, e96, e97, e98, e99, e100, e101, e102, e103, e104, e105, e106, e107, e108, e109, e110, e111, e112, e113, e114, e115, e116, e117, e118, e119, e120, e121, e122, e123, e124, e125, e126, e127, e128, e129, e130, e131, e132, e133, e134, e135, e136, e137, e138, e139, e140]

theorem ok2 : EL2.all Ent.ok = true := by
  simp only [EL2, List.all_cons, List.all_nil, Bool.and_true, c94, c95, c96, c97, c98, c99, c100, c101, c102, c103, c104, c105, c106, c107, c108, c109, c110, c111, c112, c113, c114, c115, c116, c117, c118, c119, c120, c121, c122, c123, c124, c125, c126, c127, c128, c129, c130, c131, c132, c133, c134, c135, c136, c137, c138, c139, c140]

theorem val2 : (EL2.map Ent.val).sum = 191299584 := by decide +kernel

theorem part2 : (EL2.map fun x => part x.1).sum = 191299584 := (sum_part EL2 ok2).trans val2

end K1920
