module

public import K1920.Entry

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

/-! Part 8 of 8 of the table of all 374 subspaces: marks, basis, `r`, dimension of `Th`, and the
two counts. The kernel checks each line. -/

namespace K1920

def e329 : Ent := (2219315745, [5, 9, 19], 0, 3, 28, 0)
def e330 : Ent := (2223251745, [5, 8, 18], 0, 2, 20, 0)
def e331 : Ent := (2281701393, [4, 27], 0, 3, 288, 0)
def e332 : Ent := (2282850321, [4, 11, 16], 0, 3, 12, 0)
def e333 : Ent := (2283947025, [4, 10, 17], 0, 3, 28, 0)
def e334 : Ent := (2286166545, [4, 9, 18], 0, 3, 28, 0)
def e335 : Ent := (2290618641, [4, 8, 19], 0, 3, 8, 0)
def e336 : Ent := (2415919113, [3, 28], 0, 2, 102, 0)
def e337 : Ent := (2416336905, [3, 13, 17], 0, 3, 96, 0)
def e338 : Ent := (2416545801, [3, 12, 16], 0, 3, 24, 0)
def e339 : Ent := (2422212105, [3, 9, 21], 0, 3, 64, 0)
def e340 : Ent := (2425358601, [3, 8, 20], 0, 3, 168, 0)
def e341 : Ent := (2516582505, [3, 5, 25], 0, 3, 96, 0)
def e342 : Ent := (2523502185, [3, 5, 9, 16], 0, 3, 2, 0)
def e343 : Ent := (2526439785, [3, 5, 8, 17], 0, 3, 16, 0)
def e344 : Ent := (2566914201, [3, 4, 24], 0, 3, 24, 0)
def e345 : Ent := (2573624985, [3, 4, 9, 17], 0, 3, 4, 0)
def e346 : Ent := (2576980377, [3, 4, 8, 16], 0, 3, 4, 0)
def e347 : Ent := (2684354565, [2, 29], 0, 2, 52, 0)
def e348 : Ent := (2684723205, [2, 13, 16], 0, 3, 42, 0)
def e349 : Ent := (2685030405, [2, 12, 17], 0, 3, 14, 0)
def e350 : Ent := (2689600005, [2, 9, 20], 0, 3, 14, 0)
def e351 : Ent := (2694841605, [2, 8, 21], 0, 3, 14, 0)
def e352 : Ent := (2768240805, [2, 5, 24], 0, 3, 42, 0)
def e353 : Ent := (2774162085, [2, 5, 9, 17], 0, 3, 2, 0)
def e354 : Ent := (2779096485, [2, 5, 8, 16], 0, 3, 6, 0)
def e355 : Ent := (2852126805, [2, 4, 25], 0, 3, 8, 0)
def e356 : Ent := (2857740885, [2, 4, 9, 16], 0, 3, 2, 0)
def e357 : Ent := (2863289685, [2, 4, 8, 17], 0, 3, 2, 0)
def e358 : Ent := (3221225475, [1, 30], 0, 2, 52, 0)
def e359 : Ent := (3221471235, [1, 14, 16], 0, 3, 42, 0)
def e360 : Ent := (3222024195, [1, 12, 18], 0, 3, 14, 0)
def e361 : Ent := (3224374275, [1, 10, 20], 0, 3, 14, 0)
def e362 : Ent := (3233809155, [1, 8, 22], 0, 3, 14, 0)
def e363 : Ent := (3271557315, [1, 6, 24], 0, 3, 42, 0)
def e364 : Ent := (3275504835, [1, 6, 10, 18], 0, 3, 2, 0)
def e365 : Ent := (3284386755, [1, 6, 8, 16], 0, 3, 6, 0)
def e366 : Ent := (3422552115, [1, 4, 26], 0, 3, 8, 0)
def e367 : Ent := (3425946675, [1, 4, 10, 16], 0, 3, 2, 0)
def e368 : Ent := (3435934515, [1, 4, 8, 18], 0, 3, 2, 0)
def e369 : Ent := (4026531855, [1, 2, 28], 0, 3, 24, 0)
def e370 : Ent := (4027576335, [1, 2, 12, 16], 0, 3, 4, 0)
def e371 : Ent := (4042264335, [1, 2, 8, 20], 0, 3, 6, 0)
def e372 : Ent := (4278190335, [1, 2, 4, 24], 0, 3, 4, 0)
def e373 : Ent := (4294967295, [1, 2, 4, 8, 16], 0, 3, 2, 0)

theorem c329 : e329.ok = true := by decide +kernel
theorem c330 : e330.ok = true := by decide +kernel
theorem c331 : e331.ok = true := by decide +kernel
theorem c332 : e332.ok = true := by decide +kernel
theorem c333 : e333.ok = true := by decide +kernel
theorem c334 : e334.ok = true := by decide +kernel
theorem c335 : e335.ok = true := by decide +kernel
theorem c336 : e336.ok = true := by decide +kernel
theorem c337 : e337.ok = true := by decide +kernel
theorem c338 : e338.ok = true := by decide +kernel
theorem c339 : e339.ok = true := by decide +kernel
theorem c340 : e340.ok = true := by decide +kernel
theorem c341 : e341.ok = true := by decide +kernel
theorem c342 : e342.ok = true := by decide +kernel
theorem c343 : e343.ok = true := by decide +kernel
theorem c344 : e344.ok = true := by decide +kernel
theorem c345 : e345.ok = true := by decide +kernel
theorem c346 : e346.ok = true := by decide +kernel
theorem c347 : e347.ok = true := by decide +kernel
theorem c348 : e348.ok = true := by decide +kernel
theorem c349 : e349.ok = true := by decide +kernel
theorem c350 : e350.ok = true := by decide +kernel
theorem c351 : e351.ok = true := by decide +kernel
theorem c352 : e352.ok = true := by decide +kernel
theorem c353 : e353.ok = true := by decide +kernel
theorem c354 : e354.ok = true := by decide +kernel
theorem c355 : e355.ok = true := by decide +kernel
theorem c356 : e356.ok = true := by decide +kernel
theorem c357 : e357.ok = true := by decide +kernel
theorem c358 : e358.ok = true := by decide +kernel
theorem c359 : e359.ok = true := by decide +kernel
theorem c360 : e360.ok = true := by decide +kernel
theorem c361 : e361.ok = true := by decide +kernel
theorem c362 : e362.ok = true := by decide +kernel
theorem c363 : e363.ok = true := by decide +kernel
theorem c364 : e364.ok = true := by decide +kernel
theorem c365 : e365.ok = true := by decide +kernel
theorem c366 : e366.ok = true := by decide +kernel
theorem c367 : e367.ok = true := by decide +kernel
theorem c368 : e368.ok = true := by decide +kernel
theorem c369 : e369.ok = true := by decide +kernel
theorem c370 : e370.ok = true := by decide +kernel
theorem c371 : e371.ok = true := by decide +kernel
theorem c372 : e372.ok = true := by decide +kernel
theorem c373 : e373.ok = true := by decide +kernel

def EL7 : List Ent := [e329, e330, e331, e332, e333, e334, e335, e336, e337, e338, e339, e340, e341, e342, e343, e344, e345, e346, e347, e348, e349, e350, e351, e352, e353, e354, e355, e356, e357, e358, e359, e360, e361, e362, e363, e364, e365, e366, e367, e368, e369, e370, e371, e372, e373]

theorem ok7 : EL7.all Ent.ok = true := by
  simp only [EL7, List.all_cons, List.all_nil, Bool.and_true, c329, c330, c331, c332, c333, c334, c335, c336, c337, c338, c339, c340, c341, c342, c343, c344, c345, c346, c347, c348, c349, c350, c351, c352, c353, c354, c355, c356, c357, c358, c359, c360, c361, c362, c363, c364, c365, c366, c367, c368, c369, c370, c371, c372, c373]

theorem val7 : (EL7.map Ent.val).sum = 292519936 := by decide +kernel

theorem part7 : (EL7.map fun x => part x.1).sum = 292519936 := (sum_part EL7 ok7).trans val7

end K1920
