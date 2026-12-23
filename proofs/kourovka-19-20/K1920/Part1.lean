module

public import K1920.Entry

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

/-! Part 2 of 8 of the table of all 374 subspaces: marks, basis, `r`, dimension of `Th`, and the
two counts. The kernel checks each line. -/

namespace K1920

def e47 : Ent := (23205, [2, 5, 9], 0, 3, 42, 0)
def e48 : Ent := (24585, [3, 13], 0, 2, 120, 0)
def e49 : Ent := (26265, [3, 4, 9], 0, 3, 96, 0)
def e50 : Ent := (26985, [3, 5, 8], 0, 3, 64, 0)
def e51 : Ent := (32769, [15], 0, 1, 29, 4)
def e52 : Ent := (33153, [7, 8], 0, 2, 120, 0)
def e53 : Ent := (33345, [6, 9], 0, 3, 288, 0)
def e54 : Ent := (33825, [5, 10], 0, 3, 288, 0)
def e55 : Ent := (34833, [4, 11], 0, 2, 120, 0)
def e56 : Ent := (36873, [3, 12], 0, 2, 102, 0)
def e57 : Ent := (38505, [3, 5, 9], 0, 3, 64, 0)
def e58 : Ent := (39321, [3, 4, 8], 0, 2, 6, 0)
def e59 : Ent := (40965, [2, 13], 0, 2, 52, 0)
def e60 : Ent := (42405, [2, 5, 8], 0, 3, 42, 0)
def e61 : Ent := (43605, [2, 4, 9], 0, 3, 16, 0)
def e62 : Ent := (49155, [1, 14], 0, 2, 52, 0)
def e63 : Ent := (50115, [1, 6, 8], 0, 3, 42, 0)
def e64 : Ent := (52275, [1, 4, 10], 0, 3, 16, 0)
def e65 : Ent := (61455, [1, 2, 12], 0, 3, 24, 0)
def e66 : Ent := (65535, [1, 2, 4, 8], 0, 3, 4, 0)
def e67 : Ent := (65537, [16], 0, 1, 29, 4)
def e68 : Ent := (131073, [17], 0, 1, 29, 4)
def e69 : Ent := (196611, [1, 16], 0, 2, 52, 0)
def e70 : Ent := (262145, [18], 0, 1, 29, 4)
def e71 : Ent := (327685, [2, 16], 0, 2, 52, 0)
def e72 : Ent := (393225, [3, 17], 0, 2, 120, 0)
def e73 : Ent := (524289, [19], 0, 1, 29, 4)
def e74 : Ent := (589833, [3, 16], 0, 2, 102, 0)
def e75 : Ent := (655365, [2, 17], 0, 2, 52, 0)
def e76 : Ent := (786435, [1, 18], 0, 2, 52, 0)
def e77 : Ent := (983055, [1, 2, 16], 0, 3, 24, 0)
def e78 : Ent := (1048577, [20], 0, 1, 29, 4)
def e79 : Ent := (1114129, [4, 16], 0, 3, 288, 0)
def e80 : Ent := (1179681, [5, 17], 0, 3, 288, 0)
def e81 : Ent := (1310785, [6, 18], 0, 3, 288, 0)
def e82 : Ent := (1572993, [7, 19], 0, 3, 288, 0)
def e83 : Ent := (2097153, [21], 0, 1, 29, 4)
def e84 : Ent := (2162721, [5, 16], 0, 3, 288, 0)
def e85 : Ent := (2228241, [4, 17], 0, 3, 288, 0)
def e86 : Ent := (2359425, [7, 18], 0, 2, 102, 0)
def e87 : Ent := (2621505, [6, 19], 0, 2, 120, 0)
def e88 : Ent := (3145731, [1, 20], 0, 2, 52, 0)
def e89 : Ent := (3342387, [1, 4, 16], 0, 3, 16, 0)
def e90 : Ent := (3932355, [1, 6, 18], 0, 3, 14, 0)
def e91 : Ent := (4194305, [22], 0, 1, 29, 4)
def e92 : Ent := (4259905, [6, 16], 0, 3, 288, 0)
def e93 : Ent := (4325505, [7, 17], 0, 2, 102, 0)

theorem c47 : e47.ok = true := by decide +kernel
theorem c48 : e48.ok = true := by decide +kernel
theorem c49 : e49.ok = true := by decide +kernel
theorem c50 : e50.ok = true := by decide +kernel
theorem c51 : e51.ok = true := by decide +kernel
theorem c52 : e52.ok = true := by decide +kernel
theorem c53 : e53.ok = true := by decide +kernel
theorem c54 : e54.ok = true := by decide +kernel
theorem c55 : e55.ok = true := by decide +kernel
theorem c56 : e56.ok = true := by decide +kernel
theorem c57 : e57.ok = true := by decide +kernel
theorem c58 : e58.ok = true := by decide +kernel
theorem c59 : e59.ok = true := by decide +kernel
theorem c60 : e60.ok = true := by decide +kernel
theorem c61 : e61.ok = true := by decide +kernel
theorem c62 : e62.ok = true := by decide +kernel
theorem c63 : e63.ok = true := by decide +kernel
theorem c64 : e64.ok = true := by decide +kernel
theorem c65 : e65.ok = true := by decide +kernel
theorem c66 : e66.ok = true := by decide +kernel
theorem c67 : e67.ok = true := by decide +kernel
theorem c68 : e68.ok = true := by decide +kernel
theorem c69 : e69.ok = true := by decide +kernel
theorem c70 : e70.ok = true := by decide +kernel
theorem c71 : e71.ok = true := by decide +kernel
theorem c72 : e72.ok = true := by decide +kernel
theorem c73 : e73.ok = true := by decide +kernel
theorem c74 : e74.ok = true := by decide +kernel
theorem c75 : e75.ok = true := by decide +kernel
theorem c76 : e76.ok = true := by decide +kernel
theorem c77 : e77.ok = true := by decide +kernel
theorem c78 : e78.ok = true := by decide +kernel
theorem c79 : e79.ok = true := by decide +kernel
theorem c80 : e80.ok = true := by decide +kernel
theorem c81 : e81.ok = true := by decide +kernel
theorem c82 : e82.ok = true := by decide +kernel
theorem c83 : e83.ok = true := by decide +kernel
theorem c84 : e84.ok = true := by decide +kernel
theorem c85 : e85.ok = true := by decide +kernel
theorem c86 : e86.ok = true := by decide +kernel
theorem c87 : e87.ok = true := by decide +kernel
theorem c88 : e88.ok = true := by decide +kernel
theorem c89 : e89.ok = true := by decide +kernel
theorem c90 : e90.ok = true := by decide +kernel
theorem c91 : e91.ok = true := by decide +kernel
theorem c92 : e92.ok = true := by decide +kernel
theorem c93 : e93.ok = true := by decide +kernel

def EL1 : List Ent := [e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57, e58, e59, e60, e61, e62, e63, e64, e65, e66, e67, e68, e69, e70, e71, e72, e73, e74, e75, e76, e77, e78, e79, e80, e81, e82, e83, e84, e85, e86, e87, e88, e89, e90, e91, e92, e93]

theorem ok1 : EL1.all Ent.ok = true := by
  simp only [EL1, List.all_cons, List.all_nil, Bool.and_true, c47, c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59, c60, c61, c62, c63, c64, c65, c66, c67, c68, c69, c70, c71, c72, c73, c74, c75, c76, c77, c78, c79, c80, c81, c82, c83, c84, c85, c86, c87, c88, c89, c90, c91, c92, c93]

theorem val1 : (EL1.map Ent.val).sum = 175210496 := by decide +kernel

theorem part1 : (EL1.map fun x => part x.1).sum = 175210496 := (sum_part EL1 ok1).trans val1

end K1920
