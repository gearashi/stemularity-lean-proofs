module

public import K1920.Entry

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

/-! Part 1 of 8 of the table of all 374 subspaces: marks, basis, `r`, dimension of `Th`, and the
two counts. The kernel checks each line. -/

namespace K1920

def e0 : Ent := (1, [], 0, 0, 1, 2)
def e1 : Ent := (3, [], 1, 0, 1, 2)
def e2 : Ent := (5, [], 2, 0, 1, 2)
def e3 : Ent := (9, [3], 0, 1, 29, 4)
def e4 : Ent := (15, [1, 2], 0, 1, 2, 0)
def e5 : Ent := (17, [4], 0, 1, 29, 4)
def e6 : Ent := (33, [5], 0, 1, 29, 4)
def e7 : Ent := (51, [4], 1, 1, 29, 4)
def e8 : Ent := (65, [6], 0, 1, 29, 4)
def e9 : Ent := (85, [4], 2, 1, 29, 4)
def e10 : Ent := (105, [3, 5], 0, 2, 120, 0)
def e11 : Ent := (129, [7], 0, 1, 29, 4)
def e12 : Ent := (153, [3, 4], 0, 2, 102, 0)
def e13 : Ent := (165, [2, 5], 0, 2, 52, 0)
def e14 : Ent := (195, [1, 6], 0, 2, 52, 0)
def e15 : Ent := (255, [1, 2, 4], 0, 2, 2, 0)
def e16 : Ent := (257, [8], 0, 1, 29, 4)
def e17 : Ent := (513, [9], 0, 1, 29, 4)
def e18 : Ent := (771, [1, 8], 0, 2, 52, 0)
def e19 : Ent := (1025, [10], 0, 1, 29, 4)
def e20 : Ent := (1285, [2, 8], 0, 2, 52, 0)
def e21 : Ent := (1545, [3, 9], 0, 2, 120, 0)
def e22 : Ent := (2049, [11], 0, 1, 29, 4)
def e23 : Ent := (2313, [3, 8], 0, 2, 102, 0)
def e24 : Ent := (2565, [2, 9], 0, 2, 52, 0)
def e25 : Ent := (3075, [1, 10], 0, 2, 52, 0)
def e26 : Ent := (3855, [1, 2, 8], 0, 3, 24, 0)
def e27 : Ent := (4097, [12], 0, 1, 29, 4)
def e28 : Ent := (4369, [4, 8], 0, 1, 6, 0)
def e29 : Ent := (4641, [5, 9], 0, 2, 120, 0)
def e30 : Ent := (5185, [6, 10], 0, 2, 120, 0)
def e31 : Ent := (6273, [7, 11], 0, 2, 120, 0)
def e32 : Ent := (8193, [13], 0, 1, 29, 4)
def e33 : Ent := (8481, [5, 8], 0, 2, 120, 0)
def e34 : Ent := (8721, [4, 9], 0, 2, 120, 0)
def e35 : Ent := (9345, [7, 10], 0, 2, 120, 0)
def e36 : Ent := (10305, [6, 11], 0, 3, 288, 0)
def e37 : Ent := (12291, [1, 12], 0, 2, 52, 0)
def e38 : Ent := (13107, [1, 4, 8], 0, 2, 4, 0)
def e39 : Ent := (15555, [1, 6, 10], 0, 3, 42, 0)
def e40 : Ent := (16385, [14], 0, 1, 29, 4)
def e41 : Ent := (16705, [6, 8], 0, 2, 120, 0)
def e42 : Ent := (17025, [7, 9], 0, 2, 120, 0)
def e43 : Ent := (17425, [4, 10], 0, 2, 120, 0)
def e44 : Ent := (18465, [5, 11], 0, 3, 288, 0)
def e45 : Ent := (20485, [2, 12], 0, 2, 52, 0)
def e46 : Ent := (21845, [2, 4, 8], 0, 2, 4, 0)

theorem c0 : e0.ok = true := by decide +kernel
theorem c1 : e1.ok = true := by decide +kernel
theorem c2 : e2.ok = true := by decide +kernel
theorem c3 : e3.ok = true := by decide +kernel
theorem c4 : e4.ok = true := by decide +kernel
theorem c5 : e5.ok = true := by decide +kernel
theorem c6 : e6.ok = true := by decide +kernel
theorem c7 : e7.ok = true := by decide +kernel
theorem c8 : e8.ok = true := by decide +kernel
theorem c9 : e9.ok = true := by decide +kernel
theorem c10 : e10.ok = true := by decide +kernel
theorem c11 : e11.ok = true := by decide +kernel
theorem c12 : e12.ok = true := by decide +kernel
theorem c13 : e13.ok = true := by decide +kernel
theorem c14 : e14.ok = true := by decide +kernel
theorem c15 : e15.ok = true := by decide +kernel
theorem c16 : e16.ok = true := by decide +kernel
theorem c17 : e17.ok = true := by decide +kernel
theorem c18 : e18.ok = true := by decide +kernel
theorem c19 : e19.ok = true := by decide +kernel
theorem c20 : e20.ok = true := by decide +kernel
theorem c21 : e21.ok = true := by decide +kernel
theorem c22 : e22.ok = true := by decide +kernel
theorem c23 : e23.ok = true := by decide +kernel
theorem c24 : e24.ok = true := by decide +kernel
theorem c25 : e25.ok = true := by decide +kernel
theorem c26 : e26.ok = true := by decide +kernel
theorem c27 : e27.ok = true := by decide +kernel
theorem c28 : e28.ok = true := by decide +kernel
theorem c29 : e29.ok = true := by decide +kernel
theorem c30 : e30.ok = true := by decide +kernel
theorem c31 : e31.ok = true := by decide +kernel
theorem c32 : e32.ok = true := by decide +kernel
theorem c33 : e33.ok = true := by decide +kernel
theorem c34 : e34.ok = true := by decide +kernel
theorem c35 : e35.ok = true := by decide +kernel
theorem c36 : e36.ok = true := by decide +kernel
theorem c37 : e37.ok = true := by decide +kernel
theorem c38 : e38.ok = true := by decide +kernel
theorem c39 : e39.ok = true := by decide +kernel
theorem c40 : e40.ok = true := by decide +kernel
theorem c41 : e41.ok = true := by decide +kernel
theorem c42 : e42.ok = true := by decide +kernel
theorem c43 : e43.ok = true := by decide +kernel
theorem c44 : e44.ok = true := by decide +kernel
theorem c45 : e45.ok = true := by decide +kernel
theorem c46 : e46.ok = true := by decide +kernel

def EL0 : List Ent := [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46]

theorem ok0 : EL0.all Ent.ok = true := by
  simp only [EL0, List.all_cons, List.all_nil, Bool.and_true, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46]

theorem val0 : (EL0.map Ent.val).sum = 513933312 := by decide +kernel

theorem part0 : (EL0.map fun x => part x.1).sum = 513933312 := (sum_part EL0 ok0).trans val0

end K1920
