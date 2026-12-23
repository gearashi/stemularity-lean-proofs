module

public import K1920.Entry

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

/-! Part 5 of 8 of the table of all 374 subspaces: marks, basis, `r`, dimension of `Th`, and the
two counts. The kernel checks each line. -/

namespace K1920

def e188 : Ent := (268505089, [12, 16], 0, 3, 288, 0)
def e189 : Ent := (268574721, [13, 17], 0, 2, 120, 0)
def e190 : Ent := (268713985, [14, 18], 0, 2, 120, 0)
def e191 : Ent := (268992513, [15, 19], 0, 2, 120, 0)
def e192 : Ent := (269484289, [8, 20], 0, 2, 102, 0)
def e193 : Ent := (270533121, [9, 21], 0, 2, 120, 0)
def e194 : Ent := (272630785, [10, 22], 0, 2, 120, 0)
def e195 : Ent := (276826113, [11, 23], 0, 2, 102, 0)
def e196 : Ent := (285212689, [4, 24], 0, 3, 288, 0)
def e197 : Ent := (286331153, [4, 8, 16], 0, 3, 8, 0)
def e198 : Ent := (287449617, [4, 9, 17], 0, 3, 28, 0)
def e199 : Ent := (289686545, [4, 10, 18], 0, 3, 28, 0)
def e200 : Ent := (294160401, [4, 11, 19], 0, 3, 12, 0)
def e201 : Ent := (301989921, [5, 25], 0, 2, 120, 0)
def e202 : Ent := (303178017, [5, 8, 17], 0, 3, 64, 0)
def e203 : Ent := (304157217, [5, 9, 16], 0, 3, 64, 0)
def e204 : Ent := (306742305, [5, 10, 19], 0, 3, 28, 0)
def e205 : Ent := (310659105, [5, 11, 18], 0, 3, 64, 0)
def e206 : Ent := (335544385, [6, 26], 0, 2, 120, 0)
def e207 : Ent := (336871745, [6, 8, 18], 0, 3, 64, 0)
def e208 : Ent := (338199105, [6, 9, 19], 0, 3, 28, 0)
def e209 : Ent := (339809345, [6, 10, 16], 0, 3, 64, 0)
def e210 : Ent := (344074305, [6, 11, 17], 0, 3, 64, 0)
def e211 : Ent := (402653313, [7, 27], 0, 2, 120, 0)
def e212 : Ent := (404259201, [7, 8, 19], 0, 3, 64, 0)
def e213 : Ent := (405029505, [7, 9, 18], 0, 2, 20, 0)
def e214 : Ent := (406987905, [7, 10, 17], 0, 2, 20, 0)
def e215 : Ent := (411113601, [7, 11, 16], 0, 3, 12, 0)
def e216 : Ent := (536870913, [29], 0, 1, 29, 4)
def e217 : Ent := (536944641, [13, 16], 0, 3, 288, 0)
def e218 : Ent := (537006081, [12, 17], 0, 3, 288, 0)
def e219 : Ent := (537165825, [15, 18], 0, 2, 120, 0)
def e220 : Ent := (537411585, [14, 19], 0, 2, 102, 0)
def e221 : Ent := (537920001, [9, 20], 0, 3, 288, 0)
def e222 : Ent := (538968321, [8, 21], 0, 3, 288, 0)
def e223 : Ent := (541067265, [11, 22], 0, 2, 120, 0)
def e224 : Ent := (545260545, [10, 23], 0, 2, 120, 0)
def e225 : Ent := (553648161, [5, 24], 0, 3, 288, 0)
def e226 : Ent := (554832417, [5, 9, 17], 0, 3, 16, 0)
def e227 : Ent := (555819297, [5, 8, 16], 0, 3, 16, 0)
def e228 : Ent := (558385185, [5, 11, 19], 0, 3, 12, 0)
def e229 : Ent := (562332705, [5, 10, 18], 0, 3, 28, 0)
def e230 : Ent := (570425361, [4, 25], 0, 2, 120, 0)
def e231 : Ent := (571548177, [4, 9, 16], 0, 3, 12, 0)
def e232 : Ent := (572657937, [4, 8, 17], 0, 3, 12, 0)
def e233 : Ent := (574916625, [4, 11, 18], 0, 3, 28, 0)
def e234 : Ent := (579355665, [4, 10, 19], 0, 3, 64, 0)

theorem c188 : e188.ok = true := by decide +kernel
theorem c189 : e189.ok = true := by decide +kernel
theorem c190 : e190.ok = true := by decide +kernel
theorem c191 : e191.ok = true := by decide +kernel
theorem c192 : e192.ok = true := by decide +kernel
theorem c193 : e193.ok = true := by decide +kernel
theorem c194 : e194.ok = true := by decide +kernel
theorem c195 : e195.ok = true := by decide +kernel
theorem c196 : e196.ok = true := by decide +kernel
theorem c197 : e197.ok = true := by decide +kernel
theorem c198 : e198.ok = true := by decide +kernel
theorem c199 : e199.ok = true := by decide +kernel
theorem c200 : e200.ok = true := by decide +kernel
theorem c201 : e201.ok = true := by decide +kernel
theorem c202 : e202.ok = true := by decide +kernel
theorem c203 : e203.ok = true := by decide +kernel
theorem c204 : e204.ok = true := by decide +kernel
theorem c205 : e205.ok = true := by decide +kernel
theorem c206 : e206.ok = true := by decide +kernel
theorem c207 : e207.ok = true := by decide +kernel
theorem c208 : e208.ok = true := by decide +kernel
theorem c209 : e209.ok = true := by decide +kernel
theorem c210 : e210.ok = true := by decide +kernel
theorem c211 : e211.ok = true := by decide +kernel
theorem c212 : e212.ok = true := by decide +kernel
theorem c213 : e213.ok = true := by decide +kernel
theorem c214 : e214.ok = true := by decide +kernel
theorem c215 : e215.ok = true := by decide +kernel
theorem c216 : e216.ok = true := by decide +kernel
theorem c217 : e217.ok = true := by decide +kernel
theorem c218 : e218.ok = true := by decide +kernel
theorem c219 : e219.ok = true := by decide +kernel
theorem c220 : e220.ok = true := by decide +kernel
theorem c221 : e221.ok = true := by decide +kernel
theorem c222 : e222.ok = true := by decide +kernel
theorem c223 : e223.ok = true := by decide +kernel
theorem c224 : e224.ok = true := by decide +kernel
theorem c225 : e225.ok = true := by decide +kernel
theorem c226 : e226.ok = true := by decide +kernel
theorem c227 : e227.ok = true := by decide +kernel
theorem c228 : e228.ok = true := by decide +kernel
theorem c229 : e229.ok = true := by decide +kernel
theorem c230 : e230.ok = true := by decide +kernel
theorem c231 : e231.ok = true := by decide +kernel
theorem c232 : e232.ok = true := by decide +kernel
theorem c233 : e233.ok = true := by decide +kernel
theorem c234 : e234.ok = true := by decide +kernel

def EL4 : List Ent := [e188, e189, e190, e191, e192, e193, e194, e195, e196, e197, e198, e199, e200, e201, e202, e203, e204, e205, e206, e207, e208, e209, e210, e211, e212, e213, e214, e215, e216, e217, e218, e219, e220, e221, e222, e223, e224, e225, e226, e227, e228, e229, e230, e231, e232, e233, e234]

theorem ok4 : EL4.all Ent.ok = true := by
  simp only [EL4, List.all_cons, List.all_nil, Bool.and_true, c188, c189, c190, c191, c192, c193, c194, c195, c196, c197, c198, c199, c200, c201, c202, c203, c204, c205, c206, c207, c208, c209, c210, c211, c212, c213, c214, c215, c216, c217, c218, c219, c220, c221, c222, c223, c224, c225, c226, c227, c228, c229, c230, c231, c232, c233, c234]

theorem val4 : (EL4.map Ent.val).sum = 248872960 := by decide +kernel

theorem part4 : (EL4.map fun x => part x.1).sum = 248872960 := (sum_part EL4 ok4).trans val4

end K1920
