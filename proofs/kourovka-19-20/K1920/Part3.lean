module

public import K1920.Entry

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

/-! Part 4 of 8 of the table of all 374 subspaces: marks, basis, `r`, dimension of `Th`, and the
two counts. The kernel checks each line. -/

namespace K1920

def e141 : Ent := (67108865, [26], 0, 1, 29, 4)
def e142 : Ent := (67175425, [10, 16], 0, 2, 102, 0)
def e143 : Ent := (67241985, [11, 17], 0, 3, 288, 0)
def e144 : Ent := (67371265, [8, 18], 0, 2, 120, 0)
def e145 : Ent := (67633665, [9, 19], 0, 3, 288, 0)
def e146 : Ent := (68173825, [14, 20], 0, 3, 288, 0)
def e147 : Ent := (69238785, [15, 21], 0, 3, 288, 0)
def e148 : Ent := (71307265, [12, 22], 0, 2, 120, 0)
def e149 : Ent := (75505665, [13, 23], 0, 2, 120, 0)
def e150 : Ent := (83886085, [2, 24], 0, 2, 52, 0)
def e151 : Ent := (84215045, [2, 8, 16], 0, 2, 18, 0)
def e152 : Ent := (84544005, [2, 9, 17], 0, 3, 20, 0)
def e153 : Ent := (89149445, [2, 12, 20], 0, 3, 20, 0)
def e154 : Ent := (94412805, [2, 13, 21], 0, 3, 20, 0)
def e155 : Ent := (100663305, [3, 25], 0, 2, 120, 0)
def e156 : Ent := (101058825, [3, 8, 17], 0, 3, 64, 0)
def e157 : Ent := (101254665, [3, 9, 16], 0, 3, 24, 0)
def e158 : Ent := (106991625, [3, 12, 21], 0, 3, 64, 0)
def e159 : Ent := (110125065, [3, 13, 20], 0, 3, 64, 0)
def e160 : Ent := (134217729, [27], 0, 1, 29, 4)
def e161 : Ent := (134285313, [11, 16], 0, 3, 288, 0)
def e162 : Ent := (134349825, [10, 17], 0, 2, 120, 0)
def e163 : Ent := (134480385, [9, 18], 0, 2, 120, 0)
def e164 : Ent := (134742273, [8, 19], 0, 2, 120, 0)
def e165 : Ent := (135299073, [15, 20], 0, 3, 288, 0)
def e166 : Ent := (136331265, [14, 21], 0, 2, 120, 0)
def e167 : Ent := (138420225, [13, 22], 0, 2, 120, 0)
def e168 : Ent := (142610433, [12, 23], 0, 3, 288, 0)
def e169 : Ent := (150994953, [3, 24], 0, 2, 102, 0)
def e170 : Ent := (151389705, [3, 9, 17], 0, 3, 96, 0)
def e171 : Ent := (151587081, [3, 8, 16], 0, 3, 24, 0)
def e172 : Ent := (157310985, [3, 13, 21], 0, 3, 64, 0)
def e173 : Ent := (160469001, [3, 12, 20], 0, 3, 48, 0)
def e174 : Ent := (167772165, [2, 25], 0, 2, 52, 0)
def e175 : Ent := (168102405, [2, 9, 16], 0, 3, 14, 0)
def e176 : Ent := (168428805, [2, 8, 17], 0, 3, 42, 0)
def e177 : Ent := (173056005, [2, 13, 20], 0, 3, 20, 0)
def e178 : Ent := (178278405, [2, 12, 21], 0, 3, 42, 0)
def e179 : Ent := (201326595, [1, 26], 0, 2, 52, 0)
def e180 : Ent := (201526275, [1, 10, 16], 0, 3, 14, 0)
def e181 : Ent := (202113795, [1, 8, 18], 0, 3, 42, 0)
def e182 : Ent := (204521475, [1, 14, 20], 0, 3, 20, 0)
def e183 : Ent := (213921795, [1, 12, 22], 0, 3, 42, 0)
def e184 : Ent := (251658255, [1, 2, 24], 0, 3, 24, 0)
def e185 : Ent := (252645135, [1, 2, 8, 16], 0, 3, 4, 0)
def e186 : Ent := (267448335, [1, 2, 12, 20], 0, 3, 6, 0)
def e187 : Ent := (268435457, [28], 0, 1, 29, 4)

theorem c141 : e141.ok = true := by decide +kernel
theorem c142 : e142.ok = true := by decide +kernel
theorem c143 : e143.ok = true := by decide +kernel
theorem c144 : e144.ok = true := by decide +kernel
theorem c145 : e145.ok = true := by decide +kernel
theorem c146 : e146.ok = true := by decide +kernel
theorem c147 : e147.ok = true := by decide +kernel
theorem c148 : e148.ok = true := by decide +kernel
theorem c149 : e149.ok = true := by decide +kernel
theorem c150 : e150.ok = true := by decide +kernel
theorem c151 : e151.ok = true := by decide +kernel
theorem c152 : e152.ok = true := by decide +kernel
theorem c153 : e153.ok = true := by decide +kernel
theorem c154 : e154.ok = true := by decide +kernel
theorem c155 : e155.ok = true := by decide +kernel
theorem c156 : e156.ok = true := by decide +kernel
theorem c157 : e157.ok = true := by decide +kernel
theorem c158 : e158.ok = true := by decide +kernel
theorem c159 : e159.ok = true := by decide +kernel
theorem c160 : e160.ok = true := by decide +kernel
theorem c161 : e161.ok = true := by decide +kernel
theorem c162 : e162.ok = true := by decide +kernel
theorem c163 : e163.ok = true := by decide +kernel
theorem c164 : e164.ok = true := by decide +kernel
theorem c165 : e165.ok = true := by decide +kernel
theorem c166 : e166.ok = true := by decide +kernel
theorem c167 : e167.ok = true := by decide +kernel
theorem c168 : e168.ok = true := by decide +kernel
theorem c169 : e169.ok = true := by decide +kernel
theorem c170 : e170.ok = true := by decide +kernel
theorem c171 : e171.ok = true := by decide +kernel
theorem c172 : e172.ok = true := by decide +kernel
theorem c173 : e173.ok = true := by decide +kernel
theorem c174 : e174.ok = true := by decide +kernel
theorem c175 : e175.ok = true := by decide +kernel
theorem c176 : e176.ok = true := by decide +kernel
theorem c177 : e177.ok = true := by decide +kernel
theorem c178 : e178.ok = true := by decide +kernel
theorem c179 : e179.ok = true := by decide +kernel
theorem c180 : e180.ok = true := by decide +kernel
theorem c181 : e181.ok = true := by decide +kernel
theorem c182 : e182.ok = true := by decide +kernel
theorem c183 : e183.ok = true := by decide +kernel
theorem c184 : e184.ok = true := by decide +kernel
theorem c185 : e185.ok = true := by decide +kernel
theorem c186 : e186.ok = true := by decide +kernel
theorem c187 : e187.ok = true := by decide +kernel

def EL3 : List Ent := [e141, e142, e143, e144, e145, e146, e147, e148, e149, e150, e151, e152, e153, e154, e155, e156, e157, e158, e159, e160, e161, e162, e163, e164, e165, e166, e167, e168, e169, e170, e171, e172, e173, e174, e175, e176, e177, e178, e179, e180, e181, e182, e183, e184, e185, e186, e187]

theorem ok3 : EL3.all Ent.ok = true := by
  simp only [EL3, List.all_cons, List.all_nil, Bool.and_true, c141, c142, c143, c144, c145, c146, c147, c148, c149, c150, c151, c152, c153, c154, c155, c156, c157, c158, c159, c160, c161, c162, c163, c164, c165, c166, c167, c168, c169, c170, c171, c172, c173, c174, c175, c176, c177, c178, c179, c180, c181, c182, c183, c184, c185, c186, c187]

theorem val3 : (EL3.map Ent.val).sum = 210862080 := by decide +kernel

theorem part3 : (EL3.map fun x => part x.1).sum = 210862080 := (sum_part EL3 ok3).trans val3

end K1920
