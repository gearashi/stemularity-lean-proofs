module

public import Z100.Tables
public import Z100.Cert1

@[expose] public section

/-! # Stage 1, evaluated by the kernel -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Z100

theorem s1_0 : go t1 (leaf1 table10 cert1) ([1, 2, 3, 4, 5, 6, 7, 8, 9].map o1) 0 0 = true := by decide +kernel

theorem s1_1 : go t1 (leaf1 table10 cert1) ([1, 2, 3, 4, 5, 6, 7, 8, 9].map o1) 1 1208925819614629174706176 = true := by decide +kernel

theorem s1_2 : go t1 (leaf1 table10 cert1) ([1, 2, 3, 4, 5, 6, 7, 8, 9].map o1) 2 2417851639229258349412352 = true := by decide +kernel

theorem s1_3 : go t1 (leaf1 table10 cert1) ([1, 2, 3, 4, 5, 6, 7, 8, 9].map o1) 3 3626777458843887524118528 = true := by decide +kernel

theorem s1_4 : go t1 (leaf1 table10 cert1) ([1, 2, 3, 4, 5, 6, 7, 8, 9].map o1) 4 4835703278458516698824704 = true := by decide +kernel

theorem s1_5 : go t1 (leaf1 table10 cert1) ([1, 2, 3, 4, 5, 6, 7, 8, 9].map o1) 5 6044629098073145873530880 = true := by decide +kernel

end Z100
