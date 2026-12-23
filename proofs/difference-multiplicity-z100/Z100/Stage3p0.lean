module

public import Z100.Tables

@[expose] public section

/-! # Stage 3, part 0, evaluated by the kernel -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Z100

theorem s3_0 : chunk0.all (ref tab0 tab1) = true := by decide +kernel

theorem s3_1 : chunk1.all (ref tab0 tab1) = true := by decide +kernel

theorem s3_2 : chunk2.all (ref tab0 tab1) = true := by decide +kernel

theorem s3_3 : chunk3.all (ref tab0 tab1) = true := by decide +kernel

theorem s3_4 : chunk4.all (ref tab0 tab1) = true := by decide +kernel

theorem s3_5 : chunk5.all (ref tab0 tab1) = true := by decide +kernel

end Z100
