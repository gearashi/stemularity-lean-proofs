module

public import Z100.Tables

@[expose] public section

/-! # Stage 3, part 1, evaluated by the kernel -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Z100

theorem s3_6 : chunk6.all (ref tab0 tab1) = true := by decide +kernel

theorem s3_7 : chunk7.all (ref tab0 tab1) = true := by decide +kernel

theorem s3_8 : chunk8.all (ref tab0 tab1) = true := by decide +kernel

theorem s3_9 : chunk9.all (ref tab0 tab1) = true := by decide +kernel

theorem s3_10 : chunk10.all (ref tab0 tab1) = true := by decide +kernel

theorem s3_11 : chunk11.all (ref tab0 tab1) = true := by decide +kernel

end Z100
