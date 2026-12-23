module

public import Z100.Tables
public import Z100.Cert2

@[expose] public section

/-! # Stage 2, evaluated by the kernel -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Z100

theorem s2_all : table10.all (stage2 seqs cert2) = true := by decide +kernel

end Z100
