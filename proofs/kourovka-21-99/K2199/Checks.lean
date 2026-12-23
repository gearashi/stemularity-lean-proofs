module

public import K2199.Basic

@[expose] public section

/-! The finite checks. All of them are run by Lean's kernel (`decide +kernel`). -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace K2199

lemma chk_gen_inv : allB 8 (fun s => sameB (comp (gen s) (gen (ginv s))) one) = true := by
  decide +kernel
lemma chk_tab_zero : sameB (tab 0) one = true := by decide +kernel
lemma chk_tab_nxt : allB 8 (fun s => allB 192 fun i =>
    sameB (comp (gen s) (tab i)) (tab (nxt s i))) = true := by decide +kernel
lemma chk_idem : allB 12 (fun j => sameB (comp (pj j) (pj j)) (pj j)) = true := by decide +kernel
lemma chk_blk_nxt : allB 8 (fun s => allB 12 fun j => intoB (gen s) j (bnxt s j)) = true := by
  decide +kernel
lemma chk_bnxt_inv : allB 8 (fun s => allB 12 fun j =>
    Nat.beq (bnxt (ginv s) (bnxt s j)) j) = true := by decide +kernel
lemma chk_pred : allB 11 (fun j => and (Nat.ble (look predBlk (j + 1)) j)
    (and (Nat.ble (look predGen (j + 1)) 7)
      (Nat.beq (bnxt (look predGen (j + 1)) (look predBlk (j + 1))) (j + 1)))) = true := by
  decide +kernel
lemma chk_w : allB 12 (fun k => Nat.beq (Nat.mod (evw (pj 1) k) 5) (wN k)) = false := by
  decide +kernel

/-- The linear parts sending block subspace 0 to block subspace 1 are the 16 listed ones. -/
lemma chk_tr : allB 192 (fun i => or (not (intoB (tab i) 0 1))
    (not (allB 16 fun t => not (Nat.beq (look trIdx t) i)))) = true := by decide +kernel

/-- The central check: for each of the 16 linear parts, one block is solvable with a unique
solution, and every other invariant block has no solution. -/
lemma chk_main : allB 16 (fun t => and (Nat.ble (look trBlk t) 11)
    (and (goodB (tab (look trIdx t)) (look trBlk t))
      (allB 12 fun j => or (Nat.beq j (look trBlk t))
        (or (not (intoB (tab (look trIdx t)) j j)) (badB (tab (look trIdx t)) j))))) = true := by
  decide +kernel

end K2199
