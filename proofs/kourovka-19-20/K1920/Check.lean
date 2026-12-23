module

public import K1920.Maps
public import K1920.Search

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Finset

namespace K1920

/-! ### The check of one subspace -/

/-- `gens` on numbers. -/
def gensN (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) [] (fun w t ih => bt w w :: (t.map fun v => bb w v) ++ ih) l

/-- Marks of the maps that kill every element of `t`. -/
def am (t : ℕ) : ℕ :=
  [1, 2, 3, 4, 5, 6, 7].foldr (fun z m => cond (Nat.testBit t z) (Nat.land m (km z)) m) (2 ^ 512 - 1)

/-- Marks of the maps that kill no nonzero element of `t`. -/
def im (t : ℕ) : ℕ :=
  [1, 2, 3, 4, 5, 6, 7].foldr
    (fun z m => cond (Nat.testBit t z) (Nat.land m (Nat.xor (2 ^ 512 - 1) (km z))) m) (2 ^ 512 - 1)

/-- Images of the `w_i` prescribed by the map `c`, orthogonal to `r`. -/
def cn (ws : List ℕ) (r c : ℕ) : ℕ :=
  cnt (rows (ln c) ws) (ws.map fun w => Nat.land (qm (ln c (bt w w))) (bm r 0))

def chk (ws : List ℕ) (r e mask n0 n1 : ℕ) : Bool :=
  let s := spanMask ws
  let t := spanMask (gensN ws)
  let a := sumBits 512 (am t) (fun _ => 1)
  ws.all (fun w => Nat.blt w 32) && Nat.blt s (2 ^ 2 ^ 5) && Nat.blt t (2 ^ 2 ^ 3) &&
  Nat.beq (sumBits 32 s fun _ => 1) (Nat.pow 2 ws.length) &&
  (Nat.beq r 0 && Nat.beq s mask ||
    ((Nat.beq r 1 || Nat.beq r 2) && Nat.beq (step s r) mask && !(Nat.testBit s r) &&
      ws.all (fun w => Nat.beq (bb r w) 0))) &&
  (!(Nat.testBit s 1) || ws.any (fun w => !(Nat.beq (bb 1 w) 0))) &&
  (!(Nat.testBit s 2) || ws.any (fun w => !(Nat.beq (bb 2 w) 0))) &&
  Nat.beq (sumBits 8 t fun _ => 1) (Nat.pow 2 e) &&
  Nat.blt 0 a &&
  Nat.beq (Nat.mul a n0) (sumBits 512 (im t) (cn ws 0)) &&
  Nat.beq (Nat.mul a n1) (sumBits 512 (im t) fun c => Nat.add (cn ws 1 c) (cn ws 2 c))

end K1920
