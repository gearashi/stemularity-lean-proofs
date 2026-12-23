module

public import Mathlib.Data.Nat.Bitwise

@[expose] public section

namespace Z127

/-- `2^127 - 1`. -/
def FULL : Nat := 0x7fffffffffffffffffffffffffffffff
/-- `2^127 + 1`: multiplying a 127-bit mask by it gives two adjacent copies. -/
def TWO : Nat := 0x80000000000000000000000000000001
/-- the 40 classes `±d` of differences which occur exactly once, as a mask on `0..126`. -/
def DM : Nat := 0x417a8bbffdd867bdbde61bbffdd15e82

/-- if-then-else on `Bool`, by the bare recursor -/
@[reducible] def ite' {α : Type} (b : Bool) (t e : α) : α := Bool.rec (motive := fun _ => α) e t b

/-- union of the translates `S + p`, where `L` lists the numbers `127 - p` -/
noncomputable def blk (S2 : Nat) (L : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun q _ ih => Nat.lor (Nat.shiftRight S2 q) ih) L

/-- is bit `x` of `P` set? -/
def bit (P x : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight P x) 1) 1

/-- a continuation-passing search step on a state -/
abbrev Step := Nat → List Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Bool) → Bool

noncomputable def mk (f : Step) (k : Nat) (L : List Nat) (P R S : Nat) (c : Nat) (cont : Nat → Bool) : Bool :=
  f k L P R S (Nat.rec (motive := fun _ => Nat) P (fun _ _ => Nat.lor P
          (Nat.mul TWO (Nat.xor FULL (Nat.land FULL (blk (Nat.mul TWO S) L))))) k) c cont

/-- add the element `x` and pass the new state to `f`; if nothing may be added the branch is closed -/
noncomputable def add (f : Step) (k : Nat) (L : List Nat) (P R S x c : Nat) (cont : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (cont c) (fun k' _ =>
    mk f k' (List.cons (Nat.sub 127 x) L)
      (Nat.lor P (Nat.shiftLeft TWO x))
      (Nat.lor R (Nat.shiftLeft TWO (Nat.sub 127 x)))
      (Nat.land DM (Nat.lor S (Nat.lor (Nat.shiftRight P x) (Nat.shiftRight R (Nat.sub 127 x))))) c cont) k

/-- include `y`: closed if `y` is excluded, nothing to do if `y` is already there -/
noncomputable def inc (f : Step) (y : Nat) : Step := fun k L P R S A c cont =>
  ite' (bit A y) (ite' (bit P y) (f k L P R S A c cont) (add f k L P R S y c cont)) (cont c)

/-- run through the bits of `M` -/
noncomputable def loop (g : Nat → Nat → (Nat → Bool) → Bool) (m : Nat) : Nat → Nat → (Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → (Nat → Bool) → Bool) (fun _ _ _ => false) (fun _ ih M c cont =>
    ite' (Nat.beq M 0) (cont c)
      (g (Nat.log2 M) c (fun c' => ih (Nat.xor M (Nat.shiftLeft 1 (Nat.log2 M))) c' cont))) m

noncomputable def node (f : Step) : Step := fun k L P R S A c cont =>
  ite' (Nat.beq (Nat.mod (Nat.land c 127) 127) 0) false
    (loop (fun x c' cont' => inc (inc f (Nat.mod (Nat.add x (Nat.land c 127)) 127)) x k L P R S A c' cont') 128
      (Nat.land FULL (Nat.land A (Nat.shiftRight A (Nat.land c 127)))) (Nat.shiftRight c 7) cont)

noncomputable def search (n : Nat) : Step :=
  Nat.rec (motive := fun _ => Step) (fun _ _ _ _ _ _ _ _ => false) (fun _ ih => node ih) n

/-- include all elements of `X` one after the other, then search -/
noncomputable def incAll (f : Step) (X : List Nat) : Step :=
  List.rec (motive := fun _ => Step) f (fun x _ ih => inc ih x) X

/-- the certificate check: no valid set contains `X` -/
noncomputable def chk (X : List Nat) (c : Nat) : Bool :=
  incAll (search 12) X 12 [] 0 0 0 (Nat.mul TWO FULL) c (fun _ => true)

end Z127
