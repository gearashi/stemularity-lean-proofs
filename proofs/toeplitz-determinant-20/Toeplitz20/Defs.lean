module

@[expose] public section

/-!
# Packed evaluation of the two order-10 factors

A natural number is read as `2 ^ k` lanes of `w = 44` bits. One pass of the Laplace expansion below
computes `det (B + H)` and `det (B - H)` for `2 ^ k` matrices at the same time, using only addition and
bitwise "and" of natural numbers, which Lean's kernel does quickly.
This file has only the program. Its correctness is proved in `Toeplitz20.Correct`.
The recursors are used directly, because the kernel then has less to unfold.
-/

namespace Toeplitz20

noncomputable section

/-- Lane width in bits. -/
abbrev w : Nat := 44

/-- Number of lanes in one run is `2 ^ kk`. -/
abbrev kk : Nat := 11

/-- The claimed maximum. -/
abbrev D : Nat := 23003136

/-- Code of the maximizing first row: bit `d - 1` is `t_d`. -/
abbrev m0 : Nat := 368589

/-- Elements of an exterior algebra: `z` is zero, `l p n` is the scalar `p - n`,
`b x y` is `x + e ∧ y` for the first generator `e`. -/
inductive T where
  | z : T
  | l (p n : Nat) : T
  | b (x y : T) : T

/-- A row of a matrix. An entry `cons kb kh` stands for `± kb ± kh`. -/
inductive Row where
  | nil : Row
  | cons (kb kh : Nat) (r : Row) : Row

/-- `p` for `true`, `n` for `false`. -/
def sel (s : Bool) (p n : Nat) : Nat := Bool.rec n p s

/-- `acc + (± kb ± kh) * x`. -/
def comb (kb kh : Nat) (sb sh : Bool) (x : T) : T → T :=
  T.rec (motive := fun _ => T → T)
    (fun acc => acc)
    (fun p n acc => T.rec (motive := fun _ => T)
      (T.l (Nat.add (Nat.land (sel sb p n) kb) (Nat.land (sel sh p n) kh))
           (Nat.add (Nat.land (sel sb n p) kb) (Nat.land (sel sh n p) kh)))
      (fun p' n' =>
        T.l (Nat.add p' (Nat.add (Nat.land (sel sb p n) kb) (Nat.land (sel sh p n) kh)))
            (Nat.add n' (Nat.add (Nat.land (sel sb n p) kb) (Nat.land (sel sh n p) kh))))
      (fun _ _ _ _ => T.z) acc)
    (fun _ _ ihx ihy acc => T.rec (motive := fun _ => T)
      (T.b (ihx T.z) (ihy T.z))
      (fun _ _ => T.z)
      (fun x' y' _ _ => T.b (ihx x') (ihy y')) acc)
    x

/-- Left multiplication by the vector given by a row, or by its negative. -/
def mul (r : Row) : Bool → Bool → T → T :=
  Row.rec (motive := fun _ => Bool → Bool → T → T)
    (fun _ _ _ => T.z)
    (fun kb kh _ ih sb sh x => T.rec (motive := fun _ => T)
      T.z
      (fun _ _ => T.z)
      (fun x y _ _ => T.b (ih sb sh x) (comb kb kh sb sh x (ih (!sb) (!sh) y))) x)
    r

/-- `2 ^ (w * 2 ^ k)`, the size of a block of `2 ^ k` lanes. -/
def blk (k : Nat) : Nat := Nat.pow 2 (Nat.mul w (Nat.pow 2 k))

/-- All `2 ^ k` lanes equal to `2 ^ w - 1`. -/
def full (k : Nat) : Nat := Nat.sub (blk k) 1

/-- All `2 ^ k` lanes equal to `1`. -/
def ones (k : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 1 (fun k ih => Nat.add ih (Nat.mul (blk k) ih)) k

/-- Lane `m < 2 ^ k` is `2 ^ w - 1` if bit `i` of `m` is set, and `0` otherwise. -/
def lo (i k : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun k ih => Bool.rec (Nat.add ih (Nat.mul (blk k) ih)) (Nat.mul (blk k) (full k)) (Nat.beq i k)) k

/-- Lane `m` of run `c` is `2 ^ w - 1` if bit `i` of `c * 2 ^ kk + m` is set, and `0` otherwise. -/
def bitMask (c i : Nat) : Nat :=
  Bool.rec
    (Bool.rec 0 (full kk) (Nat.testBit c (Nat.sub i kk)))
    (lo i kk) (Nat.blt i kk)

/-- The mask of `t_e`, where `t_0 = 0` and `t_e` is bit `e - 1`. -/
def tMask (c e : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i _ => bitMask c i) e

/-- Entries `j, j + 1, ..., j + f - 1` of row `i`: `t_|i-j|` and `t_(19-i-j)`. -/
def mkRow (c i f : Nat) : Nat → Row :=
  Nat.rec (motive := fun _ => Nat → Row) (fun _ => Row.nil)
    (fun _ ih j => Row.cons (tMask c (Nat.add (Nat.sub i j) (Nat.sub j i)))
      (tMask c (Nat.sub (Nat.sub 19 i) j)) (ih (Nat.succ j))) f

/-- The scalar `1` in the exterior algebra on `d` generators. -/
def start (k d : Nat) : T :=
  Nat.rec (motive := fun _ => T) (T.l (ones k) 0) (fun _ ih => T.b ih T.z) d

/-- `v_(10-i) ∧ ... ∧ v_9`, where `v_0, ..., v_9` are the rows of `B + H` (`sh = true`)
or `B - H` (`sh = false`). -/
def ev (c : Nat) (sh : Bool) (i : Nat) : T :=
  Nat.rec (motive := fun _ => T) (start kk 10)
    (fun i ih => mul (mkRow c (Nat.sub 9 i) 10 0) true sh ih) i

/-- No scalar occurs in the tree. -/
def isZ (x : T) : Bool :=
  T.rec (motive := fun _ => Bool) true (fun _ _ => false)
    (fun _ _ ihx ihy => Bool.rec false ihy ihx) x

/-- Only the top coefficient can be nonzero. -/
def ok (x : T) : Bool :=
  T.rec (motive := fun _ => Bool) true (fun _ _ => true)
    (fun x _ _ ihy => Bool.rec false ihy (isZ x)) x

/-- Positive part of the top coefficient. -/
def topP (x : T) : Nat :=
  T.rec (motive := fun _ => Nat) 0 (fun p _ => p) (fun _ _ _ ihy => ihy) x

/-- Negative part of the top coefficient. -/
def topN (x : T) : Nat :=
  T.rec (motive := fun _ => Nat) 0 (fun _ n => n) (fun _ _ _ ihy => ihy) x

/-- `|p - n|`. -/
def dist (p n : Nat) : Nat := Nat.add (Nat.sub p n) (Nat.sub n p)

/-- In each of the `2 ^ k` lanes `|p - n| * |p' - n'| < D`, except that in the lane with
number `m0` the product is `D`. -/
def chk (k : Nat) : Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Bool)
    (fun p n p' n' m => Bool.rec
      (Nat.ble (Nat.succ (Nat.mul (dist p n) (dist p' n'))) D)
      (Nat.beq (Nat.mul (dist p n) (dist p' n')) D) (Nat.beq m m0))
    (fun k ih p n p' n' m => Bool.rec false
      (ih (Nat.div p (blk k)) (Nat.div n (blk k)) (Nat.div p' (blk k)) (Nat.div n' (blk k))
        (Nat.add m (Nat.pow 2 k)))
      (ih (Nat.mod p (blk k)) (Nat.mod n (blk k)) (Nat.mod p' (blk k)) (Nat.mod n' (blk k)) m)) k

/-- The whole test for run `c`, that is for the first rows `c * 2 ^ kk + m` with `m < 2 ^ kk`. -/
def run (c : Nat) : Bool :=
  Bool.rec false
    (Bool.rec false
      (chk kk (topP (ev c true 10)) (topN (ev c true 10)) (topP (ev c false 10)) (topN (ev c false 10))
        (Nat.mul c (Nat.pow 2 kk)))
      (ok (ev c false 10)))
    (ok (ev c true 10))

end

end Toeplitz20
