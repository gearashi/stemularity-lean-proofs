module

@[expose] public section

/-!
# The table format and its checker

After some queries let `P` be the pairs known to be edges and `A` the pairs known not to be.
All that matters is the partition of the vertices into components of `P` and, for two
components `x ≠ y`, the number of pairs between them that are not in `A`.  An entry of the
table describes such a state: `k` components labelled `0, …, k-1`, the numbers packed in `w`
(4 bits each), and the claimed minimum number of leaves `v`.

If the state is not finished, every `y ≥ 1` has a label `x < y` with a nonzero number, so
the components can still be joined.  If it is finished with `k ≥ 2`, the labels below `c`
and the labels from `c` on have only zeros between them.
-/

namespace Conn6

structure Ent where
  /-- number of components -/
  k : Nat
  /-- packed numbers of open pairs between components -/
  w : Nat
  /-- claimed minimum number of leaves -/
  v : Nat
  /-- a cut, for finished states -/
  c : Nat
  /-- for each open pair `i < j` of labels, the two next states; the first one is optimal -/
  kids : List Nat

/-- A binary tree of entries, for quick lookup by number. -/
inductive BT where
  | nil
  | node (e : Ent) (l r : BT)

def BT.get : BT → Nat → Ent
  | .nil, _ => ⟨0, 0, 0, 0, []⟩
  | .node e l r, n =>
    bif Nat.beq n 0 then e
    else bif Nat.beq (n % 2) 1 then l.get (n / 2) else r.get (n / 2 - 1)

/-- Number of open pairs between components `x` and `y`. -/
def wt (w x y : Nat) : Nat := (w >>> (4 * (6 * x + y))) % 16

/-- Relabelling map packed in 3-bit digits. -/
def lab (ρ x : Nat) : Nat := (ρ >>> (3 * x)) % 8

def sumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

def allTo : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allTo n f

def anyTo : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => f n || anyTo n f

/-- One pair between `i` and `j` is removed in the "absent" case. -/
def drop (pres : Bool) (i j x y : Nat) : Nat :=
  bif pres then 0
  else bif (Nat.beq x i && Nat.beq y j) || (Nat.beq x j && Nat.beq y i) then 1 else 0

/-- `e'` is the state after a query between components `i < j` of `e`,
with old label `x` renamed to `lab ρ x`. -/
def stepOK (e e' : Ent) (ρ i j : Nat) (pres : Bool) : Bool :=
  allTo e.k (fun x => Nat.blt (lab ρ x) e'.k) &&
  allTo e'.k (fun z => anyTo e.k fun x => Nat.beq (lab ρ x) z) &&
  allTo e.k (fun y => allTo y fun x =>
    Nat.beq (lab ρ x) (lab ρ y) == (pres && (Nat.beq x i && Nat.beq y j))) &&
  allTo e'.k (fun z₁ => allTo e'.k fun z₂ => Nat.beq z₁ z₂ ||
    Nat.beq (wt e'.w z₁ z₂)
      (sumTo e.k fun x => bif Nat.beq (lab ρ x) z₁ then
        sumTo e.k fun y => bif Nat.beq (lab ρ y) z₂ then wt e.w x y - drop pres i j x y else 0
        else 0))

/-- The fields of a packed pair of next states. -/
def kI (q : Nat) : Nat := q % 8
def kJ (q : Nat) : Nat := (q >>> 3) % 8
def kρ₀ (q : Nat) : Nat := (q >>> 6) % 262144
def kρ₁ (q : Nat) : Nat := (q >>> 24) % 262144
def kE₀ (q : Nat) : Nat := (q >>> 42) % 1024
def kE₁ (q : Nat) : Nat := q >>> 52

def kidOK (T : BT) (N : Nat) (e : Ent) (q : Nat) : Bool :=
  Nat.blt (kI q) (kJ q) && Nat.blt (kJ q) e.k && Nat.blt 0 (wt e.w (kI q) (kJ q)) &&
  Nat.blt (kE₀ q) N && Nat.blt (kE₁ q) N &&
  stepOK e (T.get (kE₀ q)) (kρ₀ q) (kI q) (kJ q) false &&
  stepOK e (T.get (kE₁ q)) (kρ₁ q) (kI q) (kJ q) true

/-- Sum of the claimed values of the two next states. -/
def kidSum (T : BT) (q : Nat) : Nat := (T.get (kE₀ q)).v + (T.get (kE₁ q)).v

/-- A finished state: one component, or a cut with no open pairs. -/
def finished (e : Ent) : Bool :=
  Nat.beq e.v 1 && Nat.blt 0 e.k &&
  (Nat.beq e.k 1 || (Nat.blt 0 e.c && Nat.blt e.c e.k &&
    allTo e.c fun x => allTo e.k fun y => Nat.blt y e.c || Nat.beq (wt e.w x y) 0))

/-- An unfinished state: every open pair of components has its two next states in the table
with sum at least `v`, and the first listed pair has sum exactly `v`. -/
def unfinished (T : BT) (N : Nat) (e : Ent) : Bool :=
  Nat.blt 1 e.k &&
  allTo e.k (fun y => Nat.beq y 0 || anyTo y fun x => Nat.blt 0 (wt e.w x y)) &&
  allTo e.k (fun j => allTo j fun i => Nat.beq (wt e.w i j) 0 ||
    e.kids.any fun q => Nat.beq (kI q) i && Nat.beq (kJ q) j) &&
  e.kids.all (fun q => kidOK T N e q && Nat.ble e.v (kidSum T q)) &&
  (match e.kids with
    | [] => false
    | q :: _ => Nat.beq (kidSum T q) e.v)

def entOK (T : BT) (N : Nat) (e : Ent) : Bool := finished e || unfinished T N e

/-- Entries `lo, …, lo + n - 1` pass the check. -/
def rangeOK (T : BT) (N lo n : Nat) : Bool := allTo n fun d => entOK T N (T.get (lo + d))

end Conn6
