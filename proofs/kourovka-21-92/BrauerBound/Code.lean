module

public import Mathlib

@[expose] public section

/-!
# Kernel-checkable codes for permutations of 42 points

A permutation `g` of `Fin 42` is stored as one natural number: the 9-bit digit number `x` holds
`9 * g x` (so that a digit is itself the bit offset of the next lookup).  Tables of permutations are
one big number with 378 = 42 * 9 bits per entry.  All checks below are plain Boolean functions
written with recursors, so that the Lean kernel can evaluate them quickly.
-/

namespace BrauerBound

/-- Image of the (scaled) point `x` under entry number `i` of the table `P`. -/
def at' (P i x : ℕ) : ℕ := Nat.land (Nat.shiftRight P (Nat.add (Nat.mul 378 i) x)) 511

/-- Entry number `i` of a table of `w`-bit numbers (`m = 2 ^ w - 1`). -/
def dig (w m P i : ℕ) : ℕ := Nat.land (Nat.shiftRight P (Nat.mul w i)) m

/-- 11-bit table lookup. -/
def ix (P i : ℕ) : ℕ := dig 11 2047 P i

/-- `f q` holds for all `q < n`. -/
def allB (f : ℕ → Bool) (n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun q ih => cond (f q) ih false) n

/-- Evaluate `f n` with `n` already computed. -/
def force {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n

/-- Entry `i` of a list, with default. -/
def nth {α : Type} (d : α) (l : List α) : ℕ → α :=
  List.rec (motive := fun _ => ℕ → α) (fun _ => d)
    (fun a _ ih i => Nat.rec (motive := fun _ => α) a (fun k _ => ih k) i) l

/-- Two maps agree on the five base points 5, 1, 0, 10, 3. -/
def eq5 (f g : ℕ → ℕ) : Bool :=
  cond (Nat.beq (f 45) (g 45)) (cond (Nat.beq (f 9) (g 9)) (cond (Nat.beq (f 0) (g 0))
    (cond (Nat.beq (f 90) (g 90)) (Nat.beq (f 27) (g 27)) false) false) false) false

/-- Two maps agree on all 42 points. -/
def eq42 (f g : ℕ → ℕ) : Bool :=
  allB (fun x => Nat.beq (f (Nat.mul 9 x)) (g (Nat.mul 9 x))) 42

/-- `f 0 && f 1 && ...` along a list, with the position. -/
def allL {α : Type} (l : List α) (f : ℕ → α → Bool) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun a _ ih i => cond (f i a) (ih (Nat.succ i)) false) l

/-- Length of a list. -/
def len {α : Type} (l : List α) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) l

/-- A word in two maps `f0`, `f1`: binary digits of `w` below the leading one, lowest digit
applied first. -/
def evb (f0 f1 : ℕ → ℕ) (fuel : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ x => x)
    (fun _ ih w x => cond (Nat.beq w 1) x
      (ih (Nat.div w 2) (cond (Nat.beq (Nat.mod w 2) 0) (f0 x) (f1 x)))) fuel

/-- A word `k₀ r k₁ r ⋯ r kₘ`: 12-bit digits of `w`, lowest first, a digit `d` standing for
`k (d - 1)`. -/
def evw (k : ℕ → ℕ → ℕ) (r : ℕ → ℕ) (fuel : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ x => x)
    (fun _ ih w x => cond (Nat.beq (Nat.div w 4096) 0) (k (Nat.pred (Nat.mod w 4096)) x)
      (ih (Nat.div w 4096) (r (k (Nat.pred (Nat.mod w 4096)) x)))) fuel

/-- A large subgroup `M` with a list of elements `E`, a transversal `T1` of `M` in `G`. -/
structure Top where
  E : ℕ
  nE : ℕ
  /-- generators of `M` as products of four chain elements -/
  gu : List ℕ
  /-- entry `m`: parent and generator -/
  bfs : ℕ
  T1 : ℕ
  nT1 : ℕ
  tu : ℕ
  clo : ℕ
  /-- positions of the generators in `E` -/
  mg : List ℕ

/-- A subgroup `K` inside a top, with everything needed to go from `K` to larger subgroups. -/
structure Node where
  top : Top
  small : Bool
  /-- elements of `K`, as positions in `E` -/
  el : ℕ
  n : ℕ
  ng : ℕ
  bfs : ℕ
  cl : ℕ
  nc : ℕ
  crep : ℕ
  ccert : ℕ
  /-- generators of the group covered by `t2 * K`, as positions in `E` -/
  mg : List ℕ
  t2 : ℕ
  nT2 : ℕ
  clo2 : ℕ
  nT1 : ℕ
  nq : ℕ
  cos : ℕ
  /-- elements normalising `K` -/
  NP : ℕ
  nn : ℕ
  npu : ℕ
  npk : ℕ
  nr : ℕ
  rq : ℕ
  reps : List (List ℕ)

section
variable (cA cB UU UW : ℕ)

/-- chain element number `i` is the word given for it -/
def chkU : Bool :=
  allB (fun i => eq42 (at' UU i) (evb (at' cA 0) (at' cB 0) 24 (dig 24 16777215 UW i))) 128

/-- product of four chain elements -/
def up (e x : ℕ) : ℕ :=
  at' UU (Nat.land e 127) (at' UU (Nat.land (Nat.shiftRight e 7) 127)
    (at' UU (Nat.land (Nat.shiftRight e 14) 127) (at' UU (Nat.land (Nat.shiftRight e 21) 127) x)))

def chkTop1 (t : Top) : Bool :=
  cond (eq42 (at' t.E 0) (fun x => x))
    (cond (allL t.gu (fun a e => eq42 (at' t.E (Nat.succ a)) (up UU e)) 0)
      (allB (fun m => cond (Nat.ble m (len t.gu)) true
        (force (dig 16 65535 t.bfs m) fun r =>
          cond (Nat.blt (Nat.land r 2047) m)
            (cond (Nat.blt (Nat.shiftRight r 11) (len t.gu))
              (eq42 (at' t.E m) (fun x => at' t.E (Nat.succ (Nat.shiftRight r 11))
                (at' t.E (Nat.land r 2047) x))) false) false)) t.nE) false) false

def chkTop2 (t : Top) : Bool :=
  cond (eq5 (at' t.T1 0) (fun x => x))
    (cond (Nat.blt (len t.gu) t.nE)
      (cond (Nat.blt 0 t.nT1)
    (allB (fun i => eq42 (at' t.T1 i) (up UU (dig 28 268435455 t.tu i))) t.nT1) false) false) false

def cloOK (t : Top) (s : ℕ) (c : ℕ) (i : ℕ) : Bool :=
  force (dig 24 16777215 t.clo (Nat.add (Nat.mul 2 i) s)) fun r =>
    cond (Nat.blt (Nat.land r 2047) t.nT1)
      (cond (Nat.blt (Nat.shiftRight r 11) t.nE)
        (eq5 (fun x => at' c 0 (at' t.T1 i x))
          (fun x => at' t.T1 (Nat.land r 2047) (at' t.E (Nat.shiftRight r 11) x))) false) false

def chkTop3 (t : Top) : Bool :=
  allB (fun i => cond (cloOK t 0 cA i) (cloOK t 1 cB i) false) t.nT1

/-- the elements of `K` -/
def ek (nd : Node) (k x : ℕ) : ℕ := at' nd.top.E (ix nd.el k) x

/-- elements of `K`: list, generation, closure.  `gc` = codes of the generators. -/
def chkA (gc : List ℕ) (nd : Node) : Bool :=
  cond (Nat.beq (ix nd.el 0) 0)
    (cond (Nat.beq (Nat.shiftRight nd.el (Nat.mul 11 nd.n)) 0)
      (cond (Nat.beq (len gc) nd.ng)
        (cond (Nat.blt nd.ng nd.n)
          (cond (allB (fun m => Nat.blt (ix nd.el m) nd.top.nE) nd.n)
            (cond (allL gc (fun a c => eq42 (ek nd (Nat.succ a)) (at' c 0)) 0)
              (cond (allB (fun m => cond (Nat.ble m nd.ng) true
                (force (dig 16 65535 nd.bfs m) fun r =>
                  cond (Nat.blt (Nat.land r 2047) m)
                    (cond (Nat.blt (Nat.shiftRight r 11) nd.ng)
                      (eq5 (ek nd m) (fun x => ek nd (Nat.succ (Nat.shiftRight r 11))
                        (ek nd (Nat.land r 2047) x))) false) false)) nd.n)
                (allB (fun m => allB (fun a =>
                  force (dig 11 2047 nd.cl (Nat.add (Nat.mul m nd.ng) a)) fun r =>
                    cond (Nat.blt r nd.n)
                      (eq5 (fun x => ek nd (Nat.succ a) (ek nd m x)) (ek nd r)) false) nd.ng) nd.n)
                false) false) false) false) false) false) false

/-- at most 22 classes (large `K`), or at most 22 elements (small `K`) -/
def chkCls (nd : Node) : Bool :=
  cond nd.small (Nat.ble nd.n 22)
    (cond (Nat.ble nd.nc 22)
      (allB (fun m => force (dig 16 65535 nd.ccert m) fun r =>
        cond (Nat.blt (Nat.land r 31) nd.nc)
          (eq5 (fun x => ek nd (Nat.shiftRight r 5) (ek nd (ix nd.crep (Nat.land r 31)) x))
            (fun x => ek nd m (ek nd (Nat.shiftRight r 5) x))) false) nd.n) false)

/-- `t2 * K` is closed under left multiplication by the elements `mg` -/
def chkCov (nd : Node) : Bool :=
  cond (Nat.beq (ix nd.t2 0) 0)
    (cond (Nat.blt 0 nd.nT2)
      (cond (allB (fun j => Nat.blt (ix nd.t2 j) nd.top.nE) nd.nT2)
        (cond (allL nd.mg (fun _ g => Nat.blt g nd.top.nE) 0)
          (allB (fun j => allL nd.mg (fun a g =>
            force (dig 24 16777215 nd.clo2 (Nat.add (Nat.mul j (len nd.mg)) a)) fun r =>
              cond (Nat.blt (Nat.land r 2047) nd.nT2)
                (eq5 (fun x => at' nd.top.E g (at' nd.top.E (ix nd.t2 j) x))
                  (fun x => at' nd.top.E (ix nd.t2 (Nat.land r 2047)) (ek nd (Nat.shiftRight r 11) x)))
                false) 0) nd.nT2) false) false) false) false

/-- representative number `q` of the cosets of `K` -/
def tq (nd : Node) (q x : ℕ) : ℕ :=
  at' nd.top.T1 (Nat.div q nd.nT2) (at' nd.top.E (ix nd.t2 (Nat.mod q nd.nT2)) x)

def cosOK (nd : Node) (q : ℕ) : Bool :=
  force (dig 36 68719476735 nd.cos q) fun r =>
    cond (Nat.blt (Nat.land r 255) nd.nr)
      (cond (Nat.blt (Nat.land (Nat.shiftRight r 8) 63) nd.nn)
        (eq5 (fun x => tq nd q (at' nd.NP (Nat.land (Nat.shiftRight r 8) 63)
            (ek nd (Nat.shiftRight r 25) x)))
          (fun x => at' nd.NP (Nat.land (Nat.shiftRight r 8) 63)
            (ek nd (Nat.land (Nat.shiftRight r 14) 2047) (tq nd (dig 16 65535 nd.rq (Nat.land r 255)) x))))
        false) false

/-- every coset is equivalent to one of the listed representatives -/
def chkCos (nd : Node) : Bool :=
  cond (Nat.beq nd.nq (Nat.mul nd.nT1 nd.nT2))
    (cond (Nat.ble nd.nT1 nd.top.nT1)
      (cond (cond nd.small (Nat.beq nd.nT1 1) (Nat.beq nd.nT1 nd.top.nT1))
        (allB (cosOK nd) nd.nq) false) false) false

/-- `y h = h y` or `y h = h h y` -/
def hOK (h y : ℕ → ℕ) : Bool :=
  cond (eq5 (fun x => y (h x)) (fun x => h (y x))) true
    (eq5 (fun x => y (h x)) (fun x => h (h (y x))))

/-- the elements `NP` lie in `G` and normalise `K` (and the subgroup of `h` for small `K`) -/
def chkNP (hc : ℕ) (nd : Node) : Bool :=
  allB (fun m => cond (eq42 (at' nd.NP m) (up UU (dig 28 268435455 nd.npu m)))
    (cond (allB (fun a => eq5 (fun x => at' nd.NP m (ek nd (Nat.succ a) x))
        (fun x => ek nd (dig 11 2047 nd.npk (Nat.add (Nat.mul m nd.ng) a)) (at' nd.NP m x))) nd.ng)
      (cond nd.small (hOK (at' hc 0) (at' nd.NP m)) true) false) false) nd.nn

/-- a representative that generates an element of order 5 with `K`, or a conjugate of an earlier
node, or that lies in `K` -/
def repOK (GC : List (List ℕ)) (HC : List ℕ) (i : ℕ) (nd : Node) (rho : ℕ) (l : List ℕ) : Bool :=
  force (dig 16 65535 nd.rq rho) fun q =>
  cond (Nat.blt q nd.nq)
   (Nat.rec (motive := fun _ => Bool) (eq5 (tq nd q) (ek nd (nth 0 l 1)))
    (fun k _ => Nat.rec (motive := fun _ => Bool)
      (cond (eq5 (evw (ek nd) (tq nd q) 12 (nth 0 l 1)) (fun x => x)) false
        (eq5 (fun x => evw (ek nd) (tq nd q) 12 (nth 0 l 1) (evw (ek nd) (tq nd q) 12 (nth 0 l 1)
          (evw (ek nd) (tq nd q) 12 (nth 0 l 1) (evw (ek nd) (tq nd q) 12 (nth 0 l 1)
          (evw (ek nd) (tq nd q) 12 (nth 0 l 1) x))))) (fun x => x)))
      (fun j _ => cond (Nat.blt j i)
        (cond (allL (nth [] GC j) (fun a c =>
            eq5 (fun x => evw (ek nd) (tq nd q) 12 (nth 0 l (Nat.succ (Nat.succ a))) (up UU (nth 0 l 1) x))
              (fun x => up UU (nth 0 l 1) (at' c 0 x))) 0)
          (cond nd.small (cond (Nat.beq (nth 0 HC j) 0) true
            (cond (Nat.beq (nth 0 HC j) (nth 0 HC i))
              (hOK (at' (nth 0 HC i) 0) (up UU (nth 0 l 1))) false))
            (Nat.beq (nth 0 HC j) 0)) false) false) k) (nth 0 l 0)) false

def chkRep (GC : List (List ℕ)) (HC : List ℕ) (i : ℕ) (nd : Node) : Bool :=
  cond (Nat.beq (len nd.reps) nd.nr) (allL nd.reps (repOK UU GC HC i nd) 0) false

/-- everything needed about node `i` -/
def chkNode (GC : List (List ℕ)) (HC : List ℕ) (i : ℕ) (nd : Node) : Bool :=
  cond (chkA (nth [] GC i) nd) (cond (chkCls nd) (cond (chkCov nd) (cond (chkCos nd)
    (cond (chkNP UU (nth 0 HC i) nd) (chkRep UU GC HC i nd) false) false) false) false) false

/-- `K` (given by the node `nd`) contains the centraliser of `h`, and `h` is not conjugate to its
inverse when `o3` is set -/
def chkH (h : ℕ) (hu : ℕ) (o3 : Bool) (mgf : List ℕ) (nd : Node) : Bool :=
  cond (eq42 (at' h 0) (up UU hu))
    (cond (allL mgf (fun a g => cond (Nat.beq g (ix nd.el (Nat.succ a)))
        (eq5 (fun x => at' nd.top.E g (at' h 0 x)) (fun x => at' h 0 (at' nd.top.E g x))) false) 0)
      (cond (Nat.beq (len mgf) nd.ng)
        (allB (fun q => cond (Nat.beq q 0) true
          (cond (eq5 (fun x => tq nd q (at' h 0 x)) (fun x => at' h 0 (tq nd q x))) false
            (cond o3 (cond (eq5 (fun x => tq nd q (at' h 0 x)) (fun x => at' h 0 (at' h 0 (tq nd q x))))
              false true) true))) nd.nq) false) false) false

end

end BrauerBound
