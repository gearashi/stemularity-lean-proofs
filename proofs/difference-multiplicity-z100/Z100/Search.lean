module

public import Z100.Basic

@[expose] public section

/-! # The three searches as Boolean functions that the kernel evaluates -/

namespace Z100

/-- `n`-th entry of a list, or `d` -/
noncomputable def nth {α : Type} (d : α) (l : List α) : ℕ → α :=
  @List.rec α (fun _ => ℕ → α) (fun _ => d) (fun a _ ih n => @Nat.rec (fun _ => α) a (fun k _ => ih k) n) l

theorem nth_mem {α : Type} (d : α) (l : List α) : ∀ n, nth d l n ∈ l ∨ nth d l n = d := by
  induction l with
  | nil => intro n; right; rfl
  | cons a l ih =>
    intro n
    cases n with
    | zero => left; exact List.mem_cons_self
    | succ k =>
      rcases ih k with h | h
      · left; exact List.mem_cons_of_mem _ h
      · right; exact h

/-- digit `i` of `P` in base 256 -/
def dig (P i : ℕ) : ℕ := Nat.mod (Nat.div P (Nat.pow 256 i)) 256

/-- search trees for the certificates; nothing is proved about them -/
inductive Tree where
  | e : Tree
  | n (k v : ℕ) (a b : Tree) : Tree

noncomputable def look (T : Tree) : ℕ → ℕ :=
  @Tree.rec (fun _ => ℕ → ℕ) (fun _ => 0)
    (fun k v _ _ iha ihb P => @Bool.rec (fun _ => ℕ) (@Bool.rec (fun _ => ℕ) (ihb P) (iha P) (Nat.blt P k)) v (Nat.beq P k)) T

def cj (c : ℕ) : ℕ := Nat.div c 2097152
def cu (c : ℕ) : ℕ := Nat.mod (Nat.div c 16384) 128
def cw (c : ℕ) : ℕ := Nat.mod (Nat.div c 128) 128
def cv (c : ℕ) : ℕ := Nat.mod c 128

def idx10 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

/-! ### Stage 1: numbers of elements in the classes modulo 10 -/

/-- `256^10 - 1` and the digit bounds: digit 0 at most 32, the others at most 20 -/
def t1 (P Q : ℕ) : Bool :=
  dt 1208925819614629174706175 507274755681432634092383 606833352590872683774080 (Nat.mul P Q)

def o1 (i : ℕ) : List (ℕ × ℕ) :=
  [0, 1, 2, 3, 4, 5].map fun v => (Nat.mul v (Nat.pow 256 i), Nat.mul v (Nat.pow 256 (Nat.sub 10 i)))

noncomputable def ok1 (tab : List ℕ) (P c : ℕ) : Bool :=
  (Nat.blt (cj c) 243 && Nat.beq (Nat.mod (Nat.mul (cu c) (cw c)) 100) 1) &&
    idx10.all fun r => Nat.beq (dig P (Nat.mod (Nat.add (Nat.mul (cu c) r) (cv c)) 10)) (dig (nth 0 tab (cj c)) r)

noncomputable def leaf1 (tab : List ℕ) (cert : Tree) (P : ℕ) : Bool :=
  @Bool.rec (fun _ => Bool) true (ok1 tab P (look cert P)) (Nat.beq (Nat.mod P 255) 14)

/-! ### Stage 2: numbers of elements in the classes modulo 20 -/

/-- digit 0 at most 22, the others at most 10 -/
def t2 (P Q : ℕ) : Bool :=
  dt 1461501637330902918203684832716283019655932542975 670571339481237809528749511481588679606839637353 733616508150414013843418268971310692219448492160 (Nat.mul P Q)

def o2 (e i : ℕ) : List (ℕ × ℕ) :=
  (List.range (Nat.succ (dig e i))).map fun v =>
    (Nat.add (Nat.mul v (Nat.pow 256 i)) (Nat.mul (Nat.sub (dig e i) v) (Nat.pow 256 (Nat.add i 10))),
     Nat.add (Nat.mul v (Nat.pow 256 (Nat.sub 20 i))) (Nat.mul (Nat.sub (dig e i) v) (Nat.pow 256 (Nat.sub 10 i))))

abbrev Seq := List (ℕ × ℕ)

noncomputable def seqAt (S : List (List Seq)) (j : ℕ) : Seq := nth [] (nth [] S (Nat.div j 32)) (Nat.mod j 32)

noncomputable def ok2 (S : List (List Seq)) (P c : ℕ) : Bool :=
  (!(seqAt S (cj c)).isEmpty && Nat.beq (Nat.mod (Nat.mul (cu c) (cw c)) 100) 1) &&
    (seqAt S (cj c)).all fun x => Nat.beq (dig P (Nat.mod (Nat.add (Nat.mul (cu c) x.1) (cv c)) 20)) x.2

noncomputable def leaf2 (S : List (List Seq)) (cert : Tree) (P : ℕ) : Bool := ok2 S P (look cert P)

noncomputable def stage2 (S : List (List Seq)) (cert : Tree) (e : ℕ) : Bool :=
  go t2 (leaf2 S cert) (idx10.map (o2 e)) 0 0

/-! ### Stage 3: the elements themselves -/

/-- `16^100 - 1`; digit 0 is free, the others at most 2 -/
def t3 (P Q : ℕ) : Bool :=
  dt 2582249878086908589655919172003011874329705792829223512830659356540647622016841194629645353280137831435903171972747493375 860749959362302863218639724001003958109901930943074504276886452180215874005613731543215117760045943811967723990915831120 1377199934979684581149823558401606332975843089508919206843018323488345398408981970469144188416073510099148358385465329792 (Nat.mul P Q)

/-- The well-formedness of a sequence of classes -/
def wf : Seq → Bool
  | a :: b :: t => !(Nat.beq (a.1 % 5) (b.1 % 5)) &&
      ((a :: b :: t).all fun x => Nat.blt x.1 20 && Nat.blt 0 x.2 && Nat.blt x.2 4) &&
      decide ((a :: b :: t).map Prod.fst).Nodup
  | _ => false

noncomputable def look3 (tab : List (List (ℕ × ℕ))) (x : ℕ × ℕ) : List (ℕ × ℕ) :=
  nth [] tab (Nat.add (Nat.mul 3 x.1) (Nat.pred x.2))

noncomputable def ref (tab0 tab1 : List (List (ℕ × ℕ))) : Seq → Bool
  | a :: b :: t => go t3 (fun _ => false) (look3 tab1 a :: look3 tab1 b :: t.map (look3 tab0)) 0 0
  | _ => false

end Z100
