module

public import K2199.Data

@[expose] public section

/-! Monomial maps of `F_5^12`, and Boolean tests about them that Lean's kernel can run quickly. -/

namespace K2199

/-- The 12-dimensional space over the field with 5 elements. -/
abbrev V := Fin 12 → ZMod 5

/-- A monomial map (zero coefficients allowed): coordinate `k` of the image of `v` is
`c k * v (p k)`. Indices and coefficients are natural numbers, so that the kernel computes fast. -/
structure Mono where
  p : ℕ → ℕ
  c : ℕ → ℕ
  hp : ∀ k, p k < 12
  hc : ∀ k, c k < 5

def ev (m : Mono) (v : V) : V := fun k => (m.c k : ZMod 5) * v ⟨m.p k, m.hp k⟩

def comp (m n : Mono) : Mono :=
  ⟨fun k => n.p (m.p k), fun k => Nat.mod (Nat.mul (m.c k) (n.c (m.p k))) 5,
    fun _ => n.hp _, fun _ => Nat.mod_lt _ (by norm_num)⟩
def one : Mono := ⟨fun k => Nat.mod k 12, fun _ => 1, fun _ => Nat.mod_lt _ (by norm_num),
  fun _ => by norm_num⟩

lemma ev_comp (m n : Mono) (v : V) : ev (comp m n) v = ev m (ev n v) := by
  funext k
  have : ((Nat.mod (Nat.mul (m.c k) (n.c (m.p k))) 5 : ℕ) : ZMod 5)
      = (m.c k : ZMod 5) * (n.c (m.p k) : ZMod 5) := by
    rw [← Nat.cast_mul]; exact ZMod.natCast_mod _ 5
  simp only [ev, comp, this, mul_assoc]
lemma ev_one (v : V) : ev one v = v := by
  funext k
  have : (⟨Nat.mod k 12, one.hp k⟩ : Fin 12) = k := Fin.ext (Nat.mod_eq_of_lt k.2)
  show ((1 : ℕ) : ZMod 5) * v ⟨Nat.mod k 12, _⟩ = v k
  rw [this]; simp
lemma ev_add (m : Mono) (u v : V) : ev m (u + v) = ev m u + ev m v := by
  funext k; simp [ev, mul_add]
lemma ev_sub (m : Mono) (u v : V) : ev m (u - v) = ev m u - ev m v := by
  funext k; simp [ev, mul_sub]
lemma ev_zero (m : Mono) : ev m 0 = 0 := by funext k; simp [ev]

/-- `f` holds for all numbers below `n`. -/
def allB (n : ℕ) (f : ℕ → Bool) : Bool := @Nat.rec (fun _ => Bool) true (fun i r => and (f i) r) n

lemma allB_iff (n : ℕ) (f : ℕ → Bool) : allB n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allB]
  | succ n ih =>
    have : allB (n + 1) f = and (f n) (allB n f) := rfl
    rw [this, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact h2 i h
      · exact h1
    · intro h; exact ⟨h n (Nat.lt_succ_self n), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

lemma cast_inj5 {a b : ℕ} (ha : a < 5) (hb : b < 5) (h : (a : ZMod 5) = b) : a = b := by
  have := (ZMod.natCast_eq_natCast_iff' a b 5).mp h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- Test: the two monomial maps are equal. -/
def sameB (m n : Mono) : Bool :=
  allB 12 fun k => and (Nat.beq (m.c k) (n.c k))
    (or (Nat.beq (m.c k) 0) (Nat.beq (m.p k) (n.p k)))

lemma sameB_iff (m n : Mono) : sameB m n = true ↔ ∀ v, ev m v = ev n v := by
  unfold sameB
  simp only [allB_iff, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq]
  constructor
  · intro h v
    funext k
    obtain ⟨h1, h2⟩ := h k k.2
    rcases h2 with h2 | h2
    · simp [ev, ← h1, h2]
    · simp only [ev, ← h1]
      congr 2
      exact Fin.ext h2
  · intro h k hk
    have e1 := congrFun (h (Pi.single ⟨m.p k, m.hp k⟩ 1)) ⟨k, hk⟩
    have e2 := congrFun (h (Pi.single ⟨n.p k, n.hp k⟩ 1)) ⟨k, hk⟩
    by_cases hpk : m.p k = n.p k
    · simp only [ev, hpk, Pi.single_eq_same, mul_one] at e1
      exact ⟨cast_inj5 (m.hc k) (n.hc k) e1, Or.inr hpk⟩
    · have hne : (⟨n.p k, n.hp k⟩ : Fin 12) ≠ ⟨m.p k, m.hp k⟩ :=
        fun e => hpk (congrArg Fin.val e).symm
      simp only [ev, Pi.single_eq_same, mul_one, Pi.single_eq_of_ne hne,
        Pi.single_eq_of_ne hne.symm, mul_zero] at e1 e2
      have a1 : m.c k = 0 := cast_inj5 (m.hc k) (by norm_num) (by simpa using e1)
      have a2 : n.c k = 0 := cast_inj5 (n.hc k) (by norm_num) (by simpa using e2.symm)
      exact ⟨a1.trans a2.symm, Or.inl a1⟩

/-- The `l`-th entry of row `k` of the sum of the listed monomial matrices, as a natural number. -/
def entry (ms : List Mono) (k l : ℕ) : ℕ :=
  @List.rec Mono (fun _ => ℕ) 0
    (fun m _ r => Nat.add (cond (Nat.beq (m.p k) l) (m.c k) 0) r) ms

/-- Test: row `k` of the sum of the listed monomial matrices is zero. -/
def rowzB (ms : List Mono) (k : ℕ) : Bool :=
  allB 12 fun l => Nat.beq (Nat.mod (entry ms k l) 5) 0

lemma sum_ev (ms : List Mono) (k : Fin 12) (v : V) :
    (ms.map fun m => ev m v k).sum = ∑ l : Fin 12, (entry ms k l : ZMod 5) * v l := by
  induction ms with
  | nil => simp [entry]
  | cons m ms ih =>
    have h : ∀ l : Fin 12, (entry (m :: ms) k l : ZMod 5)
        = (if l = ⟨m.p k, m.hp k⟩ then (m.c k : ZMod 5) else 0) + entry ms k l := by
      intro l
      have : entry (m :: ms) k l = cond (Nat.beq (m.p k) l) (m.c k) 0 + entry ms k l := rfl
      rw [this, Nat.cast_add]
      congr 1
      by_cases hl : l = ⟨m.p k, m.hp k⟩
      · subst hl; simp
      · have : Nat.beq (m.p k) l = false := by
          rw [Bool.eq_false_iff]; intro e
          exact hl (Fin.ext (Nat.eq_of_beq_eq_true e).symm)
        simp [this, hl]
    simp only [h, add_mul, Finset.sum_add_distrib, List.map_cons, List.sum_cons, ih]
    simp [ev]

lemma rowzB_spec {ms : List Mono} {k : ℕ} (h : rowzB ms k = true) (hk : k < 12) (v : V) :
    (ms.map fun m => ev m v ⟨k, hk⟩).sum = 0 := by
  rw [sum_ev]
  refine Finset.sum_eq_zero fun l _ => ?_
  have := Nat.eq_of_beq_eq_true ((allB_iff _ _).mp h l l.2)
  have h5 : ((entry ms k l : ℕ) : ZMod 5) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero this
  rw [h5, zero_mul]

/-- Reads a monomial map from its number in base 128. -/
def ofCode (n : ℕ) : Mono :=
  ⟨fun k => Nat.mod (Nat.mod (Nat.shiftRight n (Nat.mul 7 k)) 16) 12,
   fun k => Nat.mod (Nat.mod (Nat.shiftRight n (Nat.add (Nat.mul 7 k) 4)) 8) 5,
   fun _ => Nat.mod_lt _ (by norm_num), fun _ => Nat.mod_lt _ (by norm_num)⟩

/-- Entry `i` of a list of numbers (0 outside the list). -/
def look (L : List ℕ) (i : ℕ) : ℕ :=
  @List.rec ℕ (fun _ => ℕ → ℕ) (fun _ => 0)
    (fun a _ r i => @Nat.rec (fun _ => ℕ) a (fun j _ => r j) i) L i

def gen (s : ℕ) : Mono := ofCode (look genCodes s)
def tab (i : ℕ) : Mono := ofCode (look tabCodes i)
def pj (j : ℕ) : Mono := ofCode (look blkCodes j)
def ginv (s : ℕ) : ℕ := Nat.mod (Nat.add s 4) 8
def nxt (s i : ℕ) : ℕ := Nat.mod (Nat.div (look nxtCodes s) (Nat.pow 192 i)) 192
def bnxt (s j : ℕ) : ℕ := Nat.mod (Nat.div (look blkNxtCodes s) (Nat.pow 12 j)) 12

/-- Test: the linear map `m` sends block subspace `j` into block subspace `j'`. -/
def intoB (m : Mono) (j j' : ℕ) : Bool := sameB (comp (pj j') (comp m (pj j))) (comp m (pj j))

/-- `4 m`, which is `-m` over the field with 5 elements. -/
def neg (m : Mono) : Mono :=
  ⟨m.p, fun k => Nat.mod (Nat.mul 4 (m.c k)) 5, m.hp, fun _ => Nat.mod_lt _ (by norm_num)⟩
lemma ev_neg (m : Mono) (v : V) : ev (neg m) v = - ev m v := by
  funext k
  have : ((Nat.mod (Nat.mul 4 (m.c k)) 5 : ℕ) : ZMod 5) = - (m.c k : ZMod 5) := by
    have h1 : ((Nat.mod (Nat.mul 4 (m.c k)) 5 : ℕ) : ZMod 5) = ((4 * m.c k : ℕ) : ZMod 5) :=
      ZMod.natCast_mod _ 5
    have h4 : (4 : ZMod 5) = -1 := by decide
    rw [h1, Nat.cast_mul]; push_cast; rw [h4]; ring
  show ((Nat.mod (Nat.mul 4 (m.c k)) 5 : ℕ) : ZMod 5) * _ = -((m.c k : ZMod 5) * _)
  rw [this, neg_mul]; rfl

/-- Test: `q` has order dividing 4, keeps block subspace `j`, and `1 + q + q² + q³` maps the
whole space into it. -/
def goodB (q : Mono) (j : ℕ) : Bool :=
  and (intoB q j j) <| and (sameB (comp q (comp q (comp q q))) one) <|
  allB 12 fun k => rowzB [one, q, comp q q, comp q (comp q q),
    neg (pj j), neg (comp (pj j) q), neg (comp (pj j) (comp q q)),
    neg (comp (pj j) (comp q (comp q q)))] k

/-- The vector `w = e₂ + 2 e₅ + f₀ + ⋯ + f₅`, as natural numbers. -/
def wN (k : ℕ) : ℕ := look [0, 0, 1, 0, 0, 2, 1, 1, 1, 1, 1, 1] k
/-- Coordinate `k` of `m w`. -/
def evw (m : Mono) (k : ℕ) : ℕ := Nat.mul (m.c k) (wN (m.p k))

/-- Test: coordinate `k` of `1 + q + q² + q³` vanishes on block subspaces `j` and `1`,
but not at `w`. -/
def badAt (q : Mono) (j k : ℕ) : Bool :=
  and (rowzB [pj j, comp q (pj j), comp q (comp q (pj j)), comp q (comp q (comp q (pj j)))] k) <|
  and (rowzB [pj 1, comp q (pj 1), comp q (comp q (pj 1)), comp q (comp q (comp q (pj 1)))] k) <|
  not (Nat.beq (Nat.mod (Nat.add (evw one k) (Nat.add (evw q k)
    (Nat.add (evw (comp q q) k) (evw (comp q (comp q q)) k)))) 5) 0)

/-- Test: some coordinate works in `badAt`. -/
def badB (q : Mono) (j : ℕ) : Bool := not (allB 12 fun k => not (badAt q j k))

end K2199
