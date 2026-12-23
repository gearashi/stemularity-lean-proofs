module

public import STS15.Systems

@[expose] public section

/-!
# Checking all Pasch switches of a system

For a system given by a block list `q`, the list `l` has one entry for every Pasch configuration
in normal position (`a < b`, `a < f`, `b < c, d, e`). An entry packs `a, b, d`, the number `j` of the
system reached by the switch, a permutation that maps system `j` onto the switched system, and its
inverse. The checks are proved to mean what they should.
-/

namespace STS15

/-- `p w` for all entries `w` of a list. -/
noncomputable def allL (l : List ℕ) (p : ℕ → Bool) : Bool :=
  List.rec true (fun w _ ih => cond (p w) ih false) l

theorem allL_iff {l : List ℕ} {p : ℕ → Bool} : allL l p = true ↔ ∀ w ∈ l, p w = true := by
  induction l with
  | nil => simp [allL]
  | cons w l ih =>
    change cond (p w) (allL l p) false = true ↔ _
    rw [List.forall_mem_cons, ← ih]
    cases p w <;> simp

/-- First point of an entry. -/
def entA (w : ℕ) : ℕ := Nat.land w 15
/-- Second point of an entry. -/
def entB (w : ℕ) : ℕ := Nat.land (Nat.shiftRight w 4) 15
/-- Fourth point of an entry. -/
def entD (w : ℕ) : ℕ := Nat.land (Nat.shiftRight w 8) 15
/-- Number of the system reached. -/
def entJ (w : ℕ) : ℕ := Nat.land (Nat.shiftRight w 12) 255
/-- The permutation. -/
def entS (w : ℕ) : ℕ := Nat.land (Nat.shiftRight w 20) 1152921504606846975
/-- Its inverse. -/
def entI (w : ℕ) : ℕ := Nat.land (Nat.shiftRight w 80) 1152921504606846975

theorem ent_code {w a b d : ℕ} (ha : a < 15) (hb : b < 15) (hd : d < 15)
    (h : Nat.land w 4095 = Nat.add a (Nat.add (Nat.mul 16 b) (Nat.mul 256 d))) :
    entA w = a ∧ entB w = b ∧ entD w = d := by
  have e1 : Nat.land w 4095 = w % 4096 := Nat.and_two_pow_sub_one_eq_mod w 12
  have e2 : entA w = w % 16 := Nat.and_two_pow_sub_one_eq_mod w 4
  have e3 : entB w = (w / 16) % 16 := by
    have : entB w = (w >>> 4) % 16 := Nat.and_two_pow_sub_one_eq_mod _ 4
    rw [this, Nat.shiftRight_eq_div_pow]
  have e4 : entD w = (w / 256) % 16 := by
    have : entD w = (w >>> 8) % 16 := Nat.and_two_pow_sub_one_eq_mod _ 4
    rw [this, Nat.shiftRight_eq_div_pow]
  have h' : w % 4096 = a + (16 * b + 256 * d) := by rw [← e1]; exact h
  rw [e2, e3, e4]
  omega

/-- A number that depends only on the set `{a, b, c}`. -/
def mask (a b c : ℕ) : ℕ := Nat.add (Nat.pow 2 a) (Nat.add (Nat.pow 2 b) (Nat.pow 2 c))

theorem mask_eq {a b c x y z : Fin 15} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) (h4 : x ≠ y)
    (h5 : x ≠ z) (h6 : y ≠ z) (h : ({x, y, z} : Finset (Fin 15)) = {a, b, c}) :
    mask x y z = mask a b c := by
  have e : ∀ {a b c : Fin 15}, a ≠ b → a ≠ c → b ≠ c →
      ∑ i ∈ ({a, b, c} : Finset (Fin 15)), 2 ^ (i : ℕ) = mask a b c := by
    intro a b c h1 h2 h3
    rw [Finset.sum_insert (by simp [h1, h2]), Finset.sum_insert (by simp [h3]),
      Finset.sum_singleton]
    rfl
  rw [← e h1 h2 h3, ← e h4 h5 h6, h]

/-- `m` is one of four numbers. -/
def isOld (m m1 m2 m3 m4 : ℕ) : Bool :=
  cond (Nat.beq m m1) true (cond (Nat.beq m m2) true (cond (Nat.beq m m3) true (Nat.beq m m4)))

/-- Table of the blocks of `q` that are not among the four old ones. -/
noncomputable def keep (q m1 m2 m3 m4 : ℕ) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun k ih => cond (isOld (mask (bx q k) (bY q k) (bz q k)) m1 m2 m3 m4) ih
    (Nat.lor ih (blk (bx q k) (bY q k) (bz q k)))) n

/-- Table of the switched system. -/
noncomputable def swT (q a b c d e f : ℕ) : ℕ :=
  Nat.lor (keep q (mask a b c) (mask a d e) (mask f b d) (mask f c e) (len q))
    (Nat.lor (Nat.lor (blk a b d) (blk a c e)) (Nat.lor (blk f b c) (blk f d e)))

theorem ext_swT {S S' : STS} {q : ℕ} (hq : Has S q) {a b c d e f : Fin 15}
    (hP : HasP S a b c d e f)
    (hS : S'.blocks = (S.blocks \ old a b c d e f) ∪ new a b c d e f) :
    Ext S' (swT q a b c d e f) := by
  have hnew : ∀ x y z : Fin 15, {x, y, z} ∈ new a b c d e f → TriN S' x y z := by
    intro x y z h
    exact triN_val.mpr (by unfold Tri; rw [hS]; exact Finset.mem_union_right _ h)
  have hkeep : ∀ n ≤ len q, Ext S' (keep q (mask a b c) (mask a d e) (mask f b d) (mask f c e) n) := by
    intro n
    induction n with
    | zero => intro _; exact ext_zero S'
    | succ n ih =>
      intro hn
      change Ext S' (cond (isOld (mask (bx q n) (bY q n) (bz q n)) _ _ _ _) (keep q _ _ _ _ n)
        (Nat.lor (keep q _ _ _ _ n) _))
      cases ho : isOld (mask (bx q n) (bY q n) (bz q n)) (mask a b c) (mask a d e) (mask f b d)
          (mask f c e) with
      | true => exact ih (by omega)
      | false =>
        rw [Bool.cond_false]
        refine (ih (by omega)).lor (ext_blk ?_)
        obtain ⟨hx, hy, hz, ht⟩ := hq n (by omega)
        refine ⟨hx, hy, hz, ?_⟩
        unfold Tri
        rw [hS]
        refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ht, ?_⟩)
        intro hO
        have hn := ht.ne
        have hO' : isOld (mask (bx q n) (bY q n) (bz q n)) (mask a b c) (mask a d e) (mask f b d)
            (mask f c e) = true := by
          simp only [old, Finset.mem_insert, Finset.mem_singleton] at hO
          have k : ∀ {u v w : Fin 15}, Tri S u v w →
              ({⟨bx q n, hx⟩, ⟨bY q n, hy⟩, ⟨bz q n, hz⟩} : Finset (Fin 15)) = {u, v, w} →
              Nat.beq (mask (bx q n) (bY q n) (bz q n)) (mask u v w) = true := by
            intro u v w hu he
            have := mask_eq hu.ne.1 hu.ne.2.1 hu.ne.2.2 hn.1 hn.2.1 hn.2.2 he
            simp only at this
            rw [this, Nat.beq_refl]
          unfold isOld
          rcases hO with h | h | h | h
          · rw [k hP.2.1 h]; rfl
          · rw [k hP.2.2.1 h]; cases Nat.beq _ (mask a b c) <;> rfl
          · rw [k hP.2.2.2.1 h]
            cases Nat.beq _ (mask a b c) <;> cases Nat.beq _ (mask a d e) <;> rfl
          · rw [k hP.2.2.2.2 h]
            cases Nat.beq _ (mask a b c) <;> cases Nat.beq _ (mask a d e) <;>
              cases Nat.beq _ (mask f b d) <;> rfl
        rw [ho] at hO'; cases hO'
  refine (hkeep _ le_rfl).lor (((ext_blk ?_).lor (ext_blk ?_)).lor ((ext_blk ?_).lor (ext_blk ?_)))
    <;> apply hnew <;> simp [new]

/-- `x` differs from five other numbers. -/
def ne5 (x a b c d e : ℕ) : Bool :=
  cond (Nat.beq x a) false (cond (Nat.beq x b) false (cond (Nat.beq x c) false
    (cond (Nat.beq x d) false (cond (Nat.beq x e) false true))))

theorem ne5_spec {x a b c d e : ℕ} (h : ne5 x a b c d e = true) :
    x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d ∧ x ≠ e := by
  unfold ne5 at h
  have k : ∀ {y : ℕ} {r : Bool}, cond (Nat.beq x y) false r = true → x ≠ y ∧ r = true := by
    intro y r h
    cases hb : Nat.beq x y with
    | true => rw [hb] at h; cases h
    | false =>
      rw [hb] at h
      exact ⟨(by rintro rfl; rw [Nat.beq_refl] at hb; cases hb), h⟩
  obtain ⟨h1, h⟩ := k h
  obtain ⟨h2, h⟩ := k h
  obtain ⟨h3, h⟩ := k h
  obtain ⟨h4, h⟩ := k h
  exact ⟨h1, h2, h3, h4, (k h).1⟩

/-- Check of one entry: the four blocks are there, the six points differ, and the permutation maps
system `j` onto the switched system. -/
noncomputable def entOK (t : BT) (T q w a b c d e f : ℕ) : Bool :=
  cond (Nat.beq (look T a b) (Nat.succ c)) (cond (Nat.beq (look T a d) (Nat.succ e))
    (cond (Nat.beq (look T f b) (Nat.succ d)) (cond (Nat.beq (look T f c) (Nat.succ e))
      (cond (ne5 a b c d e f) (cond (ne5 b a c d e f) (cond (ne5 c a b d e f)
        (cond (ne5 d a b c e f) (cond (ne5 e a b c d f)
          (cond (Nat.blt a 15) (cond (Nat.blt b 15) (cond (Nat.blt c 15) (cond (Nat.blt d 15)
            (cond (Nat.blt e 15) (cond (Nat.blt f 15) (cond (Nat.blt (entJ w) 80)
              (cond (permOK (entS w) (entI w))
                (mapsTo (swT q a b c d e f) (t.get (entJ w)) (entS w)) false)
              false) false) false) false) false) false) false) false) false) false) false) false)
      false) false) false) false

/-- Check of the entry `w`, with the points read from the table. -/
noncomputable def entryOK (t : BT) (T q w : ℕ) : Bool :=
  entOK t T q w (entA w) (entB w) (Nat.pred (look T (entA w) (entB w))) (entD w)
    (Nat.pred (look T (entA w) (entD w))) (Nat.pred (look T (entB w) (entD w)))

/-- `x` is among the codes of the entries. -/
noncomputable def memC (x : ℕ) (l : List ℕ) : Bool :=
  List.rec false (fun w _ ih => cond (Nat.beq (Nat.land w 4095) x) true ih) l

theorem memC_spec {x : ℕ} {l : List ℕ} (h : memC x l = true) : ∃ w ∈ l, Nat.land w 4095 = x := by
  induction l with
  | nil => exact absurd h (by change ¬ (false = true); simp)
  | cons w l ih =>
    replace h : cond (Nat.beq (Nat.land w 4095) x) true (memC x l) = true := h
    cases hb : Nat.beq (Nat.land w 4095) x with
    | true => exact ⟨w, List.mem_cons_self, Nat.eq_of_beq_eq_true hb⟩
    | false =>
      rw [hb] at h
      obtain ⟨v, hv, h'⟩ := ih h
      exact ⟨v, List.mem_cons_of_mem _ hv, h'⟩

/-- `if p then r else true`. -/
def imp (p r : Bool) : Bool := cond p r true

theorem imp_spec {p r : Bool} (h : imp p r = true) (hp : p = true) : r = true := by
  subst hp; exact h

/-- Every Pasch configuration in normal position has an entry in the list. -/
noncomputable def complete (T : ℕ) (l : List ℕ) : Bool :=
  allTo 15 fun a => allTo 15 fun b => imp (Nat.blt a b) (allTo 15 fun d => imp (Nat.blt b d)
    (imp (Nat.blt (Nat.succ b) (look T a b)) (imp (Nat.blt (Nat.succ b) (look T a d))
      (imp (Nat.blt (Nat.succ a) (look T b d))
        (imp (Nat.beq (look T (Nat.pred (look T a b)) (Nat.pred (look T a d))) (look T b d))
          (memC (Nat.add a (Nat.add (Nat.mul 16 b) (Nat.mul 256 d))) l))))))

/-- The set of neighbours, as a number: bit `j` is set when some entry leads to `j ≠ i`. -/
noncomputable def nbr (i : ℕ) (l : List ℕ) : ℕ :=
  List.rec 0 (fun w _ ih => Nat.lor ih
    (cond (Nat.beq (entJ w) i) 0 (Nat.shiftLeft 1 (entJ w)))) l

theorem nbr_spec {i j : ℕ} {l : List ℕ} :
    (nbr i l).testBit j = true ↔ j ≠ i ∧ ∃ w ∈ l, entJ w = j := by
  induction l with
  | nil => simp [nbr]
  | cons w l ih =>
    change (nbr i l ||| (cond (Nat.beq (entJ w) i) 0 (1 <<< (entJ w)))).testBit j = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih]
    have : (cond (Nat.beq (entJ w) i) 0 (1 <<< (entJ w))).testBit j = true ↔
        j ≠ i ∧ entJ w = j := by
      cases hb : Nat.beq (entJ w) i with
      | true =>
        have := Nat.eq_of_beq_eq_true hb
        simp only [Bool.cond_true, Nat.zero_testBit, Bool.false_eq_true, false_iff]
        rintro ⟨h1, h2⟩; omega
      | false =>
        have hne : entJ w ≠ i := by
          intro e; rw [e, Nat.beq_refl] at hb; cases hb
        rw [Bool.cond_false, Nat.one_shiftLeft, Nat.testBit_two_pow]
        simp only [decide_eq_true_eq]
        constructor
        · rintro rfl; exact ⟨hne, rfl⟩
        · exact fun h => h.2
    rw [this]
    simp only [List.mem_cons, exists_eq_or_imp]
    exact ⟨fun h => h.elim (fun ⟨a, b⟩ => ⟨a, Or.inr b⟩) (fun ⟨a, b⟩ => ⟨a, Or.inl b⟩),
      fun ⟨a, b⟩ => b.elim (fun c => Or.inr ⟨a, c⟩) (fun c => Or.inl ⟨a, c⟩)⟩

/-! ### The invariant -/

/-- Sum of `f k` for `k < n`. -/
noncomputable def sumTo (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun k ih => Nat.add ih (f k)) n

theorem sumTo_eq {n : ℕ} {f : ℕ → ℕ} : sumTo n f = ∑ k : Fin n, f k := by
  rw [← Finset.sum_range]
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

/-- `x, y, z` generate a Pasch configuration. -/
def Gen (S : STS) (x y z : Fin 15) : Prop :=
  ∃ c e f, Tri S x y c ∧ Tri S x z e ∧ Tri S y z f ∧ Tri S c e f

open Classical in
/-- The number of pairs `y, z` that generate a Pasch configuration with `x`. -/
noncomputable def deg (S : STS) (x : Fin 15) : ℕ :=
  ∑ y : Fin 15, ∑ z : Fin 15, if Gen S x y z then 1 else 0

/-- An isomorphism invariant: the list of the numbers `deg S x`, up to order, as one number. -/
noncomputable def inv (S : STS) : ℕ := ∑ x : Fin 15, 2 ^ (4 * deg S x)

theorem gen_relabel {S : STS} {σ : Equiv.Perm (Fin 15)} {x y z : Fin 15} :
    Gen (relabel S σ) (σ x) (σ y) (σ z) ↔ Gen S x y z := by
  constructor
  · rintro ⟨c, e, f, h1, h2, h3, h4⟩
    refine ⟨σ.symm c, σ.symm e, σ.symm f, ?_, ?_, ?_, ?_⟩ <;>
      rw [← tri_relabel (σ := σ)] <;> simpa
  · rintro ⟨c, e, f, h1, h2, h3, h4⟩
    exact ⟨σ c, σ e, σ f, tri_relabel.mpr h1, tri_relabel.mpr h2, tri_relabel.mpr h3,
      tri_relabel.mpr h4⟩

theorem inv_relabel (S : STS) (σ : Equiv.Perm (Fin 15)) : inv (relabel S σ) = inv S := by
  have hd : ∀ x, deg (relabel S σ) (σ x) = deg S x := by
    intro x
    unfold deg
    refine (Equiv.sum_comp σ _).symm.trans (Finset.sum_congr rfl fun y _ => ?_)
    refine (Equiv.sum_comp σ _).symm.trans (Finset.sum_congr rfl fun z _ => ?_)
    by_cases hg : Gen S x y z
    · rw [ite_eq_left (gen_relabel.mpr hg), ite_eq_left hg]
    · rw [ite_eq_right (fun h => hg (gen_relabel.mp h)), ite_eq_right hg]
  unfold inv
  refine (Equiv.sum_comp σ _).symm.trans (Finset.sum_congr rfl fun x _ => ?_)
  rw [hd]

theorem inv_iso {S S' : STS} (h : Iso S S') : inv S = inv S' := by
  obtain ⟨σ, rfl⟩ := iso_iff.mp h
  exact (inv_relabel S σ).symm

/-- The invariant computed from the table. -/
noncomputable def invT (T : ℕ) : ℕ :=
  sumTo 15 fun x => Nat.pow 2 (Nat.mul 4 (sumTo 15 fun y => cond (Nat.beq (look T x y) 0) 0
    (sumTo 15 fun z => cond (Nat.beq (look T x z) 0) 0 (cond (Nat.beq (look T y z) 0) 0
      (cond (Nat.beq (look T (Nat.pred (look T x y)) (Nat.pred (look T x z))) (look T y z))
        1 0)))))

theorem tri_of_look {T : ℕ} (h : okT T = true) {x y : Fin 15} (h0 : look T x y ≠ 0) :
    ∃ c, Tri (sys T h) x y c ∧ look T x y = c + 1 := by
  have hxy : x ≠ y := by rintro rfl; exact h0 (okT_diag h x)
  obtain ⟨c, hc⟩ := Tri.exists (S := sys T h) hxy
  exact ⟨c, hc, (tri_sys h).mp hc⟩

theorem not_tri_of_look {T : ℕ} (h : okT T = true) {x y : Fin 15} (h0 : look T x y = 0)
    (c : Fin 15) : ¬ Tri (sys T h) x y c := by
  rw [tri_sys h, h0]; omega

theorem beq_false_of {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  rw [Bool.eq_false_iff]; intro e; exact h (Nat.eq_of_beq_eq_true e)

section
attribute [local irreducible] look sumTo sys

theorem inner_eq {T : ℕ} (h : okT T = true) (x y z : Fin 15) (h1 : look T x y ≠ 0) :
    cond (Nat.beq (look T x z) 0) 0 (cond (Nat.beq (look T y z) 0) 0
      (cond (Nat.beq (look T (Nat.pred (look T x y)) (Nat.pred (look T x z))) (look T y z))
        1 0)) = open Classical in if Gen (sys T h) x y z then 1 else 0 := by
  obtain ⟨c, hc, hc'⟩ := tri_of_look h h1
  by_cases h2 : look T x z = 0
  · rw [h2, Nat.beq_refl, Bool.cond_true]
    symm
    refine ite_eq_right ?_
    rintro ⟨_, e, f, _, k, _⟩
    exact not_tri_of_look h h2 e k
  · rw [beq_false_of h2, Bool.cond_false]
    obtain ⟨e, he, he'⟩ := tri_of_look h h2
    by_cases h3 : look T y z = 0
    · rw [h3, Nat.beq_refl, Bool.cond_true]
      symm
      refine ite_eq_right ?_
      rintro ⟨_, _, f, _, _, k, _⟩
      exact not_tri_of_look h h3 f k
    · rw [beq_false_of h3, Bool.cond_false]
      obtain ⟨f, hf, hf'⟩ := tri_of_look h h3
      rw [hc', he', hf', Nat.pred_succ, Nat.pred_succ]
      by_cases h4 : look T c e = f + 1
      · rw [h4, Nat.beq_refl, Bool.cond_true]
        exact (ite_eq_left ⟨c, e, f, hc, he, hf, (tri_sys h).mpr h4⟩).symm
      · rw [beq_false_of h4, Bool.cond_false]
        symm
        refine ite_eq_right ?_
        rintro ⟨c', e', f', k1, k2, k3, k4⟩
        rw [k1.unique hc, k2.unique he, k3.unique hf] at k4
        exact h4 ((tri_sys h).mp k4)

theorem deg_eq {T : ℕ} (h : okT T = true) (x : Fin 15) :
    (sumTo 15 fun y => cond (Nat.beq (look T x y) 0) 0
      (sumTo 15 fun z => cond (Nat.beq (look T x z) 0) 0 (cond (Nat.beq (look T y z) 0) 0
        (cond (Nat.beq (look T (Nat.pred (look T x y)) (Nat.pred (look T x z))) (look T y z))
          1 0)))) = deg (sys T h) x := by
  unfold deg
  rw [sumTo_eq]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h1 : look T x y = 0
  · rw [h1, Nat.beq_refl, Bool.cond_true]
    symm
    refine Finset.sum_eq_zero fun z _ => ite_eq_right ?_
    rintro ⟨c, e, f, k, _⟩
    exact not_tri_of_look h h1 c k
  · rw [beq_false_of h1, Bool.cond_false, sumTo_eq]
    exact Finset.sum_congr rfl fun z _ => inner_eq h x y z h1

theorem invT_eq {T : ℕ} (h : okT T = true) : invT T = inv (sys T h) := by
  unfold invT inv
  rw [sumTo_eq]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [deg_eq h x]
  rfl

end

/-! ### All checks for one system -/

/-- The blocks of `q` are in the table `T`. -/
noncomputable def selfOK (T q : ℕ) : Bool :=
  allTo (len q) fun k => Nat.beq (look T (bx q k) (bY q k)) (Nat.succ (bz q k))

/-- All checks for system `i`. -/
noncomputable def repOK (t nb iv : BT) (l : List ℕ) (i : ℕ) : Bool :=
  (fun q => (fun T => cond (wf q) (cond (okT T) (cond (selfOK T q)
    (cond (allL l (entryOK t T q)) (cond (complete T l) (cond (Nat.beq (nbr i l) (nb.get i))
      (Nat.beq (invT T) (iv.get i)) false) false) false) false) false) false) (table q)) (t.get i)

/-- All checks for the systems `i, i + 1, …`. -/
noncomputable def repsOK (t nb iv : BT) (ls : List (List ℕ)) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun l _ ih i => cond (repOK t nb iv l i) (ih (Nat.succ i)) false) ls

theorem repsOK_sound {t nb iv : BT} {ls : List (List ℕ)} : ∀ {j : ℕ}, repsOK t nb iv ls j = true →
    ∀ i, j ≤ i → i < j + ls.length → ∃ l, repOK t nb iv l i = true := by
  induction ls with
  | nil => intro j _ i h1 h2; simp at h2; omega
  | cons w l ih =>
    intro j h i h1 h2
    replace h : cond (repOK t nb iv w j) (repsOK t nb iv l (j + 1)) false = true := h
    obtain ⟨ha, hb⟩ := cond_false_right h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact ⟨w, ha⟩
    · exact ih hb i h1 (by simp at h2; omega)

end STS15
