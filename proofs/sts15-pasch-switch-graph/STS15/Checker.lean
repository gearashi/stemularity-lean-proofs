module

public import STS15.Basic

@[expose] public section

/-!
# The checker

Systems, partial systems, permutations and search steps are packed into natural numbers, so that
the Lean kernel can run the checks with its built-in arithmetic. This file defines the checks and
proves what a successful check means.

* A table `T` keeps `c + 1` in the 4-bit cell `(a, b)` when `{a, b, c}` is a block, and `0` when
  the pair is not covered yet.
* A block list `q` keeps its length in the lowest 6 bits and then 12 bits per block.
* A permutation `s` keeps the image of `i` in 4-bit cell `i`.
-/

namespace STS15

/-! ### Loops -/

/-- `f k` for all `k < n`. -/
noncomputable def allTo (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec true (fun k ih => cond (f k) ih false) n

theorem allTo_iff {n : ℕ} {f : ℕ → Bool} : allTo n f = true ↔ ∀ k < n, f k = true := by
  induction n with
  | zero => simp [allTo]
  | succ n ih =>
    have : allTo (n + 1) f = cond (f n) (allTo n f) false := rfl
    rw [this]
    constructor
    · intro h k hk
      cases hf : f n with
      | false => simp [hf] at h
      | true =>
        rw [hf] at h
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h' | rfl
        · exact ih.mp h k h'
        · exact hf
    · intro h
      rw [h n (Nat.lt_succ_self n)]
      exact ih.mpr fun k hk => h k (Nat.lt_succ_of_lt hk)

/-! ### Tables -/

/-- Cell `(a, b)` of a table. -/
def look (T a b : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight T (Nat.add (Nat.mul 64 a) (Nat.mul 4 b))) 15

/-- The table with the single entry `v` in cell `(a, b)`. -/
def cell (v a b : ℕ) : ℕ := Nat.shiftLeft v (Nat.add (Nat.mul 64 a) (Nat.mul 4 b))

/-- The table of one block. -/
def blk (a b c : ℕ) : ℕ :=
  Nat.lor (Nat.lor (Nat.lor (cell (Nat.succ c) a b) (cell (Nat.succ c) b a))
    (Nat.lor (cell (Nat.succ b) a c) (cell (Nat.succ b) c a)))
    (Nat.lor (cell (Nat.succ a) b c) (cell (Nat.succ a) c b))

theorem look_eq (T a b : ℕ) : look T a b = (T >>> (64 * a + 4 * b)) &&& 15 := rfl

theorem look_lor (T U a b : ℕ) : look (Nat.lor T U) a b = look T a b ||| look U a b := by
  change ((T ||| U) >>> (64 * a + 4 * b)) &&& 15 = _
  rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]
  rfl

theorem look_zero (a b : ℕ) : look 0 a b = 0 := by
  rw [look_eq]; simp

theorem look_cell {v a b x y : ℕ} (hv : v < 16) (hb : b < 16) (hy : y < 16) :
    look (cell v a b) x y = if x = a ∧ y = b then v else 0 := by
  change ((v <<< (64 * a + 4 * b)) >>> (64 * x + 4 * y)) &&& 15 = _
  apply Nat.eq_of_testBit_eq
  intro i
  have h15 : (15 : ℕ) = 2 ^ 4 - 1 := rfl
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, h15,
    Nat.testBit_two_pow_sub_one]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    by_cases hi : i < 4
    · simp [hi]
    · have : v.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hv
        (by calc 16 = 2 ^ 4 := rfl
              _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [hi, this]
  · rw [Nat.zero_testBit]
    by_cases hi : i < 4
    · by_cases hge : 64 * x + 4 * y + i ≥ 64 * a + 4 * b
      · have h4 : 4 ≤ 64 * x + 4 * y + i - (64 * a + 4 * b) := by omega
        have : v.testBit (64 * x + 4 * y + i - (64 * a + 4 * b)) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hv
            (by calc 16 = 2 ^ 4 := rfl
                  _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h4))
        simp [this]
      · simp [hge]
    · simp [hi]

/-- `x, y, z` are points (numbers below 15) that form a block of `S`. -/
def TriN (S : STS) (x y z : ℕ) : Prop :=
  ∃ (hx : x < 15) (hy : y < 15) (hz : z < 15), Tri S ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩

theorem triN_val {S : STS} {x y z : Fin 15} : TriN S x y z ↔ Tri S x y z :=
  ⟨fun ⟨_, _, _, h⟩ => h, fun h => ⟨x.2, y.2, z.2, h⟩⟩

theorem TriN.swap {S : STS} {x y z : ℕ} (h : TriN S x y z) : TriN S y x z := by
  obtain ⟨hx, hy, hz, h⟩ := h; exact ⟨hy, hx, hz, h.swap⟩

theorem TriN.rot {S : STS} {x y z : ℕ} (h : TriN S x y z) : TriN S x z y := by
  obtain ⟨hx, hy, hz, h⟩ := h; exact ⟨hx, hz, hy, h.rot⟩

theorem TriN.unique {S : STS} {x y z w : ℕ} (h : TriN S x y z) (h' : TriN S x y w) : z = w := by
  obtain ⟨hx, hy, hz, h⟩ := h
  obtain ⟨_, _, hw, h'⟩ := h'
  exact congrArg Fin.val (Tri.unique h h')

/-- Every entry of the table `T` is right for the system `S`. -/
def Ext (S : STS) (T : ℕ) : Prop :=
  ∀ x y z, x < 15 → y < 15 → look T x y = z + 1 → TriN S x y z

theorem ext_zero (S : STS) : Ext S 0 := by
  intro x y z _ _ h; rw [look_zero] at h; omega

theorem Ext.lor {S : STS} {T U : ℕ} (hT : Ext S T) (hU : Ext S U) : Ext S (Nat.lor T U) := by
  intro x y z hx hy h
  rw [look_lor] at h
  rcases Nat.eq_zero_or_eq_succ_pred (look T x y) with h0 | h0
  · rw [h0, Nat.zero_or] at h; exact hU x y z hx hy h
  · rcases Nat.eq_zero_or_eq_succ_pred (look U x y) with h1 | h1
    · rw [h1, Nat.or_zero] at h; exact hT x y z hx hy h
    · have t0 := hT x y _ hx hy h0
      have t1 := hU x y _ hx hy h1
      have e := t0.unique t1
      rw [h0, h1, ← e, Nat.or_self] at h
      have : (look T x y).pred = z := Nat.succ.inj h
      rwa [this] at t0

theorem ext_cell {S : STS} {a b c : ℕ} (h : TriN S a b c) : Ext S (cell (Nat.succ c) a b) := by
  intro x y z hx hy h'
  obtain ⟨ha, hb, hc, -⟩ := id h
  rw [look_cell (by omega) (by omega) (by omega)] at h'
  split_ifs at h' with hh
  obtain ⟨rfl, rfl⟩ := hh
  have : c = z := Nat.succ.inj h'
  rwa [← this]

theorem ext_blk {S : STS} {a b c : ℕ} (h : TriN S a b c) : Ext S (blk a b c) :=
  (((ext_cell h).lor (ext_cell h.swap)).lor
    ((ext_cell h.rot).lor (ext_cell h.rot.swap))).lor
    ((ext_cell h.swap.rot).lor (ext_cell h.swap.rot.swap))

/-! ### Block lists -/

/-- Number of blocks of a block list. -/
def len (q : ℕ) : ℕ := Nat.land q 63
/-- First point of block `k`. -/
def bx (q k : ℕ) : ℕ := Nat.land (Nat.shiftRight q (Nat.add (Nat.mul 12 k) 6)) 15
/-- Second point of block `k`. -/
def bY (q k : ℕ) : ℕ := Nat.land (Nat.shiftRight q (Nat.add (Nat.mul 12 k) 10)) 15
/-- Third point of block `k`. -/
def bz (q k : ℕ) : ℕ := Nat.land (Nat.shiftRight q (Nat.add (Nat.mul 12 k) 14)) 15

/-- `S` contains all blocks of the list `q`. -/
def Has (S : STS) (q : ℕ) : Prop := ∀ k < len q, TriN S (bx q k) (bY q k) (bz q k)

/-- The table of a block list. -/
noncomputable def table (q : ℕ) : ℕ :=
  Nat.rec 0 (fun k ih => Nat.lor ih (blk (bx q k) (bY q k) (bz q k))) (len q)

theorem ext_table {S : STS} {q : ℕ} (h : Has S q) : Ext S (table q) := by
  unfold table
  have : ∀ n ≤ len q, Ext S (Nat.rec 0 (fun k ih => Nat.lor ih (blk (bx q k) (bY q k) (bz q k))) n) := by
    intro n
    induction n with
    | zero => intro _; exact ext_zero S
    | succ n ih => intro hn; exact (ih (by omega)).lor (ext_blk (h n (by omega)))
  exact this _ le_rfl

/-! ### Permutations -/

/-- Image of `i` under the packed permutation `s`. -/
def app (s i : ℕ) : ℕ := Nat.land (Nat.shiftRight s (Nat.mul 4 i)) 15

/-- `s` maps `0..14` into itself and `s'` is a left inverse. -/
noncomputable def permOK (s s' : ℕ) : Bool :=
  allTo 15 fun i => cond (Nat.blt (app s i) 15) (Nat.beq (app s' (app s i)) i) false

theorem exists_perm {s s' : ℕ} (h : permOK s s' = true) :
    ∃ σ : Equiv.Perm (Fin 15), ∀ i : Fin 15, (σ i : ℕ) = app s i := by
  have h1 : ∀ i < 15, app s i < 15 ∧ app s' (app s i) = i := by
    intro i hi
    have := allTo_iff.mp h i hi
    cases hb : Nat.blt (app s i) 15 with
    | false => simp [hb] at this
    | true =>
      rw [hb] at this
      exact ⟨by simpa [Nat.blt_eq] using hb, Nat.eq_of_beq_eq_true this⟩
  let f : Fin 15 → Fin 15 := fun i => ⟨app s i, (h1 i i.2).1⟩
  have hf : Function.Injective f := by
    intro i j hij
    have : app s i = app s j := congrArg Fin.val hij
    apply Fin.ext
    rw [← (h1 i i.2).2, this, (h1 j j.2).2]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun i => rfl⟩

/-- The image of every block of `q` under `s` is in the table `T`. -/
noncomputable def mapsTo (T q s : ℕ) : Bool :=
  allTo (len q) fun k =>
    Nat.beq (look T (app s (bx q k)) (app s (bY q k))) (Nat.succ (app s (bz q k)))

/-- All points of a block list are below 15. -/
noncomputable def wf (q : ℕ) : Bool :=
  allTo (len q) fun k =>
    cond (Nat.blt (bx q k) 15) (cond (Nat.blt (bY q k) 15) (Nat.blt (bz q k) 15) false) false

theorem wf_iff {q : ℕ} (h : wf q = true) : ∀ k < len q, bx q k < 15 ∧ bY q k < 15 ∧ bz q k < 15 := by
  intro k hk
  have := allTo_iff.mp h k hk
  cases h1 : Nat.blt (bx q k) 15 with
  | false => simp [h1] at this
  | true =>
    cases h2 : Nat.blt (bY q k) 15 with
    | false => simp [h1, h2] at this
    | true =>
      rw [h1, h2] at this
      exact ⟨by simpa [Nat.blt_eq] using h1, by simpa [Nat.blt_eq] using h2,
        by simpa [Nat.blt_eq] using this⟩

theorem has_of_mapsTo {S : STS} {T q s s' : ℕ} (hq : wf q = true) (hT : Ext S T)
    (hp : permOK s s' = true) (hm : mapsTo T q s = true) :
    ∃ σ : Equiv.Perm (Fin 15), Has (relabel S σ.symm) q := by
  obtain ⟨σ, hσ⟩ := exists_perm hp
  refine ⟨σ, fun k hk => ?_⟩
  obtain ⟨hx, hy, hz⟩ := wf_iff hq k hk
  have h1 := Nat.eq_of_beq_eq_true (allTo_iff.mp hm k hk)
  have ex := hσ ⟨_, hx⟩
  have ey := hσ ⟨_, hy⟩
  have ez := hσ ⟨_, hz⟩
  simp only at ex ey ez
  rw [← ex, ← ey, ← ez] at h1
  have h2 := triN_val.mp (hT _ _ _ (σ _).2 (σ _).2 h1)
  exact ⟨hx, hy, hz, tri_relabel_symm.mpr h2⟩

/-! ### The search steps -/

/-- Entry `v` is empty or equal to `w`. -/
def okE (v w : ℕ) : Bool := cond (Nat.beq v 0) true (Nat.beq v w)

/-- `c` may be the third point of the block through `a, b`. -/
def valid (T a b c : ℕ) : Bool :=
  cond (Nat.beq c a) false (cond (Nat.beq c b) false
    (cond (okE (look T a c) (Nat.succ b)) (okE (look T b c) (Nat.succ a)) false))

/-- Put the tables for all possible blocks through `a, b` with third point `< n` on the stack. -/
noncomputable def kids (T a b n : ℕ) : List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => List ℕ → List ℕ) (fun st => st)
    (fun c ih st => ih (cond (valid T a b c) (Nat.lor T (blk a b c) :: st) st)) n

/-- A binary tree of numbers, for quick access to numbered data. -/
inductive BT where
  | leaf (q : ℕ)
  | node (l r : BT)

/-- Entry `j` of a tree. -/
noncomputable def BT.get (t : BT) : ℕ → ℕ :=
  BT.rec (motive := fun _ => ℕ → ℕ) (fun q _ => q)
    (fun _ _ ihl ihr j => cond (Nat.beq (Nat.land j 1) 0) (ihl (Nat.shiftRight j 1))
      (ihr (Nat.shiftRight j 1))) t

/-- Run `n` packed search steps `s` on a stack of tables. A step either branches on the third
point of the block through two points, or maps an earlier block list into the current table. -/
noncomputable def run (t : BT) (j n : ℕ) : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → Bool)
    (fun _ st => List.rec true (fun _ _ _ => false) st)
    (fun _ ih s st => List.rec true (fun T st' _ =>
      cond (Nat.blt (Nat.land s 255) 240)
        (cond (Nat.blt (Nat.land (Nat.shiftRight s 4) 15) 15)
          (cond (Nat.blt (Nat.land s 15) 15)
            (cond (Nat.beq (Nat.land (Nat.shiftRight s 4) 15) (Nat.land s 15)) false
              (ih (Nat.shiftRight s 8)
                (kids T (Nat.land (Nat.shiftRight s 4) 15) (Nat.land s 15) 15 st')))
            false) false)
        (cond (Nat.blt (Nat.land (Nat.shiftRight s 8) 1023) j)
          (cond (permOK (Nat.land (Nat.shiftRight s 18) 1152921504606846975)
              (Nat.land (Nat.shiftRight s 78) 1152921504606846975))
            (cond (mapsTo T (t.get (Nat.land (Nat.shiftRight s 8) 1023))
                (Nat.land (Nat.shiftRight s 18) 1152921504606846975))
              (ih (Nat.shiftRight s 138) st') false) false) false)) st) n

/-- `S` is, up to relabelling, one of the first 80 entries. -/
def Classified (t : BT) (S : STS) : Prop :=
  ∃ k < 80, ∃ σ : Equiv.Perm (Fin 15), Has (relabel S σ) (t.get k)

/-- Every system containing block list `j` is classified. -/
def Good (t : BT) (j : ℕ) : Prop := ∀ S, Has S (t.get j) → Classified t S

theorem Classified.of_relabel {t : BT} {S : STS} {σ : Equiv.Perm (Fin 15)}
    (h : Classified t (relabel S σ)) : Classified t S := by
  obtain ⟨k, hk, τ, h⟩ := h
  refine ⟨k, hk, σ.trans τ, ?_⟩
  have : relabel (relabel S σ) τ = relabel S (σ.trans τ) := by
    apply STS.ext
    simp only [relabel_blocks]
    exact image_image' _ _ _
  rwa [this] at h

theorem okE_of {v w : ℕ} (h : v ≠ 0 → v = w) : okE v w = true := by
  unfold okE
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · rfl
  · rw [h (by omega)]
    cases Nat.beq w 0
    · simp
    · rfl

theorem valid_of {S : STS} {T a b c : ℕ} (hT : Ext S T) (h : TriN S a b c) :
    valid T a b c = true := by
  obtain ⟨ha, hb, hc, h'⟩ := id h
  have hn := h'.ne
  have h1 : Nat.beq c a = false := by
    rw [Bool.eq_false_iff]; intro e; have := Nat.eq_of_beq_eq_true e
    exact hn.2.1 (Fin.ext this.symm)
  have h2 : Nat.beq c b = false := by
    rw [Bool.eq_false_iff]; intro e; have := Nat.eq_of_beq_eq_true e
    exact hn.2.2 (Fin.ext this.symm)
  have h3 : okE (look T a c) (Nat.succ b) = true := okE_of fun h0 => by
    obtain ⟨z, hz⟩ := Nat.exists_eq_succ_of_ne_zero h0
    rw [hz, (hT a c z ha hc hz).unique h.rot]
  have h4 : okE (look T b c) (Nat.succ a) = true := okE_of fun h0 => by
    obtain ⟨z, hz⟩ := Nat.exists_eq_succ_of_ne_zero h0
    rw [hz, (hT b c z hb hc hz).unique h.swap.rot]
  simp only [valid, h1, h2, h3, h4, Bool.cond_true, Bool.cond_false]

theorem mem_kids {T a b n : ℕ} : ∀ {st : List ℕ} {U : ℕ},
    (U ∈ st ∨ ∃ c < n, valid T a b c = true ∧ U = Nat.lor T (blk a b c)) →
    U ∈ kids T a b n st := by
  induction n with
  | zero =>
    intro st U h
    rcases h with h | ⟨c, hc, _⟩
    · exact h
    · omega
  | succ n ih =>
    intro st U h
    change U ∈ kids T a b n (cond (valid T a b n) (Nat.lor T (blk a b n) :: st) st)
    apply ih
    rcases h with h | ⟨c, hc, hv, rfl⟩
    · left; cases valid T a b n
      · exact h
      · exact List.mem_cons_of_mem _ h
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hc with h' | rfl
      · exact Or.inr ⟨c, h', hv, rfl⟩
      · left; rw [hv]; exact List.mem_cons_self

theorem cond_false_right {p q : Bool} (h : cond p q false = true) : p = true ∧ q = true := by
  cases p <;> simp_all

theorem run_sound {t : BT} {j : ℕ} (hw : ∀ i < j, wf (t.get i) = true)
    (hG : ∀ i < j, Good t i) (n : ℕ) : ∀ (s : ℕ) (st : List ℕ), run t j n s st = true →
    ∀ T ∈ st, ∀ S, Ext S T → Classified t S := by
  induction n with
  | zero =>
    intro s st h T hT
    cases st with
    | nil => simp at hT
    | cons a l => exact absurd h (by change ¬ (false = true); simp)
  | succ n ih =>
    intro s st h T hT S hS
    cases st with
    | nil => simp at hT
    | cons U st' =>
      replace h : cond (Nat.blt (Nat.land s 255) 240)
        (cond (Nat.blt (Nat.land (Nat.shiftRight s 4) 15) 15)
          (cond (Nat.blt (Nat.land s 15) 15)
            (cond (Nat.beq (Nat.land (Nat.shiftRight s 4) 15) (Nat.land s 15)) false
              (run t j n (Nat.shiftRight s 8)
                (kids U (Nat.land (Nat.shiftRight s 4) 15) (Nat.land s 15) 15 st')))
            false) false)
        (cond (Nat.blt (Nat.land (Nat.shiftRight s 8) 1023) j)
          (cond (permOK (Nat.land (Nat.shiftRight s 18) 1152921504606846975)
              (Nat.land (Nat.shiftRight s 78) 1152921504606846975))
            (cond (mapsTo U (t.get (Nat.land (Nat.shiftRight s 8) 1023))
                (Nat.land (Nat.shiftRight s 18) 1152921504606846975))
              (run t j n (Nat.shiftRight s 138) st') false) false) false) = true := h
      generalize Nat.land (Nat.shiftRight s 4) 15 = a at h
      generalize Nat.land s 15 = b at h
      generalize Nat.land (Nat.shiftRight s 8) 1023 = i at h
      generalize Nat.land (Nat.shiftRight s 18) 1152921504606846975 = p at h
      generalize Nat.land (Nat.shiftRight s 78) 1152921504606846975 = p' at h
      cases hc : Nat.blt (Nat.land s 255) 240 with
      | true =>
        rw [hc, Bool.cond_true] at h
        obtain ⟨ha, h⟩ := cond_false_right h
        obtain ⟨hb, h⟩ := cond_false_right h
        rw [Nat.blt_eq] at ha hb
        cases hab : Nat.beq a b with
        | true => rw [hab] at h; simp at h
        | false =>
          rw [hab, Bool.cond_false] at h
          have hne : a ≠ b := by
            rintro rfl; rw [Nat.beq_refl] at hab; cases hab
          rcases List.mem_cons.mp hT with rfl | hT'
          · obtain ⟨c, hc⟩ := Tri.exists (S := S) (x := ⟨a, ha⟩) (y := ⟨b, hb⟩)
              (fun e => hne (congrArg Fin.val e))
            have hc' : TriN S a b c := ⟨ha, hb, c.2, hc⟩
            exact ih _ _ h _ (mem_kids (Or.inr ⟨c, c.2, valid_of hS hc', rfl⟩)) S
              (hS.lor (ext_blk hc'))
          · exact ih _ _ h _ (mem_kids (Or.inl hT')) S hS
      | false =>
        rw [hc, Bool.cond_false] at h
        obtain ⟨hi, h⟩ := cond_false_right h
        obtain ⟨hp, h⟩ := cond_false_right h
        obtain ⟨hm, h⟩ := cond_false_right h
        rw [Nat.blt_eq] at hi
        rcases List.mem_cons.mp hT with rfl | hT'
        · obtain ⟨σ, hσ⟩ := has_of_mapsTo (hw i hi) hS hp hm
          exact (hG i hi _ hσ).of_relabel
        · exact ih _ _ h _ hT' S hS

/-- One search certificate: the number of steps in the lowest 12 bits, then the steps. -/
noncomputable def step (t : BT) (j w : ℕ) : Bool :=
  run t j (Nat.land w 4095) (Nat.shiftRight w 12) [table (t.get j)]

theorem step_sound {t : BT} {j w : ℕ} (hw : ∀ i < j, wf (t.get i) = true)
    (hG : ∀ i < j, Good t i) (h : step t j w = true) : Good t j := by
  intro S hS
  exact run_sound hw hG _ _ _ h _ (List.mem_singleton.mpr rfl) S (ext_table hS)

/-- Certificates for `j, j + 1, …`. -/
noncomputable def steps (t : BT) (l : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun w _ ih j => cond (step t j w) (ih (Nat.succ j)) false) l

theorem steps_sound {t : BT} {l : List ℕ} : ∀ {j : ℕ}, steps t l j = true →
    ∀ i, j ≤ i → i < j + l.length → ∃ w, step t i w = true := by
  induction l with
  | nil => intro j _ i h1 h2; simp at h2; omega
  | cons w l ih =>
    intro j h i h1 h2
    replace h : cond (step t j w) (steps t l (j + 1)) false = true := h
    obtain ⟨ha, hb⟩ := cond_false_right h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact ⟨w, ha⟩
    · exact ih hb i h1 (by simp at h2; omega)

end STS15
