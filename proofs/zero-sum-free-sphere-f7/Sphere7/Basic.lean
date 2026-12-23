module

public import Mathlib

@[expose] public section

namespace Sphere7

/-- The unit sphere `x² + y² + z² = 1` in `F_7³`. -/
def Sphere : Finset (Fin 3 → ZMod 7) :=
  Finset.univ.filter fun v => v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1

/-- No nonempty subset of `A` has vector sum zero. -/
def ZeroSumFree (A : Finset (Fin 3 → ZMod 7)) : Prop :=
  ∀ B ⊆ A, B.Nonempty → ∑ v ∈ B, v ≠ 0

/-! ### The search program -/

/-- Evaluate `n` to a numeral before continuing (keeps kernel terms small). -/
def force {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n
def rot (l h k k' s : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land s l) k) (Nat.land (Nat.shiftRight s k') h)
structure P where
  a : Nat
  b : Nat
  c : Nat
def M7 : Nat := (2 ^ 343 - 1) / (2 ^ 7 - 1)
def M49 : Nat := (2 ^ 343 - 1) / (2 ^ 49 - 1)
def zl (c : Nat) : Nat := (2 ^ (7 - c) - 1) * M7
def zh (c : Nat) : Nat := (2 ^ c - 1) * M7
def yl (b : Nat) : Nat := (2 ^ (49 - 7 * b) - 1) * M49
def yh (b : Nat) : Nat := (2 ^ (7 * b) - 1) * M49
def xl (a : Nat) : Nat := 2 ^ (343 - 49 * a) - 1
def xh (a : Nat) : Nat := 2 ^ (49 * a) - 1
def trans (p : P) (s : Nat) : Nat :=
  force (rot (zl p.c) (zh p.c) p.c (7 - p.c) s) fun s =>
  force (rot (yl p.b) (yh p.b) (7 * p.b) (49 - 7 * p.b) s) fun s =>
  rot (xl p.a) (xh p.a) (49 * p.a) (343 - 49 * p.a) s
def neg (p : P) : P := ⟨(7 - p.a) % 7, (7 - p.b) % 7, (7 - p.c) % 7⟩
def bit (p : P) : Nat := 2 ^ (49 * p.a + 7 * p.b + p.c)
def free (s : Nat) (p : P) : Bool := Nat.beq (Nat.land s (bit p)) 0
noncomputable def cnt (L : List P) (s : Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0
    (fun p _ ih => bif free s p then ih + 1 else bif free s (neg p) then ih + 1 else ih) L
noncomputable def chk (L : List P) : Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Bool)
    (fun _ need => Nat.blt 0 need)
    (fun p L ih s need =>
      bif Nat.blt (cnt (p :: L) s) need then true else
      bif (bif free s (neg p) then force (Nat.lor s (trans p s)) fun s' => ih s' (need - 1) else true) then
        bif (bif free s p then force (Nat.lor s (trans (neg p) s)) fun s' => ih s' (need - 1) else true) then
          ih s need
        else false
      else false) L
def L0 : List P := [⟨0,0,1⟩,
  ⟨0,2,2⟩,
  ⟨0,2,5⟩,
  ⟨2,0,2⟩,
  ⟨2,0,5⟩,
  ⟨2,2,0⟩,
  ⟨2,3,3⟩,
  ⟨2,3,4⟩,
  ⟨2,4,3⟩,
  ⟨2,4,4⟩,
  ⟨2,5,0⟩,
  ⟨3,2,3⟩,
  ⟨3,2,4⟩,
  ⟨3,3,2⟩,
  ⟨3,3,5⟩,
  ⟨3,4,2⟩,
  ⟨3,4,5⟩,
  ⟨3,5,3⟩,
  ⟨3,5,4⟩]
def s0 : Nat := 72620543991349377

/-! ### Bit positions and translation -/

def idx (v : Fin 3 → ZMod 7) : Nat := 49 * (v 0).val + 7 * (v 1).val + (v 2).val

def P.vec (p : P) : Fin 3 → ZMod 7 := ![(p.a : ZMod 7), (p.b : ZMod 7), (p.c : ZMod 7)]

def P.Ok (p : P) : Prop := p.a < 7 ∧ p.b < 7 ∧ p.c < 7

theorem force_eq {α : Type} (n : Nat) (f : Nat → α) : force n f = f n := by
  cases n <;> rfl

theorem rot_testBit (l h k k' s i : Nat) :
    (rot l h k k' s).testBit i =
      ((decide (k ≤ i) && ((s.testBit (i - k)) && (l.testBit (i - k)))) ||
        (s.testBit (k' + i) && h.testBit i)) := by
  have : rot l h k k' s = ((s &&& l) <<< k) ||| ((s >>> k') &&& h) := rfl
  rw [this]
  simp [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]

theorem zl_bit : ∀ c < 7, ∀ j < 343, (zl c).testBit j = decide (j % 7 < 7 - c) := by decide +kernel
theorem zh_bit : ∀ c < 7, ∀ j < 343, (zh c).testBit j = decide (j % 7 < c) := by decide +kernel
theorem yl_bit : ∀ c < 7, ∀ j < 343, (yl c).testBit j = decide (j % 49 < 49 - 7 * c) := by
  decide +kernel
theorem yh_bit : ∀ c < 7, ∀ j < 343, (yh c).testBit j = decide (j % 49 < 7 * c) := by
  decide +kernel
theorem xl_bit : ∀ c < 7, ∀ j < 343, (xl c).testBit j = decide (j < 343 - 49 * c) := by
  decide +kernel
theorem xh_bit : ∀ c < 7, ∀ j < 343, (xh c).testBit j = decide (j < 49 * c) := by decide +kernel

theorem rotz (s c x y z : Nat) (hc : c < 7) (hx : x < 7) (hy : y < 7) (hz : z < 7) :
    (rot (zl c) (zh c) c (7 - c) s).testBit (49 * x + 7 * y + z) =
      s.testBit (49 * x + 7 * y + (z + 7 - c) % 7) := by
  rw [rot_testBit, zh_bit c hc _ (by omega), zl_bit c hc _ (by omega)]
  have h1 : (49 * x + 7 * y + z) % 7 = z := by omega
  rw [h1]
  by_cases h : c ≤ z
  · have h2 : (49 * x + 7 * y + z - c) % 7 = z - c := by omega
    have h3 : (z + 7 - c) % 7 = z - c := by omega
    have h4 : 49 * x + 7 * y + z - c = 49 * x + 7 * y + (z - c) := by omega
    have h5 : z - c < 7 - c := by omega
    have h6 : ¬ z < c := by omega
    have h7 : c ≤ 49 * x + 7 * y + z := by omega
    rw [h2, h3, h4]
    simp [h5, h6, h7]
  · have h3 : (z + 7 - c) % 7 = z + 7 - c := by omega
    have h4 : 7 - c + (49 * x + 7 * y + z) = 49 * x + 7 * y + (z + 7 - c) := by omega
    have h6 : z < c := by omega
    rw [h3, h4]
    by_cases h7 : c ≤ 49 * x + 7 * y + z
    · have h2 : ¬ (49 * x + 7 * y + z - c) % 7 < 7 - c := by omega
      simp [h2, h6]
    · simp [h6, h7]

theorem roty (s c x y z : Nat) (hc : c < 7) (hx : x < 7) (hy : y < 7) (hz : z < 7) :
    (rot (yl c) (yh c) (7 * c) (49 - 7 * c) s).testBit (49 * x + 7 * y + z) =
      s.testBit (49 * x + 7 * ((y + 7 - c) % 7) + z) := by
  rw [rot_testBit, yh_bit c hc _ (by omega), yl_bit c hc _ (by omega)]
  have h1 : (49 * x + 7 * y + z) % 49 = 7 * y + z := by omega
  rw [h1]
  by_cases h : c ≤ y
  · have h3 : (y + 7 - c) % 7 = y - c := by omega
    have h4 : 49 * x + 7 * y + z - 7 * c = 49 * x + 7 * (y - c) + z := by omega
    have h5 : (49 * x + 7 * (y - c) + z) % 49 < 49 - 7 * c := by omega
    have h6 : ¬ 7 * y + z < 7 * c := by omega
    have h7 : 7 * c ≤ 49 * x + 7 * y + z := by omega
    rw [h3, h4]
    simp [h5, h6, h7]
  · have h3 : (y + 7 - c) % 7 = y + 7 - c := by omega
    have h4 : 49 - 7 * c + (49 * x + 7 * y + z) = 49 * x + 7 * (y + 7 - c) + z := by omega
    have h6 : 7 * y + z < 7 * c := by omega
    rw [h3, h4]
    by_cases h7 : 7 * c ≤ 49 * x + 7 * y + z
    · have h2 : ¬ (49 * x + 7 * y + z - 7 * c) % 49 < 49 - 7 * c := by omega
      simp [h2, h6]
    · simp [h6, h7]

theorem rotx (s c x y z : Nat) (hc : c < 7) (hx : x < 7) (hy : y < 7) (hz : z < 7) :
    (rot (xl c) (xh c) (49 * c) (343 - 49 * c) s).testBit (49 * x + 7 * y + z) =
      s.testBit (49 * ((x + 7 - c) % 7) + 7 * y + z) := by
  rw [rot_testBit, xh_bit c hc _ (by omega), xl_bit c hc _ (by omega)]
  by_cases h : c ≤ x
  · have h3 : (x + 7 - c) % 7 = x - c := by omega
    have h4 : 49 * x + 7 * y + z - 49 * c = 49 * (x - c) + 7 * y + z := by omega
    have h5 : 49 * (x - c) + 7 * y + z < 343 - 49 * c := by omega
    have h6 : ¬ 49 * x + 7 * y + z < 49 * c := by omega
    have h7 : 49 * c ≤ 49 * x + 7 * y + z := by omega
    rw [h3, h4]
    simp [h5, h6, h7]
  · have h3 : (x + 7 - c) % 7 = x + 7 - c := by omega
    have h4 : 343 - 49 * c + (49 * x + 7 * y + z) = 49 * (x + 7 - c) + 7 * y + z := by omega
    have h6 : 49 * x + 7 * y + z < 49 * c := by omega
    have h7 : ¬ 49 * c ≤ 49 * x + 7 * y + z := by omega
    rw [h3, h4]
    simp [h6, h7]

theorem val_sub : ∀ (x : ZMod 7) (c : Nat), c < 7 → (x - (c : ZMod 7)).val = (x.val + 7 - c) % 7 := by
  intro x c hc
  interval_cases c <;> revert x <;> decide

theorem trans_testBit (p : P) (hp : p.Ok) (s : Nat) (v : Fin 3 → ZMod 7) :
    (trans p s).testBit (idx v) = s.testBit (idx (v - p.vec)) := by
  obtain ⟨ha, hb, hc⟩ := hp
  have h0 := ZMod.val_lt (v 0)
  have h1 := ZMod.val_lt (v 1)
  have h2 := ZMod.val_lt (v 2)
  simp only [trans, force_eq, idx]
  rw [rotx _ _ _ _ _ ha h0 h1 h2, roty _ _ _ _ _ hb (Nat.mod_lt _ (by norm_num)) h1 h2,
    rotz _ _ _ _ _ hc (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) h2]
  simp [P.vec, val_sub, ha, hb, hc]

theorem neg_ok (p : P) : (neg p).Ok :=
  ⟨Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num)⟩

theorem neg_vec (p : P) (hp : p.Ok) : (neg p).vec = -p.vec := by
  obtain ⟨ha, hb, hc⟩ := hp
  have key : ∀ c < 7, (((7 - c) % 7 : Nat) : ZMod 7) = -(c : ZMod 7) := by decide
  ext i
  fin_cases i <;> simp [P.vec, neg, key _ ha, key _ hb, key _ hc, -Nat.cast_sub, -ZMod.natCast_mod]

theorem bit_eq (p : P) (hp : p.Ok) : bit p = 2 ^ idx p.vec := by
  obtain ⟨ha, hb, hc⟩ := hp
  simp [bit, idx, P.vec, ZMod.val_natCast, Nat.mod_eq_of_lt, ha, hb, hc]

theorem free_eq (s : Nat) (p : P) (hp : p.Ok) : free s p = !(s.testBit (idx p.vec)) := by
  have : free s p = Nat.beq (s &&& bit p) 0 := rfl
  rw [this, bit_eq p hp, Nat.and_two_pow]
  cases s.testBit (idx p.vec)
  · simp
  · simp only [Bool.toNat_true, one_mul, Bool.not_true]
    rw [← Bool.not_eq_true, Nat.beq_eq]
    positivity

theorem idx_zero : idx 0 = 0 := by simp [idx]

/-! ### Soundness of the search -/

/-- Adding any nonempty subset sum of `T` to a vector recorded in `s` never gives zero. -/
def RelFree (s : Nat) (T : Finset (Fin 3 → ZMod 7)) : Prop :=
  s.testBit 0 = true ∧ ∀ v, s.testBit (idx v) = true → ∀ U ⊆ T, U.Nonempty → v + ∑ u ∈ U, u ≠ 0

theorem RelFree.mono {s : Nat} {T T' : Finset (Fin 3 → ZMod 7)} (h : RelFree s T) (hT : T' ⊆ T) :
    RelFree s T' := ⟨h.1, fun v hv U hU hne => h.2 v hv U (hU.trans hT) hne⟩

theorem RelFree.neg_not {s : Nat} {T : Finset (Fin 3 → ZMod 7)} (h : RelFree s T) {x}
    (hx : x ∈ T) : -x ∉ T := by
  intro hn
  by_cases hxx : x = -x
  · have hx0 : x = 0 := by
      ext i
      have := congrFun hxx i
      have key : ∀ y : ZMod 7, y = -y → y = 0 := by decide
      exact key _ this
    refine h.2 0 (by rw [idx_zero]; exact h.1) {x} (by simpa using hx) (by simp) (by simp [hx0])
  · refine h.2 0 (by rw [idx_zero]; exact h.1) {x, -x} ?_ (by simp) ?_
    · intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    · rw [Finset.sum_pair hxx]; simp

theorem RelFree.not_bit {s : Nat} {T : Finset (Fin 3 → ZMod 7)} (h : RelFree s T) {x}
    (hx : x ∈ T) : s.testBit (idx (-x)) = false := by
  by_contra hc
  exact h.2 (-x) (by simpa using hc) {x} (by simpa using hx) (by simp) (by simp)

theorem RelFree.include {s : Nat} {T : Finset (Fin 3 → ZMod 7)} (h : RelFree s T) (p : P)
    (hp : p.Ok) (hx : p.vec ∈ T) : RelFree (Nat.lor s (trans p s)) (T.erase p.vec) := by
  have hor : Nat.lor s (trans p s) = s ||| trans p s := rfl
  rw [hor]
  refine ⟨by rw [Nat.testBit_or, h.1, Bool.true_or], fun v hv U hU hne => ?_⟩
  rw [Nat.testBit_or, Bool.or_eq_true] at hv
  rcases hv with hv | hv
  · exact h.2 v hv U (hU.trans (Finset.erase_subset _ _)) hne
  · rw [trans_testBit p hp] at hv
    have hpU : p.vec ∉ U := fun hm => by simpa using hU hm
    have := h.2 _ hv (insert p.vec U) ?_ (by simp)
    · rw [Finset.sum_insert hpU] at this
      intro h0
      apply this
      rw [← h0]; abel
    · intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hx
      · exact Finset.mem_of_mem_erase (hU hy)

/-- `T` lies in the union of the antipodal pairs `{p, -p}` for `p` in `L`. -/
def Covered (T : Finset (Fin 3 → ZMod 7)) (L : List P) : Prop :=
  ∀ v ∈ T, ∃ p ∈ L, v = p.vec ∨ v = -p.vec

theorem cnt_cons (p : P) (L : List P) (s : Nat) : cnt (p :: L) s =
    bif free s p then cnt L s + 1 else bif free s (neg p) then cnt L s + 1 else cnt L s := rfl

theorem card_le_cnt (s : Nat) (L : List P) (hL : ∀ p ∈ L, p.Ok) :
    ∀ T, RelFree s T → Covered T L → T.card ≤ cnt L s := by
  induction L with
  | nil =>
    intro T _ hc
    have : T = ∅ := Finset.eq_empty_of_forall_notMem fun v hv => by
      obtain ⟨p, hp, _⟩ := hc v hv; simp at hp
    simp [this]
  | cons p L ih =>
    intro T hT hc
    have hp : p.Ok := hL p (by simp)
    have hL' : ∀ q ∈ L, q.Ok := fun q hq => hL q (by simp [hq])
    rw [cnt_cons, free_eq s p hp, free_eq s _ (neg_ok p), neg_vec p hp]
    have hcov : Covered ((T.erase p.vec).erase (-p.vec)) L := by
      intro v hv
      simp only [Finset.mem_erase] at hv
      obtain ⟨q, hq, h⟩ := hc v hv.2.2
      rcases List.mem_cons.1 hq with rfl | hq
      · rcases h with h | h
        · exact absurd h hv.2.1
        · exact absurd h hv.1
      · exact ⟨q, hq, h⟩
    have hsub : (T.erase p.vec).erase (-p.vec) ⊆ T :=
      (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hle := ih hL' _ (hT.mono hsub) hcov
    by_cases h1 : p.vec ∈ T
    · have h2 := hT.neg_not h1
      have h3 := hT.not_bit h1
      have h4 : (T.erase p.vec).erase (-p.vec) = T.erase p.vec :=
        Finset.erase_eq_of_notMem fun h => h2 (Finset.mem_of_mem_erase h)
      rw [h4, Finset.card_erase_of_mem h1] at hle
      rw [h3]
      cases s.testBit (idx p.vec) <;> simp <;> omega
    · rw [Finset.erase_eq_of_notMem h1] at hle
      by_cases h2 : -p.vec ∈ T
      · have h3 := hT.not_bit h2
        rw [neg_neg] at h3
        rw [Finset.card_erase_of_mem h2] at hle
        rw [h3]
        simp; omega
      · rw [Finset.erase_eq_of_notMem h2] at hle
        cases s.testBit (idx p.vec) <;> cases s.testBit (idx (-p.vec)) <;> simp <;> omega

theorem chk_cons (p : P) (L : List P) (s need : Nat) : chk (p :: L) s need =
    (bif Nat.blt (cnt (p :: L) s) need then true else
      bif (bif free s (neg p) then force (Nat.lor s (trans p s)) fun s' => chk L s' (need - 1)
          else true) then
        bif (bif free s p then force (Nat.lor s (trans (neg p) s)) fun s' => chk L s' (need - 1)
            else true) then chk L s need
        else false
      else false) := rfl

/-- The search splits into three smaller ones, used to keep each kernel run small. -/
theorem chk_split (p : P) (L : List P) (s need : Nat)
    (h1 : chk L (Nat.lor s (trans p s)) (need - 1) = true)
    (h2 : chk L (Nat.lor s (trans (neg p) s)) (need - 1) = true)
    (h3 : chk L s need = true) : chk (p :: L) s need = true := by
  rw [chk_cons, force_eq, force_eq, h1, h2, h3]
  simp

theorem chk_sound (L : List P) (hL : ∀ p ∈ L, p.Ok) :
    ∀ s need T, RelFree s T → Covered T L → chk L s need = true → T.card < need := by
  induction L with
  | nil =>
    intro s need T _ hc h
    have : T = ∅ := Finset.eq_empty_of_forall_notMem fun v hv => by
      obtain ⟨p, hp, _⟩ := hc v hv; simp at hp
    have h' : Nat.blt 0 need = true := h
    rw [this]
    simpa [Nat.blt_eq] using h'
  | cons p L ih =>
    intro s need T hT hc h
    have hp : p.Ok := hL p (by simp)
    have hL' : ∀ q ∈ L, q.Ok := fun q hq => hL q (by simp [hq])
    rw [chk_cons] at h
    by_cases hb : Nat.blt (cnt (p :: L) s) need = true
    · exact lt_of_le_of_lt (card_le_cnt s _ hL T hT hc) (by simpa [Nat.blt_eq] using hb)
    · rw [Bool.not_eq_true] at hb
      simp only [hb, Bool.cond_false, force_eq, Bool.cond_eq_true_distrib, Bool.cond_false_right,
        Bool.and_eq_true] at h
      rw [free_eq s p hp, free_eq s _ (neg_ok p), neg_vec p hp] at h
      obtain ⟨hA, hB, hC⟩ := h
      by_cases h1 : p.vec ∈ T
      · have h2 := hT.neg_not h1
        rw [hT.not_bit h1] at hA
        have hcov : Covered (T.erase p.vec) L := by
          intro v hv
          simp only [Finset.mem_erase] at hv
          obtain ⟨q, hq, h⟩ := hc v hv.2
          rcases List.mem_cons.1 hq with rfl | hq
          · rcases h with h | h
            · exact absurd h hv.1
            · exact absurd (h ▸ hv.2) h2
          · exact ⟨q, hq, h⟩
        have := ih hL' _ _ _ (hT.include p hp h1) hcov (by simpa using hA)
        rw [Finset.card_erase_of_mem h1] at this
        omega
      · by_cases h2 : -p.vec ∈ T
        · have h3 := hT.not_bit h2
          rw [neg_neg] at h3
          rw [h3] at hB
          have hcov : Covered (T.erase (-p.vec)) L := by
            intro v hv
            simp only [Finset.mem_erase] at hv
            obtain ⟨q, hq, h⟩ := hc v hv.2
            rcases List.mem_cons.1 hq with rfl | hq
            · rcases h with h | h
              · exact absurd (h ▸ hv.2) h1
              · exact absurd h hv.1
            · exact ⟨q, hq, h⟩
          have h4 := hT.include (neg p) (neg_ok p) (by rw [neg_vec p hp]; exact h2)
          rw [neg_vec p hp] at h4
          have := ih hL' _ _ _ h4 hcov (by simpa using hB)
          rw [Finset.card_erase_of_mem h2] at this
          omega
        · refine ih hL' s need T hT ?_ hC
          intro v hv
          obtain ⟨q, hq, h⟩ := hc v hv
          rcases List.mem_cons.1 hq with rfl | hq
          · rcases h with h | h
            · exact absurd (h ▸ hv) h1
            · exact absurd (h ▸ hv) h2
          · exact ⟨q, hq, h⟩

end Sphere7
