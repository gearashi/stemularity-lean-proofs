/-
Bit-parallel path search on seven vertices.

A graph on the vertices `0, …, 6` is coded by a number `m < 2^21`: the pair
`i < j` is an edge exactly when the binary digit number `j(j-1)/2 + i` of `m`
is `0`.  A set of vertices is coded by a number below `2^7`.  `tab A` is one
number with `2^21` binary digits; digit `m` of it is `1` exactly when graph `m`
has a Hamiltonian path whose two ends both lie in the set `A`.
-/
module

public import HamEight.Popcount
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Fin.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace HamEight

/-- `f n`, written so that the kernel evaluates `n` first. -/
def strict {α : Type} (f : ℕ → α) (n : ℕ) : α := Nat.rec (f 0) (fun k _ => f (k + 1)) n

theorem strict_eq {α : Type} (f : ℕ → α) (n : ℕ) : strict f n = f n := by cases n <;> rfl

/-- Position of the pair `{i, j}`: `j(j-1)/2 + i` for `i < j`. -/
def eidx (i j : ℕ) : ℕ :=
  cond (Nat.blt i j) (Nat.add (Nat.div (Nat.mul j (Nat.sub j 1)) 2) i)
    (Nat.add (Nat.div (Nat.mul i (Nat.sub i 1)) 2) j)

/-- Binary digit `w` of `S`. -/
def tb (S w : ℕ) : Bool := Nat.beq (Nat.mod (Nat.shiftRight S w) 2) 1

theorem tb_eq (S w : ℕ) : tb S w = S.testBit w := by
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
  rfl

/-- Bitwise "or" of `f a` over a list. -/
def orL (f : ℕ → ℕ) (l : List ℕ) : ℕ := List.rec 0 (fun a _ ih => Nat.lor (f a) ih) l

theorem testBit_orL (f : ℕ → ℕ) (l : List ℕ) (m : ℕ) :
    (orL f l).testBit m = true ↔ ∃ a ∈ l, (f a).testBit m = true := by
  induction l with
  | nil => simp [orL]
  | cons a l ih =>
    have : orL f (a :: l) = f a ||| orL f l := rfl
    simp [this, ih]

/-- Digit `m` of `go b A k last S` is `1` exactly when graph `m` has a path that starts at `last`,
continues through `k` different vertices of `S`, and ends in `A`. -/
def go (b A k : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun last _ => cond (tb A last) (Nat.sub (Nat.pow 2 (Nat.pow 2 b)) 1) 0)
    (fun _ ih last S => orL (fun w => cond (tb S w)
      (Nat.land (strict (M b) (eidx last w)) (strict (ih w) (Nat.xor S (Nat.shiftLeft 1 w)))) 0)
      [0, 1, 2, 3, 4, 5, 6]) k

/-- Digit `m` of `tab A` is `1` exactly when graph `m` has a Hamiltonian path with both ends
in `A`. -/
def tab (b A : ℕ) : ℕ :=
  orL (fun w => cond (tb A w) (strict (go b A 6 w) (Nat.xor 127 (Nat.shiftLeft 1 w))) 0)
    [0, 1, 2, 3, 4, 5, 6]

/-- Number of graphs on seven vertices with a Hamiltonian path with both ends in `A`. -/
def cnt (A : ℕ) : ℕ := pop 21 (tab 21 A)

/-- Adjacency in the graph with code `m`. -/
def Adj7 (m : ℕ) (i j : Fin 7) : Prop := i ≠ j ∧ m.testBit (eidx i j) = false

theorem eidx_lt : ∀ i j : Fin 7, i ≠ j → eidx i j < 21 := by decide

theorem mem_seven (w : ℕ) : w ∈ [0, 1, 2, 3, 4, 5, 6] ↔ w < 7 := by
  simp; omega

theorem testBit_remove (S : ℕ) (w x : ℕ) :
    (Nat.xor S (Nat.shiftLeft 1 w)).testBit x = (S.testBit x ^^ decide (w = x)) := by
  change (S ^^^ (1 <<< w)).testBit x = _
  rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem testBit_go (b A m : ℕ) (hb : 21 ≤ b) (hm : m < 2 ^ b) (k : ℕ) (last : Fin 7) (S : ℕ)
    (hS : S.testBit last = false) :
    (go b A k last S).testBit m = true ↔
      ∃ l : List (Fin 7), l.length = k ∧ (last :: l).IsChain (Adj7 m) ∧ l.Nodup ∧
        (∀ x ∈ l, S.testBit x = true) ∧
        A.testBit ((last :: l).getLast (List.cons_ne_nil _ _)) = true := by
  induction k generalizing last S with
  | zero =>
    have h0 : go b A 0 last S = cond (tb A last) (2 ^ 2 ^ b - 1) 0 := rfl
    rw [h0, tb_eq]
    constructor
    · intro h
      refine ⟨[], rfl, by simp, by simp, by simp, ?_⟩
      cases hA : A.testBit last
      · rw [hA] at h; simp at h
      · simpa using hA
    · rintro ⟨l, hl, -, -, -, hA⟩
      obtain rfl := List.length_eq_zero_iff.mp hl
      rw [List.getLast_singleton] at hA
      rw [hA, Bool.cond_true, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hm
  | succ k ih =>
    have h0 : go b A (k + 1) last S = orL (fun w => cond (tb S w)
      (Nat.land (strict (M b) (eidx last w))
        (strict (go b A k w) (Nat.xor S (Nat.shiftLeft 1 w)))) 0) [0, 1, 2, 3, 4, 5, 6] := rfl
    rw [h0, testBit_orL]
    have key : ∀ w : Fin 7, S.testBit w = true →
        ((Nat.land (strict (M b) (eidx last w))
          (strict (go b A k w) (Nat.xor S (Nat.shiftLeft 1 w)))).testBit m = true ↔
        Adj7 m last w ∧ ∃ l : List (Fin 7), l.length = k ∧ (w :: l).IsChain (Adj7 m) ∧ l.Nodup ∧
          (∀ x ∈ l, (Nat.xor S (Nat.shiftLeft 1 w)).testBit x = true) ∧
          A.testBit ((w :: l).getLast (List.cons_ne_nil _ _)) = true) := by
      intro w hw
      have hne : last ≠ w := by rintro rfl; rw [hS] at hw; cases hw
      rw [strict_eq, strict_eq]
      change (M b (eidx last w) &&& go b A k w _).testBit m = true ↔ _
      rw [Nat.testBit_and, Bool.and_eq_true, testBit_M ((eidx_lt _ _ hne).trans_le hb) m hm, ih]
      · simp [Adj7, hne]
      · rw [testBit_remove, hw]; simp
    constructor
    · rintro ⟨w, hw, h⟩
      rw [mem_seven] at hw
      rw [tb_eq] at h
      cases hSw : S.testBit w
      · rw [hSw] at h; simp at h
      · rw [hSw, Bool.cond_true] at h
        obtain ⟨h1, l, hl, hc, hn, hmem, hA⟩ := (key ⟨w, hw⟩ hSw).mp h
        have hmem' : ∀ x ∈ l, S.testBit x = true ∧ x ≠ ⟨w, hw⟩ := by
          intro x hx
          have := hmem x hx
          rw [testBit_remove] at this
          by_cases hxw : w = x
          · subst hxw; rw [hSw] at this; simp at this
          · refine ⟨by simpa [hxw] using this, ?_⟩
            rintro rfl; exact hxw rfl
        refine ⟨⟨w, hw⟩ :: l, by simp [hl], ?_, ?_, ?_, ?_⟩
        · exact List.isChain_cons_cons.mpr ⟨h1, hc⟩
        · exact List.nodup_cons.mpr ⟨fun hx => (hmem' _ hx).2 rfl, hn⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hSw
          · exact (hmem' x hx).1
        · rw [List.getLast_cons (List.cons_ne_nil _ _)]; exact hA
    · rintro ⟨l, hl, hc, hn, hmem, hA⟩
      obtain ⟨w, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
      have hSw := hmem w List.mem_cons_self
      refine ⟨w, (mem_seven _).mpr w.2, ?_⟩
      rw [tb_eq, hSw, Bool.cond_true, key w hSw]
      rw [List.isChain_cons_cons] at hc
      rw [List.nodup_cons] at hn
      refine ⟨hc.1, l, by simpa using hl, hc.2, hn.2, ?_, ?_⟩
      · intro x hx
        rw [testBit_remove, hmem x (List.mem_cons_of_mem _ hx)]
        have : (w : ℕ) ≠ x := fun h => hn.1 (Fin.ext h ▸ hx)
        simp [this]
      · rw [List.getLast_cons (List.cons_ne_nil _ _)] at hA; exact hA

theorem testBit_tab (b A m : ℕ) (hb : 21 ≤ b) (hm : m < 2 ^ b) :
    (tab b A).testBit m = true ↔
      ∃ (w : Fin 7) (l : List (Fin 7)), l.length = 6 ∧ (w :: l).IsChain (Adj7 m) ∧
        (w :: l).Nodup ∧ A.testBit w = true ∧
        A.testBit ((w :: l).getLast (List.cons_ne_nil _ _)) = true := by
  have h127 : ∀ w x : Fin 7,
      (Nat.xor 127 (Nat.shiftLeft 1 w)).testBit x = decide (w ≠ x) := by decide
  have hself : ∀ w : Fin 7, (Nat.xor 127 (Nat.shiftLeft 1 w)).testBit w = false := by decide
  rw [tab, testBit_orL]
  constructor
  · rintro ⟨w, hw, h⟩
    rw [mem_seven] at hw
    rw [tb_eq] at h
    cases hAw : A.testBit w
    · rw [hAw] at h; simp at h
    · rw [hAw, Bool.cond_true, strict_eq] at h
      obtain ⟨l, hl, hc, hn, hmem, hA⟩ := (testBit_go b A m hb hm 6 ⟨w, hw⟩ _ (hself ⟨w, hw⟩)).mp h
      refine ⟨⟨w, hw⟩, l, hl, hc, List.nodup_cons.mpr ⟨fun hx => ?_, hn⟩, hAw, hA⟩
      have := hmem _ hx
      rw [h127 ⟨w, hw⟩ ⟨w, hw⟩] at this
      simp at this
  · rintro ⟨w, l, hl, hc, hn, hAw, hA⟩
    refine ⟨w, (mem_seven _).mpr w.2, ?_⟩
    rw [List.nodup_cons] at hn
    rw [tb_eq, hAw, Bool.cond_true, strict_eq, testBit_go b A m hb hm 6 w _ (hself w)]
    refine ⟨l, hl, hc, hn.2, fun x hx => ?_, hA⟩
    rw [h127, decide_eq_true_eq]
    rintro rfl
    exact hn.1 hx

open Classical in
theorem pop_tab (b A : ℕ) (hb : 21 ≤ b) :
    pop b (tab b A) = ((Finset.range (2 ^ b)).filter fun m => ∃ (w : Fin 7) (l : List (Fin 7)),
      l.length = 6 ∧ (w :: l).IsChain (Adj7 m) ∧ (w :: l).Nodup ∧ A.testBit w = true ∧
        A.testBit ((w :: l).getLast (List.cons_ne_nil _ _)) = true).card := by
  rw [pop_eq]
  congr 1
  refine Finset.filter_congr fun m hm => ?_
  exact testBit_tab b A m hb (Finset.mem_range.mp hm)

open Classical in
theorem cnt_eq (A : ℕ) :
    cnt A = ((Finset.range (2 ^ 21)).filter fun m => ∃ (w : Fin 7) (l : List (Fin 7)),
      l.length = 6 ∧ (w :: l).IsChain (Adj7 m) ∧ (w :: l).Nodup ∧ A.testBit w = true ∧
        A.testBit ((w :: l).getLast (List.cons_ne_nil _ _)) = true).card :=
  pop_tab 21 A le_rfl

end HamEight
