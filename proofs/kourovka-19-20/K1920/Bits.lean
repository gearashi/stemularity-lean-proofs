module

public import K1920.Rel

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Finset

namespace K1920

/-! ### The group `F₂ⁿ` as the numbers below `2ⁿ` with exclusive or -/

structure X (n : ℕ) : Type where
  val : ℕ
  lt : val < 2 ^ n
deriving DecidableEq

namespace X
variable {n : ℕ}

def equivFin (n : ℕ) : X n ≃ Fin (2 ^ n) where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (X n) := Fintype.ofEquiv _ (equivFin n).symm

@[ext] theorem ext {x y : X n} (h : x.1 = y.1) : x = y := by
  cases x; cases y; cases h; rfl

instance : Add (X n) := ⟨fun x y => ⟨x.1 ^^^ y.1, Nat.xor_lt_two_pow x.2 y.2⟩⟩
instance : Zero (X n) := ⟨⟨0, Nat.two_pow_pos n⟩⟩
instance : Neg (X n) := ⟨fun x => x⟩

theorem val_add (x y : X n) : (x + y).1 = x.1 ^^^ y.1 := rfl
theorem val_zero : (0 : X n).1 = 0 := rfl

instance : AddCommGroup (X n) where
  add_assoc x y z := ext (Nat.xor_assoc _ _ _)
  zero_add x := ext (Nat.zero_xor _)
  add_zero x := ext (Nat.xor_zero _)
  add_comm x y := ext (Nat.xor_comm _ _)
  neg_add_cancel x := ext (Nat.xor_self _)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module F (X n) := AddCommGroup.zmodModule fun x => by
  rw [two_nsmul]; exact ext (Nat.xor_self _)

theorem card (n : ℕ) : Fintype.card (X n) = 2 ^ n := by
  rw [Fintype.card_congr (equivFin n), Fintype.card_fin]

theorem finrank (n : ℕ) : Module.finrank F (X n) = n := by
  have h := Module.card_eq_pow_finrank (K := F) (V := X n)
  rw [card, ZMod.card] at h
  exact (Nat.pow_right_injective le_rfl h).symm
end X

/-! ### Sums over the binary digits of a number -/

/-- `Σ f a` over the positions `a` of the ones of `m`; the first argument is fuel. -/
def sumBits (n m : ℕ) (f : ℕ → ℕ) : ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ ih m => cond (Nat.beq m 0) 0
      (Nat.add (f (Nat.log2 m)) (ih (Nat.sub m (Nat.pow 2 (Nat.log2 m)))))) n m

theorem sumBits_zero (m : ℕ) (f : ℕ → ℕ) : sumBits 0 m f = 0 := rfl
theorem sumBits_succ (n m : ℕ) (f : ℕ → ℕ) : sumBits (n + 1) m f =
    if m = 0 then 0 else f (Nat.log2 m) + sumBits n (m - 2 ^ Nat.log2 m) f := by
  change cond (Nat.beq m 0) _ _ = _
  rw [Bool.cond_eq_ite]
  simp only [Nat.beq_eq]
  rfl

theorem sumBits_eq (n : ℕ) (f : ℕ → ℕ) : ∀ m < 2 ^ n,
    sumBits n m f = ∑ a ∈ range n with m.testBit a, f a := by
  induction n with
  | zero => intro m _; simp [sumBits_zero]
  | succ n ih =>
    intro m hm
    rw [sumBits_succ]
    split_ifs with h0
    · simp [h0]
    · have h1 : 2 ^ m.log2 ≤ m := Nat.log2_self_le h0
      have h2 : m < 2 ^ (m.log2 + 1) := Nat.lt_log2_self
      have h3 : m.log2 ≤ n := by
        have := (Nat.log2_lt h0).mpr hm
        omega
      have h4 : m - 2 ^ m.log2 < 2 ^ m.log2 := by rw [pow_succ] at h2; omega
      have h5 : m = 2 ^ m.log2 + (m - 2 ^ m.log2) := by omega
      rw [ih _ (lt_of_lt_of_le h4 (Nat.pow_le_pow_right two_pos h3))]
      have h6 : ({a ∈ range (n + 1) | m.testBit a = true} : Finset ℕ) =
          insert m.log2 {a ∈ range n | (m - 2 ^ m.log2).testBit a = true} := by
        ext a
        simp only [mem_filter, mem_range, mem_insert]
        rcases lt_trichotomy a m.log2 with h | h | h
        · rw [h5, Nat.testBit_two_pow_add_gt h]
          rw [← h5]
          constructor
          · rintro ⟨_, h'⟩; exact Or.inr ⟨by omega, h'⟩
          · rintro (h' | ⟨_, h'⟩)
            · omega
            · exact ⟨by omega, h'⟩
        · subst h
          simp only [true_or, iff_true]
          refine ⟨by omega, ?_⟩
          exact Nat.testBit_log2 h0
        · have e1 : m.testBit a = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 (Nat.pow_le_pow_right two_pos h))
          have e2 : (m - 2 ^ m.log2).testBit a = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le h4 (Nat.pow_le_pow_right two_pos h.le))
          simp [e1, e2]; omega
      rw [h6, sum_insert]
      simp only [mem_filter, not_and, Bool.not_eq_true]
      intro _
      exact Nat.testBit_lt_two_pow h4

/-- Sum over the marked elements of `F₂ⁿ`. -/
theorem sumBits_X {n : ℕ} (m : ℕ) (hm : m < 2 ^ 2 ^ n) (f : ℕ → ℕ) :
    sumBits (2 ^ n) m f = ∑ x : X n, if m.testBit x.1 then f x.1 else 0 := by
  rw [sumBits_eq _ _ _ hm, sum_filter, ← Fin.sum_univ_eq_sum_range
    (fun a => if m.testBit a = true then f a else 0)]
  exact (Fintype.sum_equiv (X.equivFin n) _ _ fun _ => rfl).symm

/-! ### Marking subspaces by numbers -/

def lo (j : ℕ) : ℕ :=
  Nat.shiftRight 0xffff00ff00ff0f0f0f0f3333333355555555 (Nat.mul 32 j) % 4294967296

/-- Exchange the blocks of `2^j` digits. -/
def swp (j m : ℕ) : ℕ :=
  Nat.lor (Nat.shiftLeft (Nat.land m (lo j)) (Nat.pow 2 j))
    (Nat.land (Nat.shiftRight m (Nat.pow 2 j)) (lo j))

theorem testBit_swp (m : ℕ) : ∀ j < 5, ∀ u < 32,
    (swp j m).testBit u = m.testBit (u ^^^ 2 ^ j) := by
  have key : ∀ j < 5, ∀ u < 32, (¬ 2 ^ j ≤ u ∨ ((u ^^^ 2 ^ j = u - 2 ^ j ∧
      (lo j).testBit (u - 2 ^ j) = true ∧ (lo j).testBit u = false) ∨
      (u ^^^ 2 ^ j = 2 ^ j + u ∧ (lo j).testBit u = true ∧
        (lo j).testBit (u - 2 ^ j) = false))) ∧ (2 ^ j ≤ u ∨
      (u ^^^ 2 ^ j = 2 ^ j + u ∧ (lo j).testBit u = true)) := by decide +kernel
  intro j hj u hu
  have h1 : swp j m = ((m &&& lo j) <<< (2 ^ j)) ||| ((m >>> (2 ^ j)) &&& lo j) := rfl
  rw [h1, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_and]
  obtain ⟨k1, k2⟩ := key j hj u hu
  by_cases h : 2 ^ j ≤ u
  · rcases k1.resolve_left (not_not_intro h) with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · simp [a, b, c, h]
    · simp [a, b, c, h]
  · obtain ⟨a, b⟩ := k2.resolve_left h
    simp [a, b, h]

/-- The marks of the translate by `v`. -/
def sh (m v : ℕ) : ℕ :=
  let f := fun j m => cond (Nat.testBit v j) (swp j m) m
  f 0 (f 1 (f 2 (f 3 (f 4 m))))

theorem testBit_sh (m : ℕ) : ∀ v < 32, ∀ u < 32, (sh m v).testBit u = m.testBit (u ^^^ v) := by
  intro v hv u hu
  have key : ∀ v < 32, ∀ u < 32,
      (let g := fun j u => if v.testBit j then u ^^^ 2 ^ j else u
       g 4 (g 3 (g 2 (g 1 (g 0 u)))) = u ^^^ v ∧ g 0 u < 32 ∧ g 1 (g 0 u) < 32 ∧
        g 2 (g 1 (g 0 u)) < 32 ∧ g 3 (g 2 (g 1 (g 0 u))) < 32) := by decide +kernel
  have st : ∀ j < 5, ∀ m u, u < 32 → (cond (Nat.testBit v j) (swp j m) m).testBit u =
      m.testBit (if v.testBit j then u ^^^ 2 ^ j else u) := by
    intro j hj m u hu
    cases h : v.testBit j
    · simp
    · simp [testBit_swp m j hj u hu]
  obtain ⟨k0, k1, k2, k3, k4⟩ := key v hv u hu
  simp only at k0 k1 k2 k3 k4
  unfold sh
  simp only
  rw [st 0 (by norm_num) _ _ hu, st 1 (by norm_num) _ _ k1, st 2 (by norm_num) _ _ k2,
    st 3 (by norm_num) _ _ k3, st 4 (by norm_num) _ _ k4, k0]

/-- `t` marks the elements of the subspace `S`. -/
def Rep {n : ℕ} (t : ℕ) (S : Submodule F (X n)) : Prop := ∀ z : X n, t.testBit z.1 = true ↔ z ∈ S

theorem rep_bot {n : ℕ} : Rep 1 (⊥ : Submodule F (X n)) := by
  intro z
  rw [Submodule.mem_bot]
  constructor
  · intro h
    apply X.ext
    by_contra h0
    rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow] at h
    simp at h
    exact h0 h.symm
  · rintro rfl; rw [X.val_zero]; rfl

def step (t g : ℕ) : ℕ := Nat.lor t (sh t g)

theorem Rep.step {n : ℕ} (hn : n ≤ 5) {t : ℕ} {S : Submodule F (X n)} (h : Rep t S) (g : X n) :
    Rep (step t g.1) (S ⊔ Submodule.span F {g}) := by
  have hb : ∀ x : X n, x.1 < 32 := fun x =>
    lt_of_lt_of_le x.2 (Nat.pow_le_pow_right (n := 2) two_pos hn)
  intro z
  have h1 : K1920.step t g.1 = t ||| sh t g.1 := rfl
  rw [h1, Nat.testBit_or, testBit_sh _ _ (hb g) _ (hb z), Bool.or_eq_true, h z,
    ← X.val_add, h (z + g), Submodule.mem_sup]
  constructor
  · rintro (h | h)
    · exact ⟨z, h, 0, Submodule.zero_mem _, add_zero _⟩
    · refine ⟨z + g, h, g, Submodule.mem_span_singleton_self g, ?_⟩
      rw [add_assoc, add_self', add_zero]
  · rintro ⟨y, hy, x, hx, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rcases f2 c with rfl | rfl
    · left; simpa using hy
    · right; rw [one_smul, add_assoc, add_self', add_zero]; exact hy

/-- Marks of the span of a list. -/
def spanMask (l : List ℕ) : ℕ := @List.rec ℕ (fun _ => ℕ) 1 (fun g _ t => step t g) l

theorem rep_span {n : ℕ} (hn : n ≤ 5) (l : List (X n)) :
    Rep (spanMask (l.map X.val)) (Submodule.span F {z | z ∈ l}) := by
  induction l with
  | nil =>
    have : {z : X n | z ∈ ([] : List (X n))} = ∅ := by ext; simp
    rw [this, Submodule.span_empty]
    exact rep_bot
  | cons g l ih =>
    have := ih.step hn g
    rw [← Submodule.span_union] at this
    have e : {z : X n | z ∈ g :: l} = {z | z ∈ l} ∪ {g} := by ext z; simp [or_comm]
    rw [e]
    exact this

theorem Rep.eq {n t t' : ℕ} {S : Submodule F (X n)} (h : Rep t S) (h' : Rep t' S)
    (ht : t < 2 ^ 2 ^ n) (ht' : t' < 2 ^ 2 ^ n) : t = t' := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 2 ^ n
  · have := (h ⟨i, hi⟩).trans (h' ⟨i, hi⟩).symm
    exact Bool.eq_iff_iff.mpr this
  · have e : 2 ^ 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right two_pos (not_lt.mp hi)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ht e), Nat.testBit_lt_two_pow (lt_of_lt_of_le ht' e)]

theorem Rep.card {n t : ℕ} {S : Submodule F (X n)} (h : Rep t S) (ht : t < 2 ^ 2 ^ n) :
    sumBits (2 ^ n) t (fun _ => 1) = 2 ^ Module.finrank F S := by
  classical
  rw [sumBits_X t ht, ← card_F2, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
  apply sum_congr rfl
  intro x _
  simp only [h x]

end K1920
