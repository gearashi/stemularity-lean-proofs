module

public import Mathlib

@[expose] public section

/-!
# Difference multiplicities in `ZMod 100` : definitions, symmetries, packed numbers
-/

open Finset

namespace Z100

/-- `r A t` is the number of ordered pairs `(a, b)` in `A × A` with `a ≠ b` and `a - b = t`. -/
def r (A : Finset (ZMod 100)) (t : ZMod 100) : ℕ :=
  ((A ×ˢ A).filter fun p => p.1 ≠ p.2 ∧ p.1 - p.2 = t).card

/-- every nonzero residue is a difference at most twice -/
def Good (A : Finset (ZMod 100)) : Prop := ∀ t : ZMod 100, t ≠ 0 → r A t ≤ 2

/-! ### The search -/

/-- Depth first search. `opts` lists for each block the possible contributions `(p, q)`. A branch is cut
when `tst` fails; every branch that reaches the end must satisfy `leaf`. -/
noncomputable def go (tst : ℕ → ℕ → Bool) (leaf : ℕ → Bool) (opts : List (List (ℕ × ℕ))) : ℕ → ℕ → Bool :=
  @List.rec (List (ℕ × ℕ)) (fun _ => ℕ → ℕ → Bool) (fun P _ => leaf P)
   (fun o _ ih P Q => @List.rec (ℕ × ℕ) (fun _ => Bool) true
      (fun x _ acc => @Bool.rec (fun _ => Bool) false acc
         (@Bool.rec (fun _ => Bool) true (ih (Nat.add P x.1) (Nat.add Q x.2))
            (tst (Nat.add P x.1) (Nat.add Q x.2)))) o) opts

theorem go_nil (tst leaf P Q) : go tst leaf [] P Q = leaf P := rfl

theorem go_cons (tst leaf o os P Q) :
    go tst leaf (o :: os) P Q = true ↔
      ∀ x ∈ o, tst (P + x.1) (Q + x.2) = true → go tst leaf os (P + x.1) (Q + x.2) = true := by
  induction o with
  | nil => simp [go]
  | cons x o ih =>
    have h : go tst leaf ((x :: o) :: os) P Q =
      @Bool.rec (fun _ => Bool) false (go tst leaf (o :: os) P Q)
         (@Bool.rec (fun _ => Bool) true (go tst leaf os (P + x.1) (Q + x.2))
            (tst (P + x.1) (Q + x.2))) := rfl
    rw [h]
    simp only [List.mem_cons, forall_eq_or_imp]
    rw [← ih]
    cases tst (P + x.1) (Q + x.2) <;> cases go tst leaf os (P + x.1) (Q + x.2) <;> simp

/-- soundness of the search -/
theorem go_sound {ι : Type*} (tst : ℕ → ℕ → Bool) (leaf : ℕ → Bool) (o : ι → List (ℕ × ℕ)) (p q : ι → ℕ) :
    ∀ (idx : List ι) (P Q : ℕ), (∀ i ∈ idx, (p i, q i) ∈ o i) →
      (∀ l, l ≠ [] → l <+: idx → tst (P + (l.map p).sum) (Q + (l.map q).sum) = true) →
      go tst leaf (idx.map o) P Q = true → leaf (P + (idx.map p).sum) = true := by
  intro idx
  induction idx with
  | nil => intro P Q _ _ h; simpa [go_nil] using h
  | cons i idx ih =>
    intro P Q hm ht h
    rw [List.map_cons, go_cons] at h
    have h1 := h _ (hm i (by simp)) (by
      have := ht [i] (by simp) (by simp)
      simpa using this)
    have := ih (P + p i) (Q + q i) (fun j hj => hm j (by simp [hj])) (by
      intro l hl hp
      have := ht (i :: l) (by simp) (by simpa using hp)
      simpa [add_assoc] using this) h1
    simpa [add_assoc] using this

/-! ### Numbers whose digits count -/

theorem sum_digits_lt (b : ℕ) (g : ℕ → ℕ) : ∀ m, (∀ t < m, g t < b) →
    ∑ t ∈ range m, g t * b ^ t < b ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro h
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := ih fun t ht => h t (by omega)
    have h2 : g m + 1 ≤ b := h m (by omega)
    have h3 : (g m + 1) * b ^ m ≤ b * b ^ m := Nat.mul_le_mul_right _ h2
    nlinarith

theorem digit_eq (b : ℕ) (hb : 0 < b) (g : ℕ → ℕ) : ∀ m, (∀ t < m, g t < b) → ∀ i < m,
    (∑ t ∈ range m, g t * b ^ t) / b ^ i % b = g i := by
  intro m
  induction m with
  | zero => intro _ i hi; omega
  | succ m ih =>
    intro h i hi
    rw [Finset.sum_range_succ]
    have hlt := sum_digits_lt b g m fun t ht => h t (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | h1
    · have e : g m * b ^ m = b ^ i * (b * (g m * b ^ (m - i - 1))) := by
        have : b ^ m = b ^ i * (b * b ^ (m - i - 1)) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
        rw [this]; ring
      rw [e, Nat.add_mul_div_left _ _ (pow_pos hb i), Nat.add_mul_mod_self_left]
      exact ih (fun t ht => h t (by omega)) i h1
    · subst h1
      rw [Nat.add_mul_div_right _ _ (pow_pos hb i), Nat.div_eq_of_lt hlt, zero_add,
        Nat.mod_eq_of_lt (h i (by omega))]

theorem land_digits (w : ℕ) (g h : ℕ → ℕ) : ∀ m, (∀ t < m, g t < 2 ^ w) → (∀ t < m, h t < 2 ^ w) →
    (∀ t < m, g t &&& h t = 0) →
    (∑ t ∈ range m, g t * (2 ^ w) ^ t) &&& (∑ t ∈ range m, h t * (2 ^ w) ^ t) = 0 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro hg hh hz
    have h1 := sum_digits_lt (2 ^ w) g m fun t ht => hg t (by omega)
    have h2 := sum_digits_lt (2 ^ w) h m fun t ht => hh t (by omega)
    have h3 := ih (fun t ht => hg t (by omega)) (fun t ht => hh t (by omega)) (fun t ht => hz t (by omega))
    have h4 := hz m (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    rw [← pow_mul] at h1 h2 ⊢
    apply Nat.eq_of_testBit_eq
    intro j
    have h3' := congrArg (fun n => n.testBit j) h3
    have h4' := congrArg (fun n => n.testBit (j - w * m)) h4
    simp only [Nat.testBit_and, Nat.zero_testBit] at h3' h4' ⊢
    rw [add_comm, mul_comm (g m), add_comm (∑ t ∈ range m, h t * (2 ^ w) ^ t), mul_comm (h m),
      Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2]
    split_ifs
    · exact h3'
    · exact h4'

/-! ### Counting differences -/

/-- number of ordered pairs of `B` whose difference is `t` modulo `m` -/
def c (m : ℕ) (B : Finset (ZMod 100)) (t : ℕ) : ℕ :=
  ((B ×ˢ B).filter fun p => (p.1 - p.2).val % m = t).card

def pk (m b : ℕ) (B : Finset (ZMod 100)) : ℕ := ∑ a ∈ B, b ^ (a.val % m)
def qk (m b : ℕ) (B : Finset (ZMod 100)) : ℕ := ∑ a ∈ B, b ^ (m - a.val % m)

theorem Good.mono {A B : Finset (ZMod 100)} (h : Good A) (hB : B ⊆ A) : Good B := by
  intro t ht
  refine le_trans (Finset.card_le_card ?_) (h t ht)
  exact Finset.filter_subset_filter _ (Finset.product_subset_product hB hB)

theorem pow_modEq (b m e : ℕ) (hb : 0 < b) : b ^ e ≡ b ^ (e % m) [MOD b ^ m - 1] := by
  have h1 : b ^ m ≡ 1 [MOD b ^ m - 1] := by
    have : 1 ≤ b ^ m := Nat.one_le_pow _ _ hb
    exact ((Nat.modEq_iff_dvd' this).2 dvd_rfl).symm
  have h2 : b ^ e = (b ^ m) ^ (e / m) * b ^ (e % m) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [h2]
  simpa using (h1.pow (e / m)).mul_right (b ^ (e % m))

theorem sub_val_mod (m : ℕ) (hm : 0 < m) (hd : m ∣ 100) (x y : ZMod 100) :
    (x.val % m + (m - y.val % m)) % m = (x - y).val % m := by
  have hy : y.val < 100 := ZMod.val_lt y
  have e : (x - y).val = (x.val + (100 - y.val)) % 100 := by
    have : x - y = ((x.val + (100 - y.val) : ℕ) : ZMod 100) := by
      rw [Nat.cast_add, Nat.cast_sub hy.le, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have : ((100 : ℕ) : ZMod 100) = 0 := by decide
      rw [this]; ring
    rw [this, ZMod.val_natCast]
  rw [e, Nat.mod_mod_of_dvd _ hd]
  have hy' : y.val % m < m := Nat.mod_lt _ hm
  obtain ⟨k, hk⟩ := hd
  have h1 : m - y.val % m ≡ 100 - y.val [MOD m] := by
    apply Nat.ModEq.add_right_cancel' (y.val)
    have h2 : 100 - y.val + y.val = 100 := by omega
    rw [h2]
    have h3 : m - y.val % m + y.val ≡ m - y.val % m + y.val % m [MOD m] :=
      Nat.ModEq.add_left _ (Nat.mod_modEq _ _).symm
    have h4 : m - y.val % m + y.val % m = m := by omega
    rw [h4] at h3
    refine h3.trans ?_
    rw [hk]
    simp [Nat.ModEq]
  exact (Nat.ModEq.add (Nat.mod_modEq _ _) h1)

theorem pk_mul_qk (m b : ℕ) (hm : 0 < m) (hb : 0 < b) (hd : m ∣ 100) (B : Finset (ZMod 100)) :
    pk m b B * qk m b B ≡ ∑ t ∈ range m, c m B t * b ^ t [MOD b ^ m - 1] := by
  have e1 : pk m b B * qk m b B = ∑ p ∈ B ×ˢ B, b ^ (p.1.val % m + (m - p.2.val % m)) := by
    unfold pk qk
    rw [Finset.sum_mul_sum, Finset.sum_product]
    simp only [pow_add]
  have e2 : ∑ t ∈ range m, c m B t * b ^ t = ∑ p ∈ B ×ˢ B, b ^ ((p.1 - p.2).val % m) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ZMod 100 × ZMod 100 => (p.1 - p.2).val % m)
      (t := range m) (fun p _ => Finset.mem_range.2 (Nat.mod_lt _ hm))]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.sum_congr rfl (g := fun _ => b ^ t)]
    · rw [Finset.sum_const, smul_eq_mul]; rfl
    · intro p hp
      rw [(Finset.mem_filter.1 hp).2]
  rw [e1, e2]
  apply Nat.ModEq.sum
  intro p _
  have := pow_modEq b m (p.1.val % m + (m - p.2.val % m)) hb
  rwa [sub_val_mod m hm hd] at this

theorem diff_eq_r (B : Finset (ZMod 100)) (u : ZMod 100) (hu : u ≠ 0) :
    ((B ×ˢ B).filter fun p => p.1 - p.2 = u).card = r B u := by
  unfold r
  congr 1
  apply Finset.filter_congr
  intro p _
  constructor
  · intro h
    refine ⟨?_, h⟩
    intro e
    apply hu
    rw [← h, e, sub_self]
  · exact fun h => h.2

theorem diff_zero (B : Finset (ZMod 100)) :
    ((B ×ˢ B).filter fun p => p.1 - p.2 = 0).card = B.card := by
  have : ((B ×ˢ B).filter fun p => p.1 - p.2 = 0) = B.diag := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_product, mem_diag, sub_eq_zero]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; subst h3; exact ⟨⟨h1, h1⟩, rfl⟩
  rw [this, Finset.diag_card]

theorem c_eq_sum (m : ℕ) (B : Finset (ZMod 100)) (t : ℕ) :
    c m B t = ∑ u ∈ (univ : Finset (ZMod 100)).filter (fun u => u.val % m = t),
      ((B ×ˢ B).filter fun p => p.1 - p.2 = u).card := by
  unfold c
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : ZMod 100 × ZMod 100 => p.1 - p.2)
    (t := (univ : Finset (ZMod 100)).filter (fun u => u.val % m = t))]
  · apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro p _
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rw [h]; exact (Finset.mem_filter.1 hu).2
  · intro p hp
    simp only [coe_filter, Set.mem_ofPred_eq] at hp ⊢
    exact ⟨Finset.mem_univ _, hp.2⟩

theorem c_le (m k : ℕ) (hk : ∀ t < m, ((univ : Finset (ZMod 100)).filter (fun u => u.val % m = t)).card = k)
    (B : Finset (ZMod 100)) (hB : Good B) (t : ℕ) (ht : t < m) (h0 : t ≠ 0) : c m B t ≤ k * 2 := by
  rw [c_eq_sum, ← hk t ht]
  apply Finset.sum_le_card_nsmul
  intro u hu
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
    exact h0 hu.symm
  rw [diff_eq_r B u hu0]
  exact hB u hu0

theorem c_zero_le (m k : ℕ) (hm : 0 < m)
    (hk : ∀ t < m, ((univ : Finset (ZMod 100)).filter (fun u => u.val % m = t)).card = k)
    (B : Finset (ZMod 100)) (hB : Good B) : c m B 0 ≤ B.card + (k - 1) * 2 := by
  have h0 : (0 : ZMod 100) ∈ (univ : Finset (ZMod 100)).filter (fun u => u.val % m = 0) := by simp
  rw [c_eq_sum, ← Finset.add_sum_erase _ _ h0, diff_zero, ← hk 0 hm, ← Finset.card_erase_of_mem h0]
  apply Nat.add_le_add_left
  apply Finset.sum_le_card_nsmul
  intro u hu
  have hu0 : u ≠ 0 := (Finset.mem_erase.1 hu).1
  rw [diff_eq_r B u hu0]
  exact hB u hu0

/-! ### The digit test -/

/-- `tst M C5 C8 T` tests that no digit of `T mod M` is too large -/
def dt (M C5 C8 T : ℕ) : Bool := Nat.beq (Nat.land (Nat.add (Nat.mod T M) C5) C8) 0

theorem dt_pass (w m : ℕ) (T M C5 C8 : ℕ) (d f h : ℕ → ℕ)
    (hM : M = (2 ^ w) ^ m - 1)
    (h5 : C5 = ∑ t ∈ range m, f t * (2 ^ w) ^ t) (h8 : C8 = ∑ t ∈ range m, h t * (2 ^ w) ^ t)
    (h5pos : 0 < C5)
    (hT : T ≡ ∑ t ∈ range m, d t * (2 ^ w) ^ t [MOD M])
    (h1 : ∀ t < m, d t + f t < 2 ^ w) (h2 : ∀ t < m, h t < 2 ^ w)
    (h3 : ∀ t < m, (d t + f t) &&& h t = 0) : dt M C5 C8 T = true := by
  have hs : (∑ t ∈ range m, d t * (2 ^ w) ^ t) + C5 = ∑ t ∈ range m, (d t + f t) * (2 ^ w) ^ t := by
    rw [h5, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  have hlt := sum_digits_lt (2 ^ w) (fun t => d t + f t) m h1
  rw [← hs] at hlt
  have hS : ∑ t ∈ range m, d t * (2 ^ w) ^ t < M := by omega
  have hT' : T % M = ∑ t ∈ range m, d t * (2 ^ w) ^ t := by
    have := hT
    unfold Nat.ModEq at this
    rw [this, Nat.mod_eq_of_lt hS]
  have key : (T % M + C5) &&& C8 = 0 := by
    rw [hT', hs, h8]
    exact land_digits w _ h m h1 h2 h3
  have key' : Nat.land (Nat.add (Nat.mod T M) C5) C8 = 0 := key
  unfold dt
  rw [key']
  rfl

/-! ### Affine images -/

def cnt (m : ℕ) (A : Finset (ZMod 100)) (i : ℕ) : ℕ := (A.filter fun a => a.val % m = i).card

/-- `{x | u x + v ∈ A}` -/
def tr (u v : ZMod 100) (A : Finset (ZMod 100)) : Finset (ZMod 100) := univ.filter fun x => u * x + v ∈ A

theorem mem_tr {u v : ZMod 100} {A : Finset (ZMod 100)} {x : ZMod 100} : x ∈ tr u v A ↔ u * x + v ∈ A := by
  simp [tr]

theorem tr_good (u w v : ZMod 100) (h : u * w = 1) {A : Finset (ZMod 100)} (hA : Good A) : Good (tr u v A) := by
  intro t ht
  have hut : u * t ≠ 0 := by
    intro e
    apply ht
    calc t = (u * w) * t := by rw [h, one_mul]
      _ = w * (u * t) := by ring
      _ = 0 := by rw [e, mul_zero]
  refine le_trans ?_ (hA (u * t) hut)
  unfold r
  apply Finset.card_le_card_of_injOn (fun p => (u * p.1 + v, u * p.2 + v))
  · rintro ⟨x, y⟩ hp
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq, mem_tr] at hp ⊢
    obtain ⟨⟨h1, h2⟩, _, h4⟩ := hp
    have e : u * x + v - (u * y + v) = u * t := by rw [← h4]; ring
    refine ⟨⟨h1, h2⟩, ?_, e⟩
    intro e'
    apply hut
    rw [← e, e', sub_self]
  · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ e
    simp only [Prod.mk.injEq] at e
    have inj : ∀ a b : ZMod 100, u * a + v = u * b + v → a = b := by
      intro a b hab
      have h1 : u * a = u * b := add_right_cancel hab
      calc a = (u * w) * a := by rw [h, one_mul]
        _ = w * (u * a) := by ring
        _ = w * (u * b) := by rw [h1]
        _ = (u * w) * b := by ring
        _ = b := by rw [h, one_mul]
    rw [inj _ _ e.1, inj _ _ e.2]

theorem tr_cnt (m : ℕ) [NeZero m] (hd : m ∣ 100) (u w v : ℕ) (h : (u * w) % 100 = 1) (A : Finset (ZMod 100))
    (i : ℕ) (hi : i < m) : cnt m (tr u v A) i = cnt m A ((u * i + v) % m) := by
  have huw : (u : ZMod 100) * w = 1 := by
    rw [← Nat.cast_mul]
    have : ((1 : ℕ) : ZMod 100) = 1 := by simp
    rw [← this, ZMod.natCast_eq_natCast_iff']
    rw [h]
  have key : ∀ (x : ZMod 100) (j : ℕ), x.val % m = j % m ↔ (ZMod.castHom hd (ZMod m)) x = (j : ZMod m) := by
    intro x j
    rw [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.natCast_eq_natCast_iff']
  have key2 : ∀ x : ZMod 100, x.val % m = i ↔ ((u : ZMod 100) * x + v).val % m = (u * i + v) % m := by
    intro x
    rw [key]
    have h1 : x.val % m = i ↔ x.val % m = i % m := by rw [Nat.mod_eq_of_lt hi]
    rw [h1, key]
    simp only [map_add, map_mul, map_natCast, Nat.cast_add, Nat.cast_mul]
    constructor
    · intro e; rw [e]
    · intro e
      have e1 := add_right_cancel e
      have h2 : (u : ZMod m) * w = 1 := by
        have := congrArg (ZMod.castHom hd (ZMod m)) huw
        simpa only [map_mul, map_natCast, map_one] using this
      calc (ZMod.castHom hd (ZMod m)) x = ((u : ZMod m) * w) * (ZMod.castHom hd (ZMod m)) x := by rw [h2, one_mul]
        _ = w * ((u : ZMod m) * (ZMod.castHom hd (ZMod m)) x) := by ring
        _ = w * ((u : ZMod m) * i) := by rw [e1]
        _ = ((u : ZMod m) * w) * i := by ring
        _ = i := by rw [h2, one_mul]
  unfold cnt
  apply Finset.card_nbij' (fun x => (u : ZMod 100) * x + v) (fun y => (w : ZMod 100) * (y - v))
  · intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq, mem_tr] at hx ⊢
    exact ⟨hx.1, (key2 x).1 hx.2⟩
  · intro y hy
    simp only [coe_filter, Set.mem_ofPred_eq, mem_tr] at hy ⊢
    have e : (u : ZMod 100) * (w * (y - v)) + v = y := by
      rw [← mul_assoc, huw]; ring
    rw [key2, e]
    exact hy
  · intro x _
    simp only [add_sub_cancel_right]
    rw [← mul_assoc, mul_comm (w : ZMod 100), huw, one_mul]
  · intro y _
    simp only
    rw [← mul_assoc, huw]; ring

theorem cnt_one (A : Finset (ZMod 100)) : cnt 1 A 0 = A.card := by
  unfold cnt
  congr 1
  apply Finset.filter_true_of_mem
  intro a _
  exact Nat.mod_one _

theorem tr_card (u w v : ℕ) (h : (u * w) % 100 = 1) (A : Finset (ZMod 100)) : (tr u v A).card = A.card := by
  have := tr_cnt 1 (by simp) u w v h A 0 (by simp)
  rwa [Nat.mod_one, cnt_one, cnt_one] at this

theorem unit_cast (u w : ℕ) (h : (u * w) % 100 = 1) : (u : ZMod 100) * w = 1 := by
  rw [← Nat.cast_mul]
  have : ((1 : ℕ) : ZMod 100) = 1 := by simp
  rw [← this, ZMod.natCast_eq_natCast_iff', h]

/-! ### Splitting a sum into classes -/

theorem sum_blocks {ι : Type*} [DecidableEq ι] (A : Finset (ZMod 100)) (κ : ZMod 100 → ι) (F : ZMod 100 → ℕ) :
    ∀ l : List ι, l.Nodup →
      (l.map fun i => ∑ a ∈ A.filter (fun a => κ a = i), F a).sum = ∑ a ∈ A.filter (fun a => κ a ∈ l), F a := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons i l ih =>
    intro hn
    rw [List.nodup_cons] at hn
    rw [List.map_cons, List.sum_cons, ih hn.2, ← Finset.sum_union]
    · congr 1
      ext a
      simp only [mem_union, mem_filter, List.mem_cons]
      tauto
    · rw [Finset.disjoint_left]
      intro a ha hb
      rw [mem_filter] at ha hb
      apply hn.1
      rw [← ha.2]; exact hb.2

end Z100
