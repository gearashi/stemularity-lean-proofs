/-
Kourovka Notebook, Problem 18.50 (S. Kohl), answered yes, with a FINITE group.

"Let n ∈ ℕ. Is it true that for every k ∈ {1, …, n!} there is some group G and pairwise
distinct elements g₁, …, gₙ ∈ G such that the set {g_σ(1) ⋯ g_σ(n) | σ ∈ Sₙ} of all products
of the gᵢ obtained by permuting the factors has cardinality k?"

This file is independent of the authors' Lean files (github.com/pitmonticone/Kourovka).
The group is the central extension of arXiv:2607.17477v2, Theorem 3.1, with the free abelian
factor ℤⁿ replaced by (ℤ/2k)ⁿ, so it is finite of order (2k)ⁿ·k. The proof uses only that every
residue occurs; it does not need the factorial digits to be unique.
-/
module

public import Mathlib

@[expose] public section

open Equiv Function

namespace P04

/-! ### Part 1: factorial digits by insertion -/

/-- `code l = ∑_a (number of smaller letters standing after a) · a!`. -/
def code : List ℕ → ℕ
  | [] => 0
  | a :: l => l.countP (· < a) * a.factorial + code l

/-- Inserting the new largest letter `n` with `l₂.length` letters after it adds exactly
`l₂.length · n!`; every other digit stays the same. -/
lemma code_insert (n : ℕ) (l₂ : List ℕ) (h₂ : ∀ x ∈ l₂, x < n) :
    ∀ l₁ : List ℕ, (∀ x ∈ l₁, x < n) →
      code (l₁ ++ n :: l₂) = code (l₁ ++ l₂) + l₂.length * n.factorial
  | [], _ => by
    have : l₂.countP (· < n) = l₂.length := List.countP_eq_length.2 (by simpa using h₂)
    simp [code, this, add_comm]
  | a :: l₁, h₁ => by
    have ha : ¬ n < a := not_lt.2 (h₁ a (by simp)).le
    have ih := code_insert n l₂ h₂ l₁ fun x hx => h₁ x (by simp [hx])
    simp only [List.cons_append, code, ih, List.countP_append, List.countP_cons]
    simp [ha, add_assoc]

/-- Every `r < n!` is the code of some ordering of `0, …, n-1`. -/
lemma code_surj : ∀ n r : ℕ, r < n.factorial → ∃ l : List ℕ, l.Perm (List.range n) ∧ code l = r
  | 0, r, hr => ⟨[], by simp, by simp at hr; simp [code, hr]⟩
  | n + 1, r, hr => by
    obtain ⟨l, hl, hc⟩ := code_surj n (r % n.factorial) (Nat.mod_lt _ n.factorial_pos)
    have hq : r / n.factorial ≤ n :=
      Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul (by rwa [Nat.factorial_succ, mul_comm] at hr))
    have hlen : l.length = n := by simpa using hl.length_eq
    have hlt : ∀ x ∈ l, x < n := fun x hx => List.mem_range.1 (hl.mem_iff.1 hx)
    set p := n - r / n.factorial with hp
    refine ⟨l.take p ++ n :: l.drop p, ?_, ?_⟩
    · rw [List.range_succ]
      refine List.perm_middle.trans ?_
      rw [List.take_append_drop]
      exact (hl.cons n).trans (List.perm_append_singleton n _).symm
    · rw [code_insert n _ (fun x hx => hlt x (List.mem_of_mem_drop hx)) _
        (fun x hx => hlt x (List.mem_of_mem_take hx)), List.take_append_drop, hc,
        List.length_drop, hlen, Nat.sub_sub_self hq, mul_comm]
      exact Nat.mod_add_div _ _

/-! ### Part 2: the central extension of a bilinear map -/

/-- Pairs `(a, c)` with `(a, c)(b, d) = (a + b, c + d + β a b)`. -/
@[ext] structure Ext {A C : Type} [AddCommGroup A] [AddCommGroup C] (β : A →+ A →+ C) where
  fst : A
  snd : C

variable {A C : Type} [AddCommGroup A] [AddCommGroup C] (β : A →+ A →+ C)

instance : Mul (Ext β) := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd + β x.fst y.fst⟩⟩
instance : One (Ext β) := ⟨⟨0, 0⟩⟩
instance : Inv (Ext β) := ⟨fun x => ⟨-x.fst, -x.snd + β x.fst x.fst⟩⟩

@[simp] lemma mul_fst (x y : Ext β) : (x * y).fst = x.fst + y.fst := rfl
@[simp] lemma mul_snd (x y : Ext β) : (x * y).snd = x.snd + y.snd + β x.fst y.fst := rfl
@[simp] lemma one_fst : (1 : Ext β).fst = 0 := rfl
@[simp] lemma one_snd : (1 : Ext β).snd = 0 := rfl
@[simp] lemma inv_fst (x : Ext β) : (x⁻¹).fst = -x.fst := rfl
@[simp] lemma inv_snd (x : Ext β) : (x⁻¹).snd = -x.snd + β x.fst x.fst := rfl

instance : Group (Ext β) :=
  Group.ofLeftAxioms
    (fun x y z => by ext <;> simp <;> abel)
    (fun x => by ext <;> simp)
    (fun x => by ext <;> simp)

/-- The pairs are just `A × C` as a set. -/
def extEquiv : Ext β ≃ A × C where
  toFun x := (x.fst, x.snd)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite A] [Finite C] : Finite (Ext β) := Finite.of_equiv _ (extEquiv β).symm

lemma prod_fst (l : List (Ext β)) : l.prod.fst = (l.map Ext.fst).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-! ### Part 3: the elements -/

section Elements
variable (n k : ℕ)

/-- Reduction `ℤ/2k → ℤ/k`. -/
def red : ZMod (2 * k) →+* ZMod k := ZMod.castHom (Dvd.intro_left 2 rfl) (ZMod k)

/-- `B(u, v) = ∑_{i < j} u_j v_i j!` in `ℤ/k` (letters `0, …, n-1`). -/
def B : (Fin n → ZMod (2 * k)) →+ (Fin n → ZMod (2 * k)) →+ ZMod k :=
  AddMonoidHom.mk' (fun u => AddMonoidHom.mk'
      (fun v => ∑ j, ∑ i, if i < j then red k (u j) * red k (v i) * (j.val.factorial : ZMod k) else 0)
      (fun v w => by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp [mul_add, add_mul]))
    (fun u v => by
      refine AddMonoidHom.ext fun w => ?_
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp [add_mul])

/-- The unit vector `e_j`. -/
def e (j : Fin n) : Fin n → ZMod (2 * k) := Pi.single j 1

/-- The element `g_j = (e_j, 0)`. -/
def g (j : Fin n) : Ext (B n k) := ⟨e n k j, 0⟩

lemma B_e (a b : Fin n) :
    B n k (e n k a) (e n k b) = if b < a then (a.val.factorial : ZMod k) else 0 := by
  simp only [B, e, AddMonoidHom.mk'_apply]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

lemma g_injective (hk : 1 ≤ k) : Injective (g n k) := by
  haveI : Fact (1 < 2 * k) := ⟨by omega⟩
  intro a b h
  have h1 : e n k a = e n k b := congrArg Ext.fst h
  by_contra hab
  have h2 := congrFun h1 a
  simp [e, Pi.single_eq_of_ne hab] at h2

/-- The central coordinate of a word in the `g_j` is the code of the word. -/
lemma prod_snd (l : List (Fin n)) :
    ((l.map (g n k)).prod).snd = (code (l.map Fin.val) : ZMod k) := by
  induction l with
  | nil => simp [code]
  | cons a l ih =>
    have h : ∀ m : List (Fin n), B n k (e n k a) ((m.map (g n k)).prod).fst
        = ((m.map Fin.val).countP (· < a.val) : ZMod k) * (a.val.factorial : ZMod k) := by
      intro m
      induction m with
      | nil => simp
      | cons b m ihm =>
        rw [List.map_cons, List.prod_cons, mul_fst, map_add, ihm]
        change B n k (e n k a) (e n k b) + _ = _
        rw [B_e, List.map_cons, List.countP_cons]
        by_cases hb : b < a
        · have : b.val < a.val := hb
          simp [hb, this]; ring
        · have : ¬ b.val < a.val := hb
          simp [hb, this]
    rw [List.map_cons, List.prod_cons, mul_snd, ih]
    change (0 : ZMod k) + _ + B n k (e n k a) _ = _
    rw [h, List.map_cons, code]
    push_cast
    ring

end Elements

/-! ### Part 4: the theorem -/

/-- An ordering of `0, …, n-1` written as a list comes from a permutation of `Fin n`. -/
lemma exists_perm {n : ℕ} {l : List ℕ} (hl : l.Perm (List.range n)) :
    ∃ σ : Perm (Fin n), (List.ofFn σ).map Fin.val = l := by
  have hlen : l.length = n := by simpa using hl.length_eq
  have hnd : l.Nodup := hl.nodup_iff.2 List.nodup_range
  let f : Fin n → Fin n := fun i =>
    ⟨l[i.val]'(by rw [hlen]; exact i.2), List.mem_range.1 (hl.mem_iff.1 (List.getElem_mem _))⟩
  have hf : Injective f := fun i j h => by
    have h' : l[i.val]'(by rw [hlen]; exact i.2) = l[j.val]'(by rw [hlen]; exact j.2) :=
      congrArg Fin.val h
    exact Fin.ext ((hnd.getElem_inj_iff).1 h')
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), ?_⟩
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    simp [f]

/-- **Kourovka 18.50 with a finite group.** For every `n` and every `k` with `1 ≤ k ≤ n!` there
are a finite group `G` and pairwise distinct `g₁, …, gₙ ∈ G` such that the set of all products
`g_σ(1) ⋯ g_σ(n)`, `σ ∈ Sₙ`, has exactly `k` elements. -/
theorem kourovka_18_50_finite (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n.factorial) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (g : Fin n → G), Injective g ∧
      Set.ncard {x : G | ∃ σ : Perm (Fin n), x = (List.ofFn fun i => g (σ i)).prod} = k := by
  haveI : NeZero k := ⟨by omega⟩
  haveI : NeZero (2 * k) := ⟨by omega⟩
  refine ⟨Ext (B n k), inferInstance, inferInstance, g n k, g_injective n k hk, ?_⟩
  have hmap : ∀ σ : Perm (Fin n),
      (List.ofFn fun i => g n k (σ i)) = (List.ofFn σ).map (g n k) := fun σ => by
    simp [List.map_ofFn, Function.comp_def]
  have hset : {x : Ext (B n k) | ∃ σ : Perm (Fin n), x = (List.ofFn fun i => g n k (σ i)).prod}
      = Set.range fun c : ZMod k => (⟨∑ j, e n k j, c⟩ : Ext (B n k)) := by
    ext x
    constructor
    · rintro ⟨σ, rfl⟩
      refine ⟨_, Ext.ext ?_ rfl⟩
      rw [prod_fst, List.map_ofFn, List.sum_ofFn]
      exact (Equiv.sum_comp σ (e n k)).symm
    · rintro ⟨c, rfl⟩
      obtain ⟨l, hl, hc⟩ := code_surj n c.val (lt_of_lt_of_le (ZMod.val_lt c) hkn)
      obtain ⟨σ, hσ⟩ := exists_perm hl
      refine ⟨σ, Ext.ext ?_ ?_⟩
      · rw [prod_fst, List.map_ofFn, List.sum_ofFn]
        exact (Equiv.sum_comp σ (e n k)).symm
      · rw [hmap, prod_snd, hσ, hc, ZMod.natCast_zmod_val]
  rw [hset, ← Set.image_univ, Set.ncard_image_of_injective _ (fun a b h => congrArg Ext.snd h),
    Set.ncard_univ, Nat.card_zmod]

/-- **Kourovka 18.50, the question exactly as asked** (no finiteness claim). -/
theorem kourovka_18_50 : ∀ n : ℕ, ∀ k ∈ Set.Icc 1 n.factorial,
    ∃ (G : Type) (_ : Group G) (g : Fin n → G), Injective g ∧
      Set.ncard {x : G | ∃ σ : Perm (Fin n), x = (List.ofFn fun i => g (σ i)).prod} = k := by
  rintro n k ⟨h1, h2⟩
  obtain ⟨G, hG, -, g, hg, hc⟩ := kourovka_18_50_finite n k h1 h2
  exact ⟨G, hG, g, hg, hc⟩

end P04

#print axioms P04.kourovka_18_50_finite
#print axioms P04.kourovka_18_50
