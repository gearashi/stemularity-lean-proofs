module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic
public import Conn6.Statement
public import Conn6.Checker

@[expose] public section

/-!
# Soundness of the table

If all entries of a table pass the checker, every entry gives the exact minimum number of
leaves for every state it describes.
-/

namespace Conn6

open Finset SimpleGraph

/-! ### The small loops of the checker -/

theorem sumTo_eq (n : ℕ) (f : ℕ → ℕ) : sumTo n f = ∑ x ∈ range n, f x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo, ih, sum_range_succ]

theorem allTo_iff {n : ℕ} {f : ℕ → Bool} : allTo n f = true ↔ ∀ x < n, f x = true := by
  induction n with
  | zero => simp [allTo]
  | succ n ih =>
    simp only [allTo, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h, h'⟩ x hx
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hx | rfl
      exacts [h' x hx, h]
    · exact fun h => ⟨h n n.lt_succ_self, fun x hx => h x (hx.trans n.lt_succ_self)⟩

theorem anyTo_iff {n : ℕ} {f : ℕ → Bool} : anyTo n f = true ↔ ∃ x < n, f x = true := by
  induction n with
  | zero => simp [anyTo]
  | succ n ih =>
    simp only [anyTo, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨x, hx, h⟩)
      exacts [⟨n, n.lt_succ_self, h⟩, ⟨x, hx.trans n.lt_succ_self, h⟩]
    · rintro ⟨x, hx, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hx | rfl
      exacts [Or.inr ⟨x, hx, h⟩, Or.inl h]

theorem nbeq {a b : ℕ} : Nat.beq a b = true ↔ a = b := by simp [Nat.beq_eq]

theorem nbeq_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false :=
  Bool.eq_false_iff.2 fun h' => h (nbeq.1 h')

theorem nblt {a b : ℕ} : Nat.blt a b = true ↔ a < b := by simp [Nat.blt]

/-! ### States -/

variable {V : Type} [Fintype V]

open Classical in
/-- Number of pairs with labels `x` and `y` that are not in `A`. -/
noncomputable def W (r : V → ℕ) (A : SimpleGraph V) (x y : ℕ) : ℕ :=
  ∑ a, ∑ b, if r a = x ∧ r b = y ∧ ¬ A.Adj a b then 1 else 0

/-- The entry `e` describes the state with present pairs `P` and absent pairs `A`,
where `r` gives the component labels. -/
structure Rep (P A : SimpleGraph V) (r : V → ℕ) (e : Ent) : Prop where
  lt : ∀ a, r a < e.k
  surj : ∀ z < e.k, ∃ a, r a = z
  wt : ∀ x < e.k, ∀ y < e.k, x ≠ y → W r A x y = wt e.w x y
  adj : ∀ a b, P.Adj a b → r a = r b
  reach : ∀ a b, r a = r b → P.Reachable a b
  disj : ∀ a b, P.Adj a b → ¬ A.Adj a b

/-- `t` answers correctly on all graphs that contain `P` and avoid `A`. -/
def Correct (t : DTree V) (P A : SimpleGraph V) : Prop :=
  ∀ G : SimpleGraph V, P ≤ G → (∀ a b, A.Adj a b → ¬ G.Adj a b) →
    (t.output G = true ↔ G.Connected)

theorem W_pos {r : V → ℕ} {A : SimpleGraph V} {x y : ℕ} :
    0 < W r A x y ↔ ∃ a b, r a = x ∧ r b = y ∧ ¬ A.Adj a b := by
  classical
  simp only [W, Nat.pos_iff_ne_zero, ne_eq, sum_eq_zero_iff, mem_univ, true_imp_iff, not_forall]
  constructor
  · rintro ⟨a, b, h⟩
    by_contra hc
    exact h (ite_eq_right fun h' => hc ⟨a, b, h'⟩)
  · rintro ⟨a, b, h⟩
    exact ⟨a, b, by rw [ite_eq_left h]; exact one_ne_zero⟩

theorem W_congr {r : V → ℕ} {A A' : SimpleGraph V} {x y : ℕ}
    (h : ∀ a b, (r a = x ∧ r b = y ∧ ¬ A'.Adj a b) ↔ (r a = x ∧ r b = y ∧ ¬ A.Adj a b)) :
    W r A' x y = W r A x y := by
  classical
  unfold W
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases hab : r a = x ∧ r b = y ∧ ¬ A.Adj a b
  · rw [ite_eq_left hab, ite_eq_left ((h a b).2 hab)]
  · rw [ite_eq_right hab, ite_eq_right (mt (h a b).1 hab)]

/-- Renaming labels adds up the numbers over the fibres. -/
theorem W_push {r : V → ℕ} {A : SimpleGraph V} {k : ℕ} (hr : ∀ a, r a < k) (ρ : ℕ → ℕ)
    (z₁ z₂ : ℕ) :
    W (fun a => ρ (r a)) A z₁ z₂ =
      ∑ x ∈ range k, if ρ x = z₁ then
        ∑ y ∈ range k, if ρ y = z₂ then W r A x y else 0 else 0 := by
  classical
  have h1 : ∀ x y : ℕ, (if ρ x = z₁ then if ρ y = z₂ then W r A x y else 0 else 0) =
      ∑ a, ∑ b, if (ρ x = z₁ ∧ ρ y = z₂) ∧ (r a = x ∧ r b = y ∧ ¬ A.Adj a b) then 1 else 0 := by
    intro x y
    by_cases hx : ρ x = z₁ <;> by_cases hy : ρ y = z₂ <;> simp [hx, hy, W]
  have h2 : (∑ x ∈ range k, if ρ x = z₁ then
        ∑ y ∈ range k, if ρ y = z₂ then W r A x y else 0 else 0) =
      ∑ x ∈ range k, ∑ y ∈ range k,
        (if ρ x = z₁ then if ρ y = z₂ then W r A x y else 0 else 0) := by
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  rw [h2]
  simp_rw [h1]
  have h3 : ∀ x : ℕ, (∑ y ∈ range k, ∑ a, ∑ b,
      if (ρ x = z₁ ∧ ρ y = z₂) ∧ (r a = x ∧ r b = y ∧ ¬ A.Adj a b) then 1 else 0) =
      ∑ a, ∑ b, ∑ y ∈ range k,
        if (ρ x = z₁ ∧ ρ y = z₂) ∧ (r a = x ∧ r b = y ∧ ¬ A.Adj a b) then 1 else 0 := by
    intro x
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_comm
  simp_rw [h3]
  rw [sum_comm]
  unfold W
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single (r a), sum_eq_single (r b)]
  · refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨h, h', h''⟩; exact ⟨⟨h, h'⟩, rfl, rfl, h''⟩
    · rintro ⟨⟨h, h'⟩, -, -, h''⟩; exact ⟨h, h', h''⟩
  · intro y _ hy
    exact ite_eq_right fun h => hy h.2.2.1.symm
  · intro h; exact absurd (mem_range.2 (hr b)) h
  · intro x _ hx
    exact sum_eq_zero fun y _ => ite_eq_right fun h => hx h.2.1.symm
  · intro h; exact absurd (mem_range.2 (hr a)) h

/-- Making the pair `uv` absent lowers one number by one. -/
theorem W_edge {r : V → ℕ} {A : SimpleGraph V} {u v : V} (huv : ¬ A.Adj u v)
    (hr : r u ≠ r v) {x y : ℕ} (hxy : x ≠ y) :
    W r A x y = W r (A ⊔ edge u v) x y + drop false (r u) (r v) x y := by
  classical
  have hne : u ≠ v := fun h => hr (by rw [h])
  have key : ∀ a b : V, (if r a = x ∧ r b = y ∧ ¬ A.Adj a b then 1 else 0) =
      (if r a = x ∧ r b = y ∧ ¬ (A ⊔ edge u v).Adj a b then 1 else 0) +
      ((if a = u then if b = v then (if r u = x ∧ r v = y then 1 else 0) else 0 else 0) +
       (if a = v then if b = u then (if r v = x ∧ r u = y then 1 else 0) else 0 else 0)) := by
    intro a b
    have hvu : ¬ A.Adj v u := fun h => huv h.symm
    simp only [sup_adj, edge_adj]
    by_cases h1 : a = u ∧ b = v
    · obtain ⟨rfl, rfl⟩ := h1
      simp [huv, hne]
    · by_cases h2 : a = v ∧ b = u
      · obtain ⟨rfl, rfl⟩ := h2
        simp [hvu, hne, hne.symm]
      · have e1 : (if a = u then if b = v then (if r u = x ∧ r v = y then 1 else 0) else 0
            else 0) = 0 := by
          split_ifs <;> simp_all
        have e2 : (if a = v then if b = u then (if r v = x ∧ r u = y then 1 else 0) else 0
            else 0) = 0 := by
          split_ifs <;> simp_all
        rw [e1, e2]
        simp [h1, h2]
  have hd : drop false (r u) (r v) x y =
      (if r u = x ∧ r v = y then 1 else 0) + (if r v = x ∧ r u = y then 1 else 0) := by
    by_cases h1 : r u = x ∧ r v = y
    · obtain ⟨rfl, rfl⟩ := h1
      simp [drop, hr.symm]
    · by_cases h2 : r v = x ∧ r u = y
      · obtain ⟨rfl, rfl⟩ := h2
        simp [drop, hr]
      · have h1' : ¬ (x = r u ∧ y = r v) := fun h => h1 ⟨h.1.symm, h.2.symm⟩
        have h2' : ¬ (x = r v ∧ y = r u) := fun h => h2 ⟨h.1.symm, h.2.symm⟩
        have : ((Nat.beq x (r u) && Nat.beq y (r v)) ||
            (Nat.beq x (r v) && Nat.beq y (r u))) = false := by
          rw [Bool.eq_false_iff]
          simpa [Nat.beq_eq] using ⟨fun a b => h1' ⟨a, b⟩, fun a b => h2' ⟨a, b⟩⟩
        simp [drop, h1, h2, this]
  unfold W
  simp_rw [key, sum_add_distrib]
  rw [hd]
  simp

/-! ### One query -/

section step

variable {P A : SimpleGraph V} {r : V → ℕ} {e e' : Ent} {ρ i j : ℕ} {pres : Bool}

theorem stepOK_iff (h : stepOK e e' ρ i j pres = true) :
    (∀ x < e.k, lab ρ x < e'.k) ∧ (∀ z < e'.k, ∃ x < e.k, lab ρ x = z) ∧
    (∀ y < e.k, ∀ x < y, lab ρ x = lab ρ y ↔ pres = true ∧ x = i ∧ y = j) ∧
    (∀ z₁ < e'.k, ∀ z₂ < e'.k, z₁ ≠ z₂ → wt e'.w z₁ z₂ =
      ∑ x ∈ range e.k, if lab ρ x = z₁ then
        ∑ y ∈ range e.k, if lab ρ y = z₂ then wt e.w x y - drop pres i j x y else 0 else 0) := by
  simp only [stepOK, Bool.and_eq_true, allTo_iff, anyTo_iff, nblt, Nat.beq_eq, Bool.or_eq_true,
    sumTo_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, fun y hy x hx => ?_, fun z₁ h₁ z₂ h₂ hz => ?_⟩
  · have := h3 y hy x hx
    rw [beq_iff_eq, Bool.eq_iff_iff] at this
    simpa [Nat.beq_eq] using this
  · rcases h4 z₁ h₁ z₂ h₂ with h | h
    · exact absurd h hz
    · rw [h]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : lab ρ x = z₁
      · rw [ite_eq_left hx, nbeq.2 hx, Bool.cond_true]
        refine sum_congr rfl fun y _ => ?_
        by_cases hy : lab ρ y = z₂
        · rw [ite_eq_left hy, nbeq.2 hy, Bool.cond_true]
        · rw [ite_eq_right hy, nbeq_ne hy, Bool.cond_false]
      · rw [ite_eq_right hx, nbeq_ne hx, Bool.cond_false]

theorem Rep.absent (h : Rep P A r e) (hs : stepOK e e' ρ i j false = true) {u v : V}
    (huv : ¬ A.Adj u v) (hu : r u = i) (hv : r v = j) (hij : i ≠ j) :
    Rep P (A ⊔ edge u v) (fun a => lab ρ (r a)) e' := by
  obtain ⟨h1, h2, h3, h4⟩ := stepOK_iff hs
  have inj : ∀ a b, lab ρ (r a) = lab ρ (r b) → r a = r b := by
    intro a b hab
    rcases lt_trichotomy (r a) (r b) with hl | hl | hl
    · exact absurd ((h3 _ (h.lt b) _ hl).1 hab).1 (by simp)
    · exact hl
    · exact absurd ((h3 _ (h.lt a) _ hl).1 hab.symm).1 (by simp)
  refine ⟨fun a => h1 _ (h.lt a), fun z hz => ?_, fun z₁ h₁ z₂ h₂ hz => ?_,
    fun a b hab => by rw [h.adj a b hab], fun a b hab => h.reach a b (inj a b hab),
    fun a b hab => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := h2 z hz
    obtain ⟨a, rfl⟩ := h.surj x hx
    exact ⟨a, rfl⟩
  · rw [W_push h.lt, h4 z₁ h₁ z₂ h₂ hz]
    refine sum_congr rfl fun x hx => ?_
    split_ifs with hxz
    · refine sum_congr rfl fun y hy => ?_
      split_ifs with hyz
      · have hxy : x ≠ y := by
          rintro rfl; exact hz (hxz.symm.trans hyz)
        rw [← h.wt x (mem_range.1 hx) y (mem_range.1 hy) hxy,
          W_edge huv (by rw [hu, hv]; exact hij) hxy, hu, hv, Nat.add_sub_cancel]
      · rfl
    · rfl
  · rw [sup_adj, not_or]
    refine ⟨h.disj a b hab, fun he => hij ?_⟩
    rcases ((edge_adj ..).1 he).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [← hu, ← hv, h.adj _ _ hab]
    · rw [← hu, ← hv, h.adj _ _ hab]

theorem Rep.present (h : Rep P A r e) (hs : stepOK e e' ρ i j true = true) {u v : V}
    (huv : ¬ A.Adj u v) (hu : r u = i) (hv : r v = j) (hij : i < j) :
    Rep (P ⊔ edge u v) A (fun a => lab ρ (r a)) e' := by
  obtain ⟨h1, h2, h3, h4⟩ := stepOK_iff hs
  have hj : j < e.k := hv ▸ h.lt v
  have hρ : lab ρ i = lab ρ j := (h3 j hj i hij).2 ⟨rfl, rfl, rfl⟩
  have hne : u ≠ v := by rintro rfl; exact hij.ne (hu.symm.trans hv)
  have huv' : (P ⊔ edge u v).Reachable u v :=
    Adj.reachable (sup_adj .. |>.2 (Or.inr ((edge_adj ..).2 ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)))
  have mono : ∀ a b, r a = r b → (P ⊔ edge u v).Reachable a b :=
    fun a b hab => (h.reach a b hab).mono le_sup_left
  have cross : ∀ a b, r a < r b → lab ρ (r a) = lab ρ (r b) →
      (P ⊔ edge u v).Reachable a b := by
    intro a b hl hab
    obtain ⟨-, ha, hb⟩ := (h3 _ (h.lt b) _ hl).1 hab
    exact ((mono a u (ha.trans hu.symm)).trans huv').trans (mono v b (hv.trans hb.symm))
  refine ⟨fun a => h1 _ (h.lt a), fun z hz => ?_, fun z₁ h₁ z₂ h₂ hz => ?_,
    fun a b hab => ?_, fun a b hab => ?_, fun a b hab => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := h2 z hz
    obtain ⟨a, rfl⟩ := h.surj x hx
    exact ⟨a, rfl⟩
  · rw [W_push h.lt, h4 z₁ h₁ z₂ h₂ hz]
    refine sum_congr rfl fun x hx => ?_
    split_ifs with hxz
    · refine sum_congr rfl fun y hy => ?_
      split_ifs with hyz
      · have hxy : x ≠ y := by
          rintro rfl; exact hz (hxz.symm.trans hyz)
        rw [← h.wt x (mem_range.1 hx) y (mem_range.1 hy) hxy]
        simp [drop]
      · rfl
    · rfl
  · rcases (sup_adj ..).1 hab with hab | hab
    · rw [h.adj a b hab]
    · rcases ((edge_adj ..).1 hab).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hu, hv, hρ]
      · rw [hu, hv, hρ]
  · rcases lt_trichotomy (r a) (r b) with hl | hl | hl
    · exact cross a b hl hab
    · exact mono a b hl
    · exact (cross b a hl hab.symm).symm
  · rcases (sup_adj ..).1 hab with hab | hab
    · exact h.disj a b hab
    · rcases ((edge_adj ..).1 hab).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv
      · exact fun h => huv h.symm

end step

/-! ### Correct trees and their subtrees -/

section correct

omit [Fintype V]

variable {P A : SimpleGraph V} {a b : V} {hab : a ≠ b} {t₀ t₁ : DTree V}

theorem output_absent {G : SimpleGraph V} (h : ¬ G.Adj a b) :
    (DTree.query a b hab t₀ t₁).output G = t₀.output G := by
  simp [DTree.output, h]

theorem output_present {G : SimpleGraph V} (h : G.Adj a b) :
    (DTree.query a b hab t₀ t₁).output G = t₁.output G := by
  simp [DTree.output, h]

theorem edge_le {G : SimpleGraph V} (hab : a ≠ b) (h : P ⊔ edge a b ≤ G) : G.Adj a b :=
  h ((sup_adj ..).2 (Or.inr ((edge_adj ..).2 ⟨Or.inl ⟨rfl, rfl⟩, hab⟩)))

theorem edge_not {G : SimpleGraph V} (hab : a ≠ b)
    (h : ∀ x y, (A ⊔ edge a b).Adj x y → ¬ G.Adj x y) : ¬ G.Adj a b :=
  h a b ((sup_adj ..).2 (Or.inr ((edge_adj ..).2 ⟨Or.inl ⟨rfl, rfl⟩, hab⟩)))

theorem Correct.absent (h : Correct (.query a b hab t₀ t₁) P A) :
    Correct t₀ P (A ⊔ edge a b) := by
  intro G hP hA
  rw [← output_absent (hab := hab) (t₁ := t₁) (edge_not hab hA)]
  exact h G hP fun x y hxy => hA x y ((sup_adj ..).2 (Or.inl hxy))

theorem Correct.present (h : Correct (.query a b hab t₀ t₁) P A) :
    Correct t₁ (P ⊔ edge a b) A := by
  intro G hP hA
  rw [← output_present (hab := hab) (t₀ := t₀) (edge_le hab hP)]
  exact h G (le_sup_left.trans hP) hA

theorem Correct.query (h₀ : Correct t₀ P (A ⊔ edge a b)) (h₁ : Correct t₁ (P ⊔ edge a b) A) :
    Correct (.query a b hab t₀ t₁) P A := by
  intro G hP hA
  by_cases hG : G.Adj a b
  · rw [output_present hG]
    refine h₁ G (sup_le hP ?_) hA
    intro x y hxy
    rcases ((edge_adj ..).1 hxy).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hG, hG.symm]
  · rw [output_absent hG]
    refine h₀ G hP fun x y hxy => ?_
    rcases (sup_adj ..).1 hxy with hxy | hxy
    · exact hA x y hxy
    · rcases ((edge_adj ..).1 hxy).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hG, fun h => hG h.symm]

end correct

omit [Fintype V] in
theorem DTree.one_le_leaves : ∀ t : DTree V, 1 ≤ t.leaves
  | .leaf _ => le_rfl
  | .query _ _ _ t₀ _ => (one_le_leaves t₀).trans (Nat.le_add_right _ _)

/-! ### Reading the checks of one entry -/

theorem finished_iff {e : Ent} (h : finished e = true) : e.v = 1 ∧ 0 < e.k ∧
    (e.k = 1 ∨ 0 < e.c ∧ e.c < e.k ∧ ∀ x < e.c, ∀ y < e.k, e.c ≤ y → wt e.w x y = 0) := by
  simp only [finished, Bool.and_eq_true, Bool.or_eq_true, allTo_iff, nblt, Nat.beq_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, h3.imp id ?_⟩
  rintro ⟨⟨hc, hc'⟩, h⟩
  exact ⟨hc, hc', fun x hx y hy hcy => (h x hx y hy).resolve_left (not_lt.2 hcy)⟩

variable {T : BT} {N : ℕ}

theorem unfinished_iff {e : Ent} (h : unfinished T N e = true) : 1 < e.k ∧
    (∀ y < e.k, y = 0 ∨ ∃ x < y, 0 < wt e.w x y) ∧
    (∀ j < e.k, ∀ i < j, 0 < wt e.w i j →
      ∃ q, kI q = i ∧ kJ q = j ∧ kidOK T N e q = true ∧ e.v ≤ kidSum T q) ∧
    (∃ q, kidOK T N e q = true ∧ kidSum T q = e.v) := by
  simp only [unfinished, Bool.and_eq_true, Bool.or_eq_true, allTo_iff, anyTo_iff, nblt,
    Nat.beq_eq, List.all_eq_true, List.any_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, fun j hj i hi hw => ?_, ?_⟩
  · obtain ⟨q, hq, hqi, hqj⟩ := (h3 j hj i hi).resolve_left hw.ne'
    exact ⟨q, hqi, hqj, h4 q hq⟩
  · cases hk : e.kids with
    | nil => simp [hk] at h5
    | cons q l =>
      rw [hk] at h5
      exact ⟨q, (h4 q (by simp [hk])).1, by simpa [Nat.beq_eq] using h5⟩

theorem kidOK_iff {e : Ent} {q : ℕ} (h : kidOK T N e q = true) :
    kI q < kJ q ∧ kJ q < e.k ∧ 0 < wt e.w (kI q) (kJ q) ∧ kE₀ q < N ∧ kE₁ q < N ∧
    stepOK e (T.get (kE₀ q)) (kρ₀ q) (kI q) (kJ q) false = true ∧
    stepOK e (T.get (kE₁ q)) (kρ₁ q) (kI q) (kJ q) true = true := by
  simp only [kidOK, Bool.and_eq_true, nblt] at h
  tauto

/-! ### Lower bound -/

theorem Rep.reach_eq {P A : SimpleGraph V} {r : V → ℕ} {e : Ent} (h : Rep P A r e) {a b : V}
    (hab : P.Reachable a b) : r a = r b := by
  obtain ⟨p⟩ := hab
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (h.adj _ _ hadj).trans ih

/-- In an unfinished state both answers are still possible. -/
theorem Rep.undecided {P A : SimpleGraph V} {r : V → ℕ} {e : Ent} (h : Rep P A r e)
    (hu : unfinished T N e = true) : ¬ P.Connected ∧ Aᶜ.Connected := by
  obtain ⟨hk, hconn, -, -⟩ := unfinished_iff hu
  obtain ⟨a₀, ha₀⟩ := h.surj 0 (by omega)
  obtain ⟨a₁, ha₁⟩ := h.surj 1 hk
  have hle : P ≤ Aᶜ := fun a b hab => (compl_adj ..).2 ⟨hab.ne, h.disj a b hab⟩
  refine ⟨fun hP => ?_, ?_⟩
  · have := h.reach_eq (hP.preconnected a₀ a₁)
    omega
  · have key : ∀ y a, r a = y → Aᶜ.Reachable a₀ a := by
      intro y
      induction y using Nat.strong_induction_on with
      | _ y ih =>
        intro a ha
        rcases hconn y (ha ▸ h.lt a) with rfl | ⟨x, hx, hw⟩
        · exact (h.reach a₀ a (ha₀.trans ha.symm)).mono hle
        · have hy : y < e.k := ha ▸ h.lt a
          rw [← h.wt x (hx.trans hy) y hy hx.ne] at hw
          obtain ⟨b, c, hb, hc, hbc⟩ := W_pos.1 hw
          have hne : b ≠ c := by rintro rfl; exact hx.ne (hb.symm.trans hc)
          exact ((ih x hx b hb).trans (Adj.reachable ((compl_adj ..).2 ⟨hne, hbc⟩))).trans
            ((h.reach c a (hc.trans ha.symm)).mono hle)
    have : Nonempty V := ⟨a₀⟩
    exact ⟨fun a b => (key _ a rfl).symm.trans (key _ b rfl)⟩

theorem lower (hT : ∀ n < N, entOK T N (T.get n) = true) (t : DTree V) :
    ∀ (P A : SimpleGraph V) (r : V → ℕ) (n : ℕ), n < N → Rep P A r (T.get n) →
      Correct t P A → (T.get n).v ≤ t.leaves := by
  induction t with
  | leaf b =>
    intro P A r n hn h hc
    rcases (Bool.or_eq_true_iff).1 (hT n hn) with hf | hu
    · exact (finished_iff hf).1.le
    · obtain ⟨h1, h2⟩ := h.undecided hu
      have hle : P ≤ Aᶜ := fun a b hab => (compl_adj ..).2 ⟨hab.ne, h.disj a b hab⟩
      have e1 := hc P le_rfl fun a b hab hab' => h.disj a b hab' hab
      have e2 := hc Aᶜ hle fun a b hab hab' => ((compl_adj ..).1 hab').2 hab
      exact absurd (e1.1 (e2.2 h2)) h1
  | query a b hab t₀ t₁ ih₀ ih₁ =>
    intro P A r n hn h hc
    rcases (Bool.or_eq_true_iff).1 (hT n hn) with hf | hu
    · rw [(finished_iff hf).1]; exact DTree.one_le_leaves _
    by_cases hA : A.Adj a b
    · -- the answer is already known to be "absent"
      refine (ih₀ P A r n hn h fun G hP hG => ?_).trans (Nat.le_add_right _ _)
      rw [← output_absent (hab := hab) (t₁ := t₁) (hG a b hA)]
      exact hc G hP hG
    by_cases hr : r a = r b
    · by_cases hP : P.Adj a b
      · -- the answer is already known to be "present"
        refine (ih₁ P A r n hn h fun G hPG hG => ?_).trans (Nat.le_add_left _ _)
        rw [← output_present (hab := hab) (t₀ := t₀) (hPG hP)]
        exact hc G hPG hG
      · -- a pair inside a component: the state does not change
        refine (ih₀ P (A ⊔ edge a b) r n hn ?_ hc.absent).trans (Nat.le_add_right _ _)
        refine ⟨h.lt, h.surj, fun x hx y hy hxy => ?_, h.adj, h.reach, fun x y hxy => ?_⟩
        · rw [← h.wt x hx y hy hxy]
          refine W_congr fun u v => ?_
          have : r u = x → r v = y → ¬ (edge a b).Adj u v := by
            rintro rfl rfl he
            rcases ((edge_adj ..).1 he).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [hxy hr, hxy hr.symm]
          rw [sup_adj]
          tauto
        · rw [sup_adj, not_or]
          refine ⟨h.disj x y hxy, fun he => ?_⟩
          rcases ((edge_adj ..).1 he).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [hP hxy, hP hxy.symm]
    · -- a pair between two components
      obtain ⟨-, -, hkids, -⟩ := unfinished_iff hu
      have main : ∀ u v, r u < r v → ¬ A.Adj u v → edge u v = edge a b →
          (T.get n).v ≤ t₀.leaves + t₁.leaves := by
        intro u v huv hAuv hedge
        have hw : 0 < wt (T.get n).w (r u) (r v) := by
          rw [← h.wt _ (h.lt u) _ (h.lt v) huv.ne]
          exact W_pos.2 ⟨u, v, rfl, rfl, hAuv⟩
        obtain ⟨q, hi, hj, hq, hv⟩ := hkids _ (h.lt v) _ huv hw
        obtain ⟨-, -, -, hN₀, hN₁, hs₀, hs₁⟩ := kidOK_iff hq
        rw [hi, hj] at hs₀ hs₁
        have g₀ := ih₀ _ _ _ _ hN₀ (h.absent hs₀ hAuv rfl rfl huv.ne) (hedge ▸ hc.absent)
        have g₁ := ih₁ _ _ _ _ hN₁ (h.present hs₁ hAuv rfl rfl huv) (hedge ▸ hc.present)
        exact hv.trans (Nat.add_le_add g₀ g₁)
      rcases lt_or_gt_of_ne hr with hl | hl
      · exact main a b hl hA rfl
      · exact main b a hl (fun h => hA h.symm) (edge_comm b a)

/-! ### Upper bound -/

open Classical in
/-- Number of ordered pairs about which nothing is known. -/
noncomputable def openPairs (P A : SimpleGraph V) : ℕ :=
  (univ.filter fun p : V × V => p.1 ≠ p.2 ∧ ¬ P.Adj p.1 p.2 ∧ ¬ A.Adj p.1 p.2).card

theorem openPairs_lt {P A P' A' : SimpleGraph V} {u v : V} (huv : u ≠ v) (hP : ¬ P.Adj u v)
    (hA : ¬ A.Adj u v) (hPP : P ≤ P') (hAA : A ≤ A') (h : P'.Adj u v ∨ A'.Adj u v) :
    openPairs P' A' < openPairs P A := by
  classical
  refine card_lt_card ⟨fun p hp => ?_, fun hss => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨hp.1, fun h => hp.2.1 (hPP h), fun h => hp.2.2 (hAA h)⟩
  · have := @hss (u, v) (by simp [huv, hP, hA])
    simp only [mem_filter, mem_univ, true_and] at this
    tauto

/-- A finished state needs one leaf. -/
theorem Rep.leaf {P A : SimpleGraph V} {r : V → ℕ} {e : Ent} (h : Rep P A r e)
    (hf : finished e = true) : ∃ b : Bool, Correct (.leaf b) P A := by
  obtain ⟨-, h0, hk | ⟨hc, hck, hcut⟩⟩ := finished_iff hf
  · refine ⟨true, fun G hP _ => ?_⟩
    obtain ⟨a₀, -⟩ := h.surj 0 h0
    have : Nonempty V := ⟨a₀⟩
    have : G.Connected := ⟨fun a b => (h.reach a b (by
      have := h.lt a; have := h.lt b; omega)).mono hP⟩
    simp [DTree.output, this]
  · refine ⟨false, fun G _ hA => ?_⟩
    have side : ∀ a b, G.Adj a b → r a < e.c → r b < e.c := by
      intro a b hab ha
      by_contra hb
      have hw := hcut _ ha _ (h.lt b) (not_lt.1 hb)
      rw [← h.wt _ (h.lt a) _ (h.lt b) (by omega)] at hw
      exact (W_pos.2 ⟨a, b, rfl, rfl, fun h => hA a b h hab⟩).ne' hw
    have : ¬ G.Connected := by
      intro hG
      obtain ⟨a₀, ha₀⟩ := h.surj 0 h0
      obtain ⟨a₁, ha₁⟩ := h.surj e.c hck
      obtain ⟨p⟩ := hG.preconnected a₀ a₁
      have walk : ∀ x y (_ : G.Walk x y), r x < e.c → r y < e.c := by
        intro x y p
        induction p with
        | nil => exact id
        | cons hadj _ ih => exact fun hx => ih (side _ _ hadj hx)
      have := walk _ _ p (by omega)
      omega
    simp [DTree.output, this]

theorem upper (hT : ∀ n < N, entOK T N (T.get n) = true) :
    ∀ (m : ℕ) (P A : SimpleGraph V) (r : V → ℕ) (n : ℕ), openPairs P A = m → n < N →
      Rep P A r (T.get n) →
      ∃ t : DTree V, Correct t P A ∧ t.Fresh P A ∧ t.leaves = (T.get n).v := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro P A r n hm hn h
    rcases (Bool.or_eq_true_iff).1 (hT n hn) with hf | hu
    · obtain ⟨b, hb⟩ := h.leaf hf
      exact ⟨.leaf b, hb, trivial, (finished_iff hf).1.symm⟩
    · obtain ⟨-, -, -, q, hq, hv⟩ := unfinished_iff hu
      obtain ⟨hij, hjk, hw, hN₀, hN₁, hs₀, hs₁⟩ := kidOK_iff hq
      rw [← h.wt _ (hij.trans hjk) _ hjk hij.ne] at hw
      obtain ⟨u, v, hu, hv', hA⟩ := W_pos.1 hw
      have hne : u ≠ v := by rintro rfl; exact hij.ne (hu.symm.trans hv')
      have hP : ¬ P.Adj u v := fun hP => hij.ne (by rw [← hu, ← hv', h.adj _ _ hP])
      have he : (edge u v).Adj u v := (edge_adj ..).2 ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
      obtain ⟨t₀, c₀, f₀, l₀⟩ := ih _ (hm ▸ openPairs_lt hne hP hA le_rfl le_sup_left
        (Or.inr ((sup_adj ..).2 (Or.inr he)))) _ _ _ _ rfl hN₀ (h.absent hs₀ hA hu hv' hij.ne)
      obtain ⟨t₁, c₁, f₁, l₁⟩ := ih _ (hm ▸ openPairs_lt hne hP hA le_sup_left le_rfl
        (Or.inl ((sup_adj ..).2 (Or.inr he)))) _ _ _ _ rfl hN₁ (h.present hs₁ hA hu hv' hij)
      exact ⟨.query u v hne t₀ t₁, Correct.query c₀ c₁, ⟨hP, hA, f₀, f₁⟩, by
        rw [DTree.leaves, l₀, l₁, ← hv, kidSum]⟩

end Conn6
