module

public import K1920.Table

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Finset

namespace K1920

/-- Narrow the candidate sets after the choice of `a`. -/
def upd (a : ℕ) (row ms : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ → List ℕ) (fun _ => [])
    (fun o _ ih ms => @List.rec ℕ (fun _ => List ℕ) []
      (fun m t _ => Nat.land m (bm a o) :: ih t) ms) row ms

theorem upd_nil (a : ℕ) (ms : List ℕ) : upd a [] ms = [] := rfl
theorem upd_cons (a o m : ℕ) (row ms : List ℕ) :
    upd a (o :: row) (m :: ms) = (m &&& bm a o) :: upd a row ms := rfl

/-- Number of choices of one element from each candidate set with prescribed commutators. -/
def cnt (rows : List (List ℕ)) (ms : List ℕ) : ℕ :=
  @List.rec (List ℕ) (fun _ => List ℕ → ℕ) (fun _ => 1)
    (fun row _ ih ms => @List.rec ℕ (fun _ => ℕ) 0
      (fun m t _ => sumBits 32 m (fun a => ih (upd a row t))) ms) rows ms

theorem cnt_nil (ms : List ℕ) : cnt [] ms = 1 := rfl
theorem cnt_cons (row : List ℕ) (rows : List (List ℕ)) (m : ℕ) (ms : List ℕ) :
    cnt (row :: rows) (m :: ms) = sumBits 32 m (fun a => cnt rows (upd a row ms)) := rfl

/-- The prescribed commutators `C (b(w_i, w_j))`, `i < j`. -/
def rows (C : ℕ → ℕ) (l : List ℕ) : List (List ℕ) :=
  @List.rec ℕ (fun _ => List (List ℕ)) []
    (fun w t ih => t.map (fun v => C (bb w v)) :: ih) l

theorem rows_cons (C : ℕ → ℕ) (w : ℕ) (t : List ℕ) :
    rows C (w :: t) = t.map (fun v => C (bb w v)) :: rows C t := rfl

theorem upd_ofFn (a : ℕ) (g : ℕ → ℕ) (l : List ℕ) (m : Fin l.length → ℕ) :
    upd a (l.map g) (List.ofFn m) = List.ofFn fun i => m i &&& bm a (g (l.get i)) := by
  induction l with
  | nil => rfl
  | cons w t ih =>
    rw [List.map_cons, List.ofFn_succ, upd_cons, ih, List.ofFn_succ]
    rfl

theorem cnt_spec (C : ℕ → ℕ) (hC : ∀ z < 8, C z < 8) (l : List (X 5)) :
    ∀ m : Fin l.length → ℕ, (∀ i, m i < 2 ^ 32) →
    cnt (rows C (l.map X.val)) (List.ofFn m) =
      Nat.card {a : Fin l.length → X 5 // (∀ i, (m i).testBit (a i).1 = true) ∧
        ∀ i j, i < j → bb (a i).1 (a j).1 = C (bb (l.get i).1 (l.get j).1)} := by
  classical
  induction l with
  | nil =>
    intro m _
    symm
    change _ = 1
    refine Nat.card_eq_one_iff_unique.mpr ?_
    exact ⟨⟨fun x y => Subtype.ext (funext fun i => i.elim0)⟩,
      ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
  | cons w t ih =>
    intro m hm
    have hlen : (t.map X.val).length = t.length := by simp
    have hupd : ∀ a : ℕ, upd a ((t.map X.val).map fun v => C (bb w.1 v)) (List.ofFn fun i => m i.succ)
        = List.ofFn fun i : Fin t.length => m i.succ &&& bm a (C (bb w.1 (t.get i).1)) := by
      intro a
      have := upd_ofFn a (fun v => C (bb w.1 v)) (t.map X.val) (fun i => m (i.cast hlen).succ)
      have e1 : (List.ofFn fun i : Fin (t.map X.val).length => m (i.cast hlen).succ) =
          List.ofFn fun i : Fin t.length => m i.succ := by
        apply List.ext_get <;> simp
      rw [e1] at this
      rw [this]
      apply List.ext_get <;> simp
    rw [List.map_cons, rows_cons]
    have e2 : List.ofFn m = m 0 :: List.ofFn fun i : Fin t.length => m i.succ := List.ofFn_succ
    rw [e2, cnt_cons, show (32 : ℕ) = 2 ^ 5 from rfl, sumBits_X (n := 5) (m 0) (hm 0)]
    have hbm : ∀ i, ∀ a c, m i &&& bm a c < 2 ^ 32 := fun i a c =>
      lt_of_le_of_lt Nat.and_le_left (hm i)
    simp only [hupd]
    simp only [ih _ fun i => hbm _ _ _]
    have hb8 : ∀ u v : X 5, bb u.1 v.1 < 8 := fun u v =>
      Nat.xor_lt_two_pow (n := 3) (bt_lt _ _) (bt_lt _ _)
    let T : X 5 → Type := fun x => {a : Fin t.length → X 5 // (m 0).testBit x.1 = true ∧
        (∀ i, (m i.succ).testBit (a i).1 = true ∧ bb x.1 (a i).1 = C (bb w.1 (t.get i).1)) ∧
        ∀ i j, i < j → bb (a i).1 (a j).1 = C (bb (t.get i).1 (t.get j).1)}
    have h1 : Nat.card {a : Fin (w :: t).length → X 5 // (∀ i, (m i).testBit (a i).1 = true) ∧
        ∀ i j, i < j → bb (a i).1 (a j).1 = C (bb ((w :: t).get i).1 ((w :: t).get j).1)} =
        Nat.card (Σ x : X 5, T x) := by
      apply Nat.card_congr
      exact
        { toFun := fun a => ⟨a.1 0, fun i => a.1 i.succ, a.2.1 0,
            fun i => ⟨a.2.1 i.succ, a.2.2 0 i.succ (Fin.succ_pos i)⟩,
            fun i j hij => a.2.2 i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)⟩
          invFun := fun p => ⟨Fin.cons p.1 p.2.1, by
              intro i
              refine Fin.cases ?_ (fun i => ?_) i
              · exact p.2.2.1
              · exact (p.2.2.2.1 i).1, by
              intro i j
              refine Fin.cases ?_ (fun i => ?_) i
              · refine Fin.cases ?_ (fun j => ?_) j
                · intro h; exact absurd h (lt_irrefl _)
                · intro _; exact (p.2.2.2.1 j).2
              · refine Fin.cases ?_ (fun j => ?_) j
                · intro h; exact absurd h (Nat.not_lt_zero _)
                · intro h; exact p.2.2.2.2 i j (Fin.succ_lt_succ_iff.mp h)⟩
          left_inv := fun a => by
            apply Subtype.ext
            funext i
            refine Fin.cases ?_ (fun i => ?_) i <;> rfl
          right_inv := fun p => rfl }
    rw [h1, Nat.card_sigma]
    apply sum_congr rfl
    intro x _
    split_ifs with hx
    · apply Nat.card_congr
      apply Equiv.subtypeEquivRight
      intro a
      simp only [Nat.testBit_and, Bool.and_eq_true, testBit_bm x.1 x.2 _ (hC _ (hb8 _ _)) _ (a _).2]
      constructor
      · rintro ⟨h2, h3⟩; exact ⟨hx, h2, h3⟩
      · rintro ⟨_, h2, h3⟩; exact ⟨h2, h3⟩
    · symm
      rw [Nat.card_eq_zero]
      exact Or.inl ⟨fun a => hx a.2.1⟩

end K1920
