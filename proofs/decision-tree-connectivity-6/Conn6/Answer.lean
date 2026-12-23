module

public import Conn6.Main
public import Conn6.Check0
public import Conn6.Check1
public import Conn6.Check2
public import Conn6.Check3

@[expose] public section

/-!
# The minimum decision tree for connectivity of six-vertex graphs has 1693 leaves
-/

namespace Conn6

open Finset SimpleGraph

/-- Every entry of the table passes the checker. -/
theorem table_ok : ∀ n < 639, entOK table 639 (table.get n) = true := by
  intro n hn
  have h0 := allTo_iff.1 check0
  have h1 := allTo_iff.1 check1
  have h2 := allTo_iff.1 check2
  have h3 := allTo_iff.1 check3
  by_cases a : n < 30
  · simpa using h0 n a
  by_cases b : n < 90
  · have := h1 (n - 30) (by omega)
    rwa [show 30 + (n - 30) = n by omega] at this
  by_cases c : n < 240
  · have := h2 (n - 90) (by omega)
    rwa [show 90 + (n - 90) = n by omega] at this
  · have := h3 (n - 240) (by omega)
    rwa [show 240 + (n - 240) = n by omega] at this

/-- Entry 0 describes the start: nothing asked, six components, one open pair between any two. -/
theorem start_rep : Rep (⊥ : SimpleGraph (Fin 6)) ⊥ (fun a => a.val) (table.get 0) where
  lt a := a.2
  surj z hz := ⟨⟨z, hz⟩, rfl⟩
  wt := by
    have hw : ∀ x < 6, ∀ y < 6, x ≠ y → wt (table.get 0).w x y = 1 := by decide +kernel
    intro x hx y hy hxy
    rw [hw x hx y hy hxy]
    classical
    unfold W
    rw [sum_eq_single (⟨x, hx⟩ : Fin 6), sum_eq_single (⟨y, hy⟩ : Fin 6)]
    · simp
    · intro b _ hb
      exact ite_eq_right fun h => hb (Fin.ext h.2.1)
    · intro h; exact absurd (mem_univ _) h
    · intro a _ ha
      exact sum_eq_zero fun b _ => ite_eq_right fun h => ha (Fin.ext h.1)
    · intro h; exact absurd (mem_univ _) h
  adj a b h := h.elim
  reach a b h := by rw [Fin.ext h]
  disj a b h := h.elim

theorem start_value : (table.get 0).v = 1693 := by decide +kernel

theorem correct_start {t : DTree (Fin 6)} : Correct t ⊥ ⊥ ↔ t.DecidesConnectivity :=
  ⟨fun h G => h G bot_le fun _ _ h => h.elim, fun h G _ _ => h G⟩

/-- Every correct decision tree has at least 1693 leaves. -/
theorem leaves_ge (t : DTree (Fin 6)) (ht : t.DecidesConnectivity) : 1693 ≤ t.leaves :=
  start_value ▸ lower table_ok t ⊥ ⊥ _ 0 (by norm_num) start_rep (correct_start.2 ht)

/-- Some correct decision tree has exactly 1693 leaves and never asks the same pair twice. -/
theorem exists_tree :
    ∃ t : DTree (Fin 6), t.DecidesConnectivity ∧ t.ReadOnce ∧ t.leaves = 1693 := by
  obtain ⟨t, hc, hf, hl⟩ := upper table_ok _ ⊥ ⊥ _ 0 rfl (by norm_num) start_rep
  exact ⟨t, correct_start.1 hc, hf, hl.trans start_value⟩

/-- **The answer.** The minimum number of leaves of a deterministic decision tree that asks
for edges of a graph on six labelled vertices and decides whether the graph is connected
is 1693. -/
theorem minimum_leaves_connectivity_six :
    IsLeast {n | ∃ t : DTree (Fin 6), t.DecidesConnectivity ∧ t.leaves = n} 1693 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨t, h, -, hl⟩ := exists_tree
    exact ⟨t, h, hl⟩
  · rintro n ⟨t, ht, rfl⟩
    exact leaves_ge t ht

end Conn6

#print axioms Conn6.minimum_leaves_connectivity_six
#print axioms Conn6.exists_tree
