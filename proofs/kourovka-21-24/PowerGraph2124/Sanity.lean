/-
Sanity checks on the definitions in `PowerGraph2124`: both notions can hold and can fail, so the
theorem is not empty.
-/
module

public import PowerGraph2124

@[expose] public section

open Subgroup Kourovka2124

/-- `IsCograph` in plain words: no four elements with exactly the edges of a path. -/
theorem isCograph_iff {V : Type*} (Γ : SimpleGraph V) :
    IsCograph Γ ↔ ¬ ∃ a b c d : V, Γ.Adj a b ∧ Γ.Adj b c ∧ Γ.Adj c d ∧
      ¬ Γ.Adj a c ∧ ¬ Γ.Adj a d ∧ ¬ Γ.Adj b d := by
  constructor
  · rintro h ⟨a, b, c, d, h1, h2, h3, h4, h5, h6⟩
    exact (nonempty_P4 h1 h2 h3 h4 h5 h6).elim h.false
  · intro h
    refine ⟨fun f => h ⟨f 0, f 1, f 2, f 3, ?_⟩⟩
    simp [f.map_adj_iff, SimpleGraph.pathGraph_adj]

/-- In a finite group `x ∈ ⟨y⟩` can be tested on finitely many exponents. -/
lemma mem_zpowers_iff_exists_lt {G : Type*} [Group G] [Fintype G] {x y : G} :
    x ∈ zpowers y ↔ ∃ k : Fin (Fintype.card G), y ^ (k : ℕ) = x := by
  classical
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (mem_zpowers_iff_mem_range_orderOf.1 h)
    exact ⟨⟨k, (Finset.mem_range.1 hk).trans_le orderOf_le_card_univ⟩, rfl⟩
  · rintro ⟨k, rfl⟩
    exact pow_mem (mem_zpowers y) _

instance (G : Type*) [Group G] [DecidableEq G] [Fintype G] :
    DecidableRel (powerGraph G).Adj := fun x y =>
  decidable_of_iff (x ≠ y ∧ ((∃ k : Fin (Fintype.card G), y ^ (k : ℕ) = x) ∨
    ∃ k : Fin (Fintype.card G), x ^ (k : ℕ) = y)) (by
      rw [← mem_zpowers_iff_exists_lt, ← mem_zpowers_iff_exists_lt]; rfl)

/-- The cyclic group of order 12 is not a cograph: orders 4, 2, 6, 3 give an induced `P₄`. -/
theorem not_isCograph_C12 : ¬ IsCograph (powerGraph (Multiplicative (ZMod 12))) := by
  rw [isCograph_iff, not_not]
  exact ⟨.ofAdd 3, .ofAdd 6, .ofAdd 2, .ofAdd 4, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
/-- The cyclic group of order 6 is a cograph. -/
theorem isCograph_C6 : IsCograph (powerGraph (Multiplicative (ZMod 6))) := by
  rw [isCograph_iff]
  decide

/-- The cyclic group of order 36 is not chordal: the orders 18, 3, 12, 2 give a square. -/
theorem not_isChordal_C36 : ¬ IsChordal (powerGraph (Multiplicative (ZMod 36))) := by
  intro h
  refine (h 4 le_rfl).false ⟨⟨![.ofAdd 2, .ofAdd 12, .ofAdd 3, .ofAdd 18], by decide⟩, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> decide
