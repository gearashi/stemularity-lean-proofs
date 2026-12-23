/-
Number of Hamiltonian labelled graphs on eight vertices.

A labelled graph on eight vertices is a term of Mathlib's `SimpleGraph (Fin 8)`,
and "Hamiltonian" is Mathlib's `SimpleGraph.IsHamiltonian`: there is a closed
walk that is a cycle and visits every vertex.  (Mathlib's convention for graphs
with one vertex plays no role for eight vertices, see `isHamiltonian_iff`.)
-/
module

public import HamEight.Graph
public import HamEight.Total
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace HamEight

attribute [local irreducible] cnt

/-- What `IsHamiltonian` says for a graph on eight vertices, spelled out. -/
theorem isHamiltonian_iff (G : SimpleGraph (Fin 8)) :
    G.IsHamiltonian ↔ ∃ (a : Fin 8) (p : G.Walk a a), p.IsCycle ∧ ∀ v, v ∈ p.support := by
  simp [SimpleGraph.IsHamiltonian,
    SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support]

open Classical in
/-- Counting pairs row by row, for boxes of any size. -/
theorem card_box (a b : ℕ) (P : ℕ → ℕ → Prop) :
    Nat.card {p : Fin a × Fin b // P p.1 p.2} =
      ∑ A ∈ Finset.range a, ((Finset.range b).filter fun m => P A m).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  rw [← Fin.sum_univ_eq_sum_range (fun A => ((Finset.range b).filter fun m => P A m).card) a]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.card_filter, ← Fin.sum_univ_eq_sum_range (fun m => if P A m then 1 else 0) b]

/-- There are `2^28` labelled graphs on eight vertices. -/
theorem card_graphs : Nat.card (SimpleGraph (Fin 8)) = 2 ^ 28 := by
  rw [← Nat.card_congr code, Nat.card_prod, Nat.card_fin, Nat.card_fin, ← pow_add]

/-- **Main theorem.** Exactly 151,676,112 labelled graphs on eight vertices have a
Hamiltonian cycle. -/
theorem card_hamiltonian :
    Nat.card {G : SimpleGraph (Fin 8) // G.IsHamiltonian} = 151676112 := by
  classical
  have h1 : {p : Fin (2 ^ 7) × Fin (2 ^ 21) // (gr p.1 p.2).IsHamiltonian} ≃
      {G : SimpleGraph (Fin 8) // G.IsHamiltonian} :=
    code.subtypeEquiv fun p => by rw [code_apply]
  have h2 : ∀ A, ((Finset.range (2 ^ 21)).filter fun m => (gr A m).IsHamiltonian).card = cnt A := by
    intro A
    rw [cnt_eq]
    simp only [isHamiltonian_gr]
  rw [← Nat.card_congr h1, card_box (2 ^ 7) (2 ^ 21) fun A m => (gr A m).IsHamiltonian,
    Finset.sum_congr rfl fun A _ => h2 A]
  exact sum_cnt

/-- The two kinds together make up all graphs, for any finite type. -/
theorem card_compl {α : Type*} [Finite α] (P : α → Prop) :
    Nat.card {x // P x} + Nat.card {x // ¬ P x} = Nat.card α := by
  classical
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl P)

/-- The other 116,759,344 labelled graphs have none. -/
theorem card_not_hamiltonian :
    Nat.card {G : SimpleGraph (Fin 8) // ¬ G.IsHamiltonian} = 116759344 := by
  have h := card_compl fun G : SimpleGraph (Fin 8) => G.IsHamiltonian
  rw [card_hamiltonian, card_graphs] at h
  omega

/-- The probability that a uniformly random labelled graph on eight vertices is Hamiltonian. -/
theorem proportion_hamiltonian :
    (Nat.card {G : SimpleGraph (Fin 8) // G.IsHamiltonian} : ℚ) / Nat.card (SimpleGraph (Fin 8)) =
      9479757 / 16777216 := by
  rw [card_hamiltonian, card_graphs]
  norm_num

end HamEight
