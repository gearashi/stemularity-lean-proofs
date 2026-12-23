module

public import WeakPachTardos

@[expose] public section
open PachTardos
def S0' : Matrix (Fin 3) (Fin 4) Bool := !![false,true,false,true;true,false,true,false;false,false,true,true]
def J2' : Matrix (Fin 2) (Fin 2) Bool := !![true,true;true,true]
instance {s t : ℕ} (P : Matrix (Fin s) (Fin t) Bool) : DecidableRel (patternGraph P).Adj := by
  rintro (i | j) (i' | j') <;> simp only [patternGraph] <;> infer_instance
/-- the all-ones 2 × 2 pattern is a 4-cycle, so it is not acyclic -/
example : ¬ IsAcyclicPattern J2' := by
  intro h
  let w : (patternGraph J2').Walk (.inl 0) (.inl 0) :=
    .cons (v := .inr 0) (by decide) (.cons (v := .inl 1) (by decide) (.cons (v := .inr 1) (by decide)
      (.cons (v := .inl 0) (by decide) .nil)))
  exact h w (by rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]; refine ⟨by decide, by simp [w], by decide⟩)
example : ∀ i j, (patternGraph S0').Adj (.inl i) (.inr j) ↔ S0' i j = true := fun _ _ => Iff.rfl
/-- a pattern with 3 rows, 4 columns and 6 ones is acyclic: the theorem applies to it -/
theorem S0_acyclic : IsAcyclicPattern S0' := by
  have : (patternGraph S0').IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨by decide, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]; decide
  exact this.isAcyclic
example : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (Ex n S0' : ℝ) ≤ (n:ℝ) ^ (1 + (1/100 : ℝ)) :=
  weak_pach_tardos_eps S0' S0_acyclic _ (by norm_num)
