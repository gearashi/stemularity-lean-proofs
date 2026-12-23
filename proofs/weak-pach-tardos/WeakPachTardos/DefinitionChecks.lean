module

public import WeakPachTardos

@[expose] public section
open PachTardos
#print axioms weak_pach_tardos
#print axioms weak_pach_tardos_eps
#print axioms strong_pach_tardos
#print axioms exists_weight_eq_Ex
#print axioms weight_le_Ex
#check @weak_pach_tardos
#check @weak_pach_tardos_eps
#check @strong_pach_tardos

/-! the definitions, evaluated: the same small values as the separate Python program -/
theorem contains_iff {m n s t : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin s) (Fin t) Bool) :
    (∃ f : Fin s → Fin m, ∃ g : Fin t → Fin n, (∀ a b, decide (a < b) = true → decide (f a < f b) = true) ∧
      (∀ a b, decide (a < b) = true → decide (g a < g b) = true) ∧
      ∀ i j, (!P i j || A (f i) (g j)) = true) ↔ Contains A P := by
  constructor
  · rintro ⟨f, g, h1, h2, h3⟩
    exact ⟨f, g, fun a b h => by simpa using h1 a b (by simpa using h),
      fun a b h => by simpa using h2 a b (by simpa using h), fun i j h => by simpa [h] using h3 i j⟩
  · rintro ⟨f, g, h1, h2, h3⟩
    refine ⟨f, g, fun a b h => by simpa using h1 (by simpa using h), fun a b h => by simpa using h2 (by simpa using h),
      fun i j => ?_⟩
    cases h : P i j
    · simp
    · simp [h3 i j h]
instance decContains {m n s t : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin s) (Fin t) Bool) :
    Decidable (Contains A P) := decidable_of_iff _ (contains_iff A P)
def exVal {s t : ℕ} (n : ℕ) (P : Matrix (Fin s) (Fin t) Bool) : ℕ :=
  ((Finset.univ : Finset (Matrix (Fin n) (Fin n) Bool)).filter fun A => ¬ Contains A P).sup weight
def P1 : Matrix (Fin 2) (Fin 3) Bool := !![true,true,false;true,false,true]
def I2 : Matrix (Fin 2) (Fin 2) Bool := !![true,false;false,true]
def J2 : Matrix (Fin 2) (Fin 2) Bool := !![true,true;true,true]
def S0 : Matrix (Fin 3) (Fin 4) Bool := !![false,true,false,true;true,false,false,true;false,false,true,true]
theorem exVal_eq {s t : ℕ} (n : ℕ) (P : Matrix (Fin s) (Fin t) Bool) : exVal n P = Ex n P := by
  unfold exVal Ex; congr 1; ext A; simp only [Finset.mem_filter]
