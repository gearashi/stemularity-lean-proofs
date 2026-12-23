module

public import Kourovka1046.Key

@[expose] public section

/-!
# Kourovka Notebook, Problem 10.46 (V. M. Petechuk)

"Let `R` be an associative ring with identity. Prove that for every element `σ ∈ GLₙ(R)`, `n ≥ 3`,
there exist transvections `τ₁, τ₂` such that `[[σ, τ₁], τ₂]` is a unipotent element."

The statement is false. This file refutes it for transvections in the general sense, that is,
nonidentity matrices `1 + x f` with a column `x` and a row `f` such that `f x = 0`.
-/

open Finset Matrix

namespace Kourovka1046

/-! ### Statement -/

/-- A transvection in `GLₙ(R)`: a nonidentity matrix `1 + x f`, where `x` is a column, `f` is a row
and `f x = 0`. No unimodularity of `x` or `f` is asked for, so this is the widest usual meaning of
the word. It contains the elementary transvections `1 + r eᵢⱼ` and all their conjugates. -/
def IsTransvection {R : Type*} [Ring R] {n : ℕ} (τ : GL (Fin n) R) : Prop :=
  ∃ x f : Fin n → R, f ⬝ᵥ x = 0 ∧ τ ≠ 1 ∧ (τ : Matrix (Fin n) (Fin n) R) = 1 + vecMulVec x f

/-- A unipotent element of `GLₙ(R)`: `g - 1` is nilpotent. -/
def IsUnipotent {R : Type*} [Ring R] {n : ℕ} (g : GL (Fin n) R) : Prop :=
  IsNilpotent ((g : Matrix (Fin n) (Fin n) R) - 1)

/-- The commutator `[a, b] = a b a⁻¹ b⁻¹`. -/
def comm {G : Type*} [Group G] (a b : G) : G := a * b * a⁻¹ * b⁻¹

/-- The statement of Problem 10.46. The zero ring has no nonidentity matrices and is left out. -/
def Problem_10_46 : Prop :=
  ∀ (R : Type) [Ring R] [Nontrivial R] (n : ℕ), 3 ≤ n → ∀ σ : GL (Fin n) R,
    ∃ τ₁ τ₂ : GL (Fin n) R, IsTransvection τ₁ ∧ IsTransvection τ₂ ∧ IsUnipotent (comm (comm σ τ₁) τ₂)

/-! ### Two sanity checks of the definition -/

/-- Elementary transvections are transvections in the sense used here. -/
theorem isTransvection_elementary {R : Type*} [Ring R] {n : ℕ} {τ : GL (Fin n) R} {i j : Fin n}
    {r : R} (hij : i ≠ j) (hr : r ≠ 0)
    (hτ : (τ : Matrix (Fin n) (Fin n) R) = 1 + Matrix.single i j r) : IsTransvection τ := by
  refine ⟨Pi.single i r, Pi.single j 1, by simp [hij.symm], ?_, ?_⟩
  · rintro rfl
    have := congrFun (congrFun hτ i) j
    simp [hij] at this
    exact hr this.symm
  · rw [hτ]; congr 1
    ext a b
    simp only [Matrix.single, vecMulVec, of_apply, Pi.single_apply, ite_and, eq_comm (a := a),
      eq_comm (a := b), mul_ite, mul_one, mul_zero]
    split_ifs <;> rfl

/-- Conjugates of transvections are transvections. -/
theorem IsTransvection.conj {R : Type*} [Ring R] {n : ℕ} {τ : GL (Fin n) R}
    (h : IsTransvection τ) (γ : GL (Fin n) R) : IsTransvection (γ * τ * γ⁻¹) := by
  obtain ⟨x, f, hfx, h1, hτ⟩ := h
  have hγ : ((γ⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * γ = 1 := γ.inv_mul
  have hγ' : (γ : Matrix (Fin n) (Fin n) R) * ((γ⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1 :=
    γ.mul_inv
  refine ⟨(γ : Matrix (Fin n) (Fin n) R) *ᵥ x,
    f ᵥ* ((γ⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R), ?_, ?_, ?_⟩
  · rw [← dotProduct_mulVec, mulVec_mulVec, hγ, one_mulVec, hfx]
  · intro h; exact h1 (by simpa using h)
  · rw [Units.val_mul, Units.val_mul, hτ, mul_add, add_mul, mul_one, hγ', mul_vecMulVec,
      vecMulVec_mul]

theorem vecMulVec_sq {R : Type*} [Ring R] {n : ℕ} {x f : Fin n → R} (h : f ⬝ᵥ x = 0) :
    vecMulVec x f * vecMulVec x f = 0 := by
  rw [vecMulVec_mul_vecMulVec, h, zero_smul]; ext; simp [vecMulVec]

theorem inv_transvection {R : Type*} [Ring R] {n : ℕ} {τ : GL (Fin n) R} {x f : Fin n → R}
    (h : f ⬝ᵥ x = 0) (hτ : (τ : Matrix (Fin n) (Fin n) R) = 1 + vecMulVec x f) :
    ((τ⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1 - vecMulVec x f := by
  apply Units.inv_eq_of_mul_eq_one_right
  have := vecMulVec_sq h
  rw [hτ, add_mul, mul_sub, mul_sub, this]; simp

theorem IsTransvection.inv {R : Type*} [Ring R] {n : ℕ} {τ : GL (Fin n) R}
    (h : IsTransvection τ) : IsTransvection τ⁻¹ := by
  obtain ⟨x, f, hfx, h1, hτ⟩ := h
  refine ⟨x, -f, by rw [neg_dotProduct, hfx, neg_zero], by simpa using h1, ?_⟩
  rw [inv_transvection hfx hτ, vecMulVec_neg, sub_eq_add_neg]

/-! ### Products of two transvections in a ring without zero divisors -/

section nil

variable {S : Type*} [Ring S] [NoZeroDivisors S] {n : ℕ}

/-- If `[A, 1 + y g]` is unipotent then `g A y = 0` or `g A⁻¹ y = 0`. -/
theorem not_nilpotent {A B : Matrix (Fin n) (Fin n) S} (hAB : A * B = 1) (hBA : B * A = 1)
    {y g : Fin n → S} (hgy : g ⬝ᵥ y = 0) (hα : g ⬝ᵥ (B *ᵥ y) ≠ 0) (hβ : g ⬝ᵥ (A *ᵥ y) ≠ 0) :
    ¬ IsNilpotent (A * (1 + vecMulVec y g) * B * (1 - vecMulVec y g) - 1) := by
  set α := g ⬝ᵥ (B *ᵥ y)
  set β := g ⬝ᵥ (A *ᵥ y)
  set g1 := g ᵥ* B with hg1
  set M := A * (1 + vecMulVec y g) * B * (1 - vecMulVec y g) - 1 with hM
  have e1 : g1 ⬝ᵥ y = α := (dotProduct_mulVec _ _ _).symm
  have e2 : g1 ⬝ᵥ (A *ᵥ y) = 0 := by
    rw [hg1, ← dotProduct_mulVec, mulVec_mulVec, hBA, one_mulVec, hgy]
  have hM' : M = vecMulVec (A *ᵥ y) g1 - vecMulVec y g - vecMulVec (A *ᵥ y) (α • g) := by
    have h0 : A * (1 + vecMulVec y g) * B = 1 + vecMulVec (A *ᵥ y) g1 := by
      rw [mul_add, mul_one, add_mul, hAB, mul_vecMulVec, vecMulVec_mul]
    rw [hM, h0, mul_sub, mul_one, add_mul, one_mul, vecMulVec_mul_vecMulVec, e1]
    abel
  have r1 : g ᵥ* M = β • g1 - (β * α) • g := by
    rw [hM', vecMul_sub, vecMul_sub, vecMul_vecMulVec, vecMul_vecMulVec, vecMul_vecMulVec, hgy,
      smul_smul]
    simp [β]
  have r2 : g1 ᵥ* M = -(α • g) := by
    rw [hM', vecMul_sub, vecMul_sub, vecMul_vecMulVec, vecMul_vecMulVec, vecMul_vecMulVec, e1, e2]
    simp
  have claim : ∀ j : ℕ, ∃ a b : S, (a ≠ 0 ∨ b ≠ 0) ∧ g ᵥ* M ^ j = a • g1 + b • g := by
    intro j
    induction j with
    | zero =>
      refine ⟨0, 1, Or.inr ?_, by simp⟩
      intro h
      exact hα (by rw [← one_mul α, h, zero_mul])
    | succ j ih =>
      obtain ⟨a, b, hab, he⟩ := ih
      refine ⟨b * β, -(a * α) - b * (β * α), ?_, ?_⟩
      · by_cases hb : b = 0
        · right
          have ha : a ≠ 0 := by simpa [hb] using hab
          rw [hb, zero_mul, sub_zero]
          exact neg_ne_zero.2 (mul_ne_zero ha hα)
        · left; exact mul_ne_zero hb hβ
      · rw [pow_succ, ← vecMul_vecMul, he, add_vecMul, smul_vecMul, smul_vecMul, r1, r2]
        simp only [smul_sub, smul_neg, smul_smul, sub_smul, neg_smul]
        abel
  rintro ⟨j, hj⟩
  obtain ⟨a, b, hab, he⟩ := claim j
  rw [hj, vecMul_zero] at he
  have h1 := congrArg (fun u => u ⬝ᵥ y) he
  have h2 := congrArg (fun u => u ⬝ᵥ (A *ᵥ y)) he
  simp only [zero_dotProduct, add_dotProduct, smul_dotProduct, e1, e2, hgy, smul_eq_mul, mul_zero,
    add_zero, zero_add] at h1 h2
  rcases hab with h | h
  · exact mul_ne_zero h hα h1.symm
  · exact mul_ne_zero h hβ h2.symm

end nil

/-! ### The counterexample -/

section main

variable (k : Type*) [Field k] (m : ℕ)

/-- The generic matrix `X` with `X * X = -1` as an element of `GL`. -/
noncomputable def sig : GL (Fin (m + 2)) (Rg k m) :=
  ⟨X k m, -X k m, by rw [mul_neg, X_mul_X, neg_neg], by rw [neg_mul, X_mul_X, neg_neg]⟩

variable {k m}

theorem mulVec_transv (x f w : Idx m → Rg k m) :
    (1 + vecMulVec x f) *ᵥ w = w + fun i => x i * (f ⬝ᵥ w) := by
  rw [add_mulVec, one_mulVec, vecMulVec_mulVec]; rfl

theorem not_unipotent (hk : ∀ l : k, 1 + l * l ≠ 0) {τ₁ τ₂ : GL (Fin (m + 2)) (Rg k m)}
    (h₁ : IsTransvection τ₁) (h₂ : IsTransvection τ₂) : ¬ IsUnipotent (comm (comm (sig k m) τ₁) τ₂) := by
  obtain ⟨x, f, hfx, ht1, hτ₁⟩ := h₁
  obtain ⟨y, g, hgy, ht2, hτ₂⟩ := h₂
  have ne : ∀ {τ : GL (Fin (m + 2)) (Rg k m)} {x f : Idx m → Rg k m}, τ ≠ 1 →
      (τ : Matrix (Fin (m + 2)) (Fin (m + 2)) (Rg k m)) = 1 + vecMulVec x f → x ≠ 0 ∧ f ≠ 0 := by
    intro τ x f h1 h2
    constructor <;> rintro rfl <;> exact h1 (Units.ext (by rw [h2]; ext; simp [vecMulVec]))
  obtain ⟨hx0, hf0⟩ := ne ht1 hτ₁
  obtain ⟨hy0, hg0⟩ := ne ht2 hτ₂
  have hτ₁' := inv_transvection hfx hτ₁
  have hτ₂' := inv_transvection hgy hτ₂
  set c := comm (sig k m) τ₁ with hc
  have hs : ((sig k m : GL (Fin (m + 2)) (Rg k m)) : Matrix (Fin (m + 2)) (Fin (m + 2)) (Rg k m)) = X k m := rfl
  have hs' : (((sig k m)⁻¹ : GL (Fin (m + 2)) (Rg k m)) : Matrix (Fin (m + 2)) (Fin (m + 2)) (Rg k m)) = -X k m := rfl
  -- a column `w` with `g X T w = 0` and `g T X w = 0` cannot be nonzero
  have main : ∀ w : Idx m → Rg k m, w ≠ 0 →
      g ⬝ᵥ (X k m *ᵥ ((1 + vecMulVec x f) *ᵥ w)) = 0 →
      g ⬝ᵥ ((1 + vecMulVec x f) *ᵥ (X k m *ᵥ w)) = 0 → False := by
    intro w hw E1 E2
    rw [mulVec_transv, mulVec_add, mulVec_col, dotProduct_add, dot_col] at E1
    rw [mulVec_transv, dotProduct_add, dot_col] at E2
    exact key hk _ (Nat.lt_succ_self _) hf0 hx0 hfx hg0 hw E1 E2
  have hinj : ∀ (γ : GL (Fin (m + 2)) (Rg k m)) (u : Idx m → Rg k m), u ≠ 0 →
      (γ : Matrix (Fin (m + 2)) (Fin (m + 2)) (Rg k m)) *ᵥ u ≠ 0 := by
    intro γ u hu h
    apply hu
    have := congrArg (fun v => ((γ⁻¹ : GL (Fin (m + 2)) (Rg k m)) : Matrix (Fin (m + 2)) (Fin (m + 2)) (Rg k m)) *ᵥ v) h
    simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_zero] using this
  have hβ : g ⬝ᵥ ((c : Matrix (Fin (m + 2)) (Fin (m + 2)) (Rg k m)) *ᵥ y) ≠ 0 := by
    intro h
    refine main (((sig k m)⁻¹ * τ₁⁻¹ : GL (Fin (m + 2)) (Rg k m)) *ᵥ y) (hinj _ y hy0) ?_ ?_
    · rw [← hτ₁, ← hs, mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul]
      rw [show sig k m * τ₁ * ((sig k m)⁻¹ * τ₁⁻¹) = c by rw [hc, comm]; group]
      exact h
    · rw [← hτ₁, ← hs, mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul]
      rw [show τ₁ * sig k m * ((sig k m)⁻¹ * τ₁⁻¹) = 1 by group, Units.val_one, one_mulVec]
      exact hgy
  have hα : g ⬝ᵥ (((c⁻¹ : GL (Fin (m + 2)) (Rg k m)) : Matrix (Fin (m + 2)) (Fin (m + 2)) (Rg k m)) *ᵥ y) ≠ 0 := by
    intro h
    refine main ((τ₁⁻¹ * (sig k m)⁻¹ : GL (Fin (m + 2)) (Rg k m)) *ᵥ y) (hinj _ y hy0) ?_ ?_
    · rw [← hτ₁, ← hs, mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul]
      rw [show sig k m * τ₁ * (τ₁⁻¹ * (sig k m)⁻¹) = 1 by group, Units.val_one, one_mulVec]
      exact hgy
    · rw [← hτ₁, ← hs, mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul]
      rw [show τ₁ * sig k m * (τ₁⁻¹ * (sig k m)⁻¹) = c⁻¹ by rw [hc, comm]; group]
      exact h
  have := not_nilpotent c.mul_inv c.inv_mul hgy hα hβ
  unfold IsUnipotent
  rwa [comm, Units.val_mul, Units.val_mul, Units.val_mul, hτ₂, hτ₂']

end main

theorem rat_sq (l : ℚ) : 1 + l * l ≠ 0 :=
  (add_pos_of_pos_of_nonneg one_pos (mul_self_nonneg l)).ne'

/-- **Main result.** For every `n ≥ 2` there are a nonzero associative ring `R` with identity and
`σ ∈ GLₙ(R)` such that `[[σ, τ₁], τ₂]` is not unipotent, whatever the transvections `τ₁, τ₂` are.
Here `[a, b] = a b a⁻¹ b⁻¹`. -/
theorem exists_counterexample (n : ℕ) (hn : 2 ≤ n) :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R) (σ : GL (Fin n) R),
      ∀ τ₁ τ₂ : GL (Fin n) R, IsTransvection τ₁ → IsTransvection τ₂ →
        ¬ IsUnipotent (comm (comm σ τ₁) τ₂) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ⟨Rg ℚ m, inferInstance, inferInstance, sig ℚ m, fun _ _ => not_unipotent rat_sq⟩

/-- The same with the other commutator convention `[a, b] = a⁻¹ b⁻¹ a b`. -/
theorem exists_counterexample' (n : ℕ) (hn : 2 ≤ n) :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R) (σ : GL (Fin n) R),
      ∀ τ₁ τ₂ : GL (Fin n) R, IsTransvection τ₁ → IsTransvection τ₂ →
        ¬ IsUnipotent ((σ⁻¹ * τ₁⁻¹ * σ * τ₁)⁻¹ * τ₂⁻¹ * (σ⁻¹ * τ₁⁻¹ * σ * τ₁) * τ₂) := by
  obtain ⟨R, i1, i2, σ, h⟩ := exists_counterexample n hn
  refine ⟨R, i1, i2, σ⁻¹, fun τ₁ τ₂ h₁ h₂ hu => h τ₁⁻¹ τ₂⁻¹ h₁.inv h₂.inv ?_⟩
  -- `[[σ, τ₁⁻¹], τ₂⁻¹]` is conjugate to the inverse of the given element
  set u := (σ⁻¹⁻¹ * τ₁⁻¹ * σ⁻¹ * τ₁)⁻¹ * τ₂⁻¹ * (σ⁻¹⁻¹ * τ₁⁻¹ * σ⁻¹ * τ₁) * τ₂ with hudef
  set c := comm σ τ₁⁻¹ with hc
  have e : comm c τ₂⁻¹ = c * u⁻¹ * c⁻¹ := by
    have hcc : c = σ⁻¹⁻¹ * τ₁⁻¹ * σ⁻¹ * τ₁ := by rw [hc, comm]; group
    rw [hudef, ← hcc, comm]; group
  rw [e]
  unfold IsUnipotent at hu ⊢
  have cu : (u : Matrix (Fin n) (Fin n) R) * ((u⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1 :=
    u.mul_inv
  have uc : ((u⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * (u : Matrix (Fin n) (Fin n) R) = 1 :=
    u.inv_mul
  have hcomm : Commute ((u : Matrix (Fin n) (Fin n) R) - 1)
      (-((u⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)) := by
    unfold Commute SemiconjBy
    simp only [mul_neg, neg_mul, sub_mul, mul_sub, cu, uc, one_mul, mul_one]; abel
  have hui : IsNilpotent (((u⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) - 1) := by
    have h3 := hcomm.isNilpotent_mul_right hu
    have h4 : ((u : Matrix (Fin n) (Fin n) R) - 1) *
        (-((u⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)) =
        ((u⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) - 1 := by
      rw [mul_neg, sub_mul, cu, one_mul]; abel
    rwa [h4] at h3
  obtain ⟨j, hj⟩ := hui
  refine ⟨j, ?_⟩
  have h5 : ((c * u⁻¹ * c⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) - 1 =
      (c : Matrix (Fin n) (Fin n) R) * (((u⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) - 1) *
        ((c⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) := by
    rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, c.mul_inv]
  rw [h5, Units.conj_pow, hj, mul_zero, zero_mul]

/-- **Problem 10.46 has a negative answer.** -/
theorem problem_10_46_false : ¬ Problem_10_46 := by
  intro h
  obtain ⟨R, i1, i2, σ, hσ⟩ := exists_counterexample 3 (by norm_num)
  obtain ⟨τ₁, τ₂, h1, h2, h3⟩ := h R 3 le_rfl σ
  exact hσ τ₁ τ₂ h1 h2 h3

end Kourovka1046
