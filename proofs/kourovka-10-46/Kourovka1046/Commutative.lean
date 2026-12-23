module

public import Kourovka1046.Main

@[expose] public section

/-!
# Problem 10.46 over commutative rings

Over a nonzero commutative ring the answer is positive, in the strongest form: `τ₁, τ₂` can be
chosen with `[[σ, τ₁], τ₂] = 1`. (Chinyere, arXiv:2609.17006v2, Theorem 2.9; for fields Muliarchyk,
Proposition 5.1.)
-/

open Finset Matrix

namespace Kourovka1046

/-- The matrix `1 + x f` with `f x = 0`, as an element of `GL`. -/
def tv {R : Type*} [Ring R] {n : ℕ} (x f : Fin n → R) (h : f ⬝ᵥ x = 0) : GL (Fin n) R :=
  ⟨1 + vecMulVec x f, 1 - vecMulVec x f,
    by have := vecMulVec_sq h; rw [add_mul, mul_sub, mul_sub, this]; simp,
    by have := vecMulVec_sq h; rw [sub_mul, mul_add, mul_add, this]; simp⟩

theorem commutative_case (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) (hn : 3 ≤ n)
    (σ : GL (Fin n) R) : ∃ τ₁ τ₂ : GL (Fin n) R, IsTransvection τ₁ ∧ IsTransvection τ₂ ∧
      comm (comm σ τ₁) τ₂ = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  set S : Matrix (Fin (m + 3)) (Fin (m + 3)) R := σ.val with hS
  set T : Matrix (Fin (m + 3)) (Fin (m + 3)) R := (σ⁻¹).val with hT
  have hTS : T * S = 1 := σ.inv_mul
  have hST : S * T = 1 := σ.mul_inv
  set x : Fin (m + 3) → R := Pi.single 0 1 with hx
  set u := S *ᵥ x with hu
  have h2 : 2 % (m + 3) = 2 := Nat.mod_eq_of_lt (by omega)
  have h12 : (1 : Fin (m + 3)) ≠ 2 := by simp [Fin.ext_iff, h2]
  have h20 : (2 : Fin (m + 3)) ≠ 0 := by simp [Fin.ext_iff, h2]
  have h10 : (1 : Fin (m + 3)) ≠ 0 := by simp
  obtain ⟨f, hf0, hfx, hfu⟩ : ∃ f : Fin (m + 3) → R, f ≠ 0 ∧ f ⬝ᵥ x = 0 ∧ f ⬝ᵥ u = 0 := by
    by_cases h : u 1 = 0 ∧ u 2 = 0
    · refine ⟨Pi.single 1 1, by simp, by simp [hx], by simp [h.1]⟩
    · refine ⟨Pi.single 1 (u 2) - Pi.single 2 (u 1), ?_, by simp [hx, h20], by
        simp [sub_dotProduct, mul_comm]⟩
      intro h0
      have e1 := congrFun h0 1
      have e2 := congrFun h0 2
      simp [h12, h12.symm] at e1 e2
      exact h ⟨e2, e1⟩
  have hxi : T *ᵥ u = x := by rw [hu, mulVec_mulVec, hTS, one_mulVec]
  have ne : ∀ (y : Fin (m + 3) → R) (h : f ⬝ᵥ y = 0), vecMulVec y f ≠ 0 → tv y f h ≠ 1 := by
    intro y h h1 h2
    apply h1
    have := congrArg (fun g : GL (Fin (m + 3)) R => (g : Matrix (Fin (m + 3)) (Fin (m + 3)) R)) h2
    simpa [tv] using this
  have hx1 : vecMulVec x f ≠ 0 := by
    intro h; apply hf0; funext j
    have := congrFun (congrFun h 0) j
    simpa [vecMulVec, hx] using this
  have hu1 : vecMulVec u f ≠ 0 := by
    intro h; apply hx1
    rw [← hxi, ← mul_vecMulVec, h, mul_zero]
  refine ⟨tv x f hfx, tv u f hfu, ⟨x, f, hfx, ne x hfx hx1, rfl⟩, ⟨u, f, hfu, ne u hfu hu1, rfl⟩, ?_⟩
  have key : Commute (comm σ (tv x f hfx)) (tv u f hfu) := by
    have e1 : ∀ (a b : Fin (m + 3) → R), vecMulVec a f * vecMulVec b f =
        (f ⬝ᵥ b) • vecMulVec a f := by
      intro a b; rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
    have hc1 : Commute (σ * tv x f hfx * σ⁻¹) (tv u f hfu) := by
      apply Units.ext
      have h1 : ((σ * tv x f hfx * σ⁻¹ : GL (Fin (m + 3)) R) : Matrix (Fin (m + 3)) (Fin (m + 3)) R) =
          1 + vecMulVec u (f ᵥ* T) := by
        change S * (1 + vecMulVec x f) * T = _
        rw [mul_add, mul_one, add_mul, hST, mul_vecMulVec, vecMulVec_mul]
      have h2 : (f ᵥ* T) ⬝ᵥ u = 0 := by rw [← dotProduct_mulVec, hxi, hfx]
      change ((σ * tv x f hfx * σ⁻¹ : GL (Fin (m + 3)) R) : Matrix (Fin (m + 3)) (Fin (m + 3)) R) * (1 + vecMulVec u f) =
        (1 + vecMulVec u f) * ((σ * tv x f hfx * σ⁻¹ : GL (Fin (m + 3)) R) : Matrix (Fin (m + 3)) (Fin (m + 3)) R)
      rw [h1]
      have h3 : vecMulVec u (f ᵥ* T) * vecMulVec u f = 0 := by
        rw [vecMulVec_mul_vecMulVec, h2, zero_smul]; ext; simp [vecMulVec]
      have h4 : vecMulVec u f * vecMulVec u (f ᵥ* T) = 0 := by
        rw [vecMulVec_mul_vecMulVec, hfu, zero_smul]; ext; simp [vecMulVec]
      simp only [mul_add, add_mul, one_mul, mul_one, h3, h4]; abel
    have hc2 : Commute (tv x f hfx) (tv u f hfu) := by
      apply Units.ext
      change (1 + vecMulVec x f) * (1 + vecMulVec u f) = (1 + vecMulVec u f) * (1 + vecMulVec x f)
      simp only [mul_add, add_mul, one_mul, mul_one, e1, hfx, hfu, zero_smul]; abel
    exact hc1.mul_left hc2.inv_left
  unfold comm at key ⊢
  rw [key.eq]; group

end Kourovka1046
