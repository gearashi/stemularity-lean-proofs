module

public import Mathlib

@[expose] public section

/-!
# Splitting the determinant of a symmetric Toeplitz matrix of order 20

Writing the last ten indices backwards turns the matrix into `[[B, H], [H, B]]`, so its determinant is
`det (B + H) * det (B - H)`.
-/

namespace Toeplitz20

open Matrix

theorem det_fromBlocks_swap {n : Type*} [Fintype n] [DecidableEq n] (B H : Matrix n n ℤ) :
    (fromBlocks B H H B).det = (B + H).det * (B - H).det := by
  have h1 : (fromBlocks 1 1 0 1 : Matrix (n ⊕ n) (n ⊕ n) ℤ).det = 1 := by
    rw [det_fromBlocks_zero₂₁]; simp
  have h2 : (fromBlocks 1 (-1) 0 1 : Matrix (n ⊕ n) (n ⊕ n) ℤ).det = 1 := by
    rw [det_fromBlocks_zero₂₁]; simp
  have h3 : (fromBlocks 1 1 0 1 : Matrix (n ⊕ n) (n ⊕ n) ℤ) * fromBlocks B H H B *
      fromBlocks 1 (-1) 0 1 = fromBlocks (B + H) 0 H (B - H) := by
    rw [fromBlocks_multiply, fromBlocks_multiply]
    congr 1 <;> simp <;> abel
  calc (fromBlocks B H H B).det
      = ((fromBlocks 1 1 0 1 : Matrix (n ⊕ n) (n ⊕ n) ℤ) * fromBlocks B H H B *
          fromBlocks 1 (-1) 0 1).det := by rw [det_mul, det_mul, h1, h2]; ring
    _ = _ := by rw [h3, det_fromBlocks_zero₁₂]

/-- The first ten indices, then the last ten backwards. -/
def idx : Fin 10 ⊕ Fin 10 → Fin 20 := Sum.elim (fun i => ⟨i, by omega⟩) (fun i => ⟨19 - i, by omega⟩)

theorem idx_bij : Function.Bijective idx := by decide

/-- `|i - j|`, or `0` if the two are equal. -/
def ad (i j : ℕ) : ℕ := (i - j) + (j - i)

/-- The matrix `B ± H` with `B i j = t |i - j|` and `H i j = t (19 - i - j)`. -/
def fac (t : ℕ → ℤ) (s : ℤ) : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j => t (ad i j) + s * t (19 - i - j)

theorem det_toeplitz (t : ℕ → ℤ) :
    (Matrix.of fun i j : Fin 20 => t (ad i j)).det = (fac t 1).det * (fac t (-1)).det := by
  rw [← Matrix.det_submatrix_equiv_self (Equiv.ofBijective idx idx_bij)]
  have : (Matrix.of fun i j : Fin 20 => t (ad i j)).submatrix (Equiv.ofBijective idx idx_bij)
      (Equiv.ofBijective idx idx_bij) =
      fromBlocks (Matrix.of fun i j : Fin 10 => t (ad i j)) (Matrix.of fun i j : Fin 10 => t (19 - i - j))
        (Matrix.of fun i j : Fin 10 => t (19 - i - j)) (Matrix.of fun i j : Fin 10 => t (ad i j)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [submatrix_apply, Equiv.ofBijective_apply, idx, Sum.elim_inl, Sum.elim_inr, of_apply,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, ad] <;>
      congr 1 <;> omega
  rw [this, det_fromBlocks_swap]
  congr 2 <;> ext i j <;> simp [fac, sub_eq_add_neg]

end Toeplitz20
