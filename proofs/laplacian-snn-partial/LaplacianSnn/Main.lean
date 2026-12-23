module

public import LaplacianSnn.Eigensimple
public import LaplacianSnn.Elementary

@[expose] public section

/-!
# The Laplacian `S_{n,n}` conjecture for all orders `n ≥ 32`, and for all but nine orders below 32

Fallat, Kirkland, Molitierno and Neumann conjectured (2005) that for `n ≥ 2` no graph on `n` vertices
has Laplacian spectrum `{0, 1, …, n - 1}`.  Here this is proved for every `n ≥ 32`, following
Section 4 of N. Johnston, "The Laplacian S_{n,n} conjecture is true" (arXiv:2609.26895).
Together with the two classical necessary conditions (`Elementary.lean`) this settles every order
`n ≥ 2` except `8, 9, 12, 16, 20, 21, 24, 25, 28`; for those nine orders the known proofs are finite
computer searches, which are not part of this Lean development.
-/

namespace Snn

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The Laplacian `S_{n,n}` conjecture for `n ≥ 32`**: no graph on `n ≥ 32` vertices has Laplacian
spectrum `{0, 1, …, n - 1}`. -/
theorem not_realizesSnn_of_large (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 32 ≤ Fintype.card V) : ¬ RealizesSnn G := by
  intro h
  obtain ⟨x, y, hx, hy⟩ := eigensimple h (by omega)
  exact no_eigensimple hx hy hn

end Snn

/-- The same statement for graphs on `Fin n`, written out without auxiliary definitions. -/
theorem laplacian_Snn_large (n : ℕ) (hn : 32 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    spectrum ℝ (G.lapMatrix ℝ) ≠ {t : ℝ | ∃ i : ℕ, i < n ∧ t = i} := by
  have h := Snn.not_realizesSnn_of_large G (by simpa using hn)
  unfold Snn.RealizesSnn at h
  simpa using h

/-- Every order `n ≥ 2` except nine: no graph on `n` vertices has Laplacian spectrum
`{0, 1, …, n - 1}`. -/
theorem laplacian_Snn_except_nine (n : ℕ) (hn : 2 ≤ n)
    (h9 : n ∉ ({8, 9, 12, 16, 20, 21, 24, 25, 28} : Finset ℕ)) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    spectrum ℝ (G.lapMatrix ℝ) ≠ {t : ℝ | ∃ i : ℕ, i < n ∧ t = i} := by
  rcases Nat.lt_or_ge n 32 with h32 | h32
  · intro h
    have hr : Snn.RealizesSnn G := by
      unfold Snn.RealizesSnn; simpa using h
    have h1 := Snn.card_mod_four hr
    have h2 := Snn.card_dvd_factorial hr (by simp; omega)
    rw [Fintype.card_fin] at h1 h2
    have key : ∀ m < 32, 2 ≤ m → m ∉ ({8, 9, 12, 16, 20, 21, 24, 25, 28} : Finset ℕ) →
        (m % 4 = 0 ∨ m % 4 = 1) → ¬ m ∣ (m - 1).factorial := by decide +kernel
    exact key n h32 hn h9 h1 h2
  · exact laplacian_Snn_large n h32 G

#print axioms laplacian_Snn_large
#print axioms laplacian_Snn_except_nine
