module

public import Kourovka1046.Red

@[expose] public section

open Finset Matrix

namespace Kourovka1046

variable {k : Type*} [Field k] {m : ℕ}

theorem dot_col (g x : Idx m → Rg k m) (c : Rg k m) :
    g ⬝ᵥ (fun i => x i * c) = (g ⬝ᵥ x) * c := by
  simp [dotProduct, Finset.sum_mul, mul_assoc]

theorem row_dot (f x : Idx m → Rg k m) (c : Rg k m) :
    (fun i => c * f i) ⬝ᵥ x = c * (f ⬝ᵥ x) := by
  simp [dotProduct, Finset.mul_sum, mul_assoc]

theorem mulVec_col (x : Idx m → Rg k m) (c : Rg k m) :
    X k m *ᵥ (fun i => x i * c) = fun i => (X k m *ᵥ x) i * c := by
  funext i; exact dot_col _ _ _

theorem vecMul_row (f : Idx m → Rg k m) (c : Rg k m) :
    (fun i => c * f i) ᵥ* X k m = fun i => c * (f ᵥ* X k m) i := by
  funext i; exact row_dot _ _ _

/-- Row by `X`, then column: move `X` to the column. -/
theorem vecMul_dot (g w : Idx m → Rg k m) : (g ᵥ* X k m) ⬝ᵥ w = g ⬝ᵥ (X k m *ᵥ w) :=
  (dotProduct_mulVec _ _ _).symm

theorem mulVec_ne_zero {w : Idx m → Rg k m} (hw : w ≠ 0) : X k m *ᵥ w ≠ 0 := by
  intro h
  have := mulVec_X_X w
  rw [h, mulVec_zero] at this
  exact hw (neg_eq_zero.1 this.symm)

theorem vecMul_ne_zero {g : Idx m → Rg k m} (hg : g ≠ 0) : g ᵥ* X k m ≠ 0 := by
  intro h
  have := vecMul_X_X g
  rw [h, zero_vecMul] at this
  exact hg (neg_eq_zero.1 this.symm)

theorem isRedR_neg {f : Idx m → Rg k m} : IsRedR (-f) ↔ IsRedR f := by
  simp [IsRedR, neg_vecMul, nrm_neg]

/-- `w` reducible: then `(1 + x f) w` is not reducible. -/
theorem not_red_transv {f x w : Idx m → Rg k m} (hf : ¬ IsRedR f) (hx : ¬ IsRed x)
    (hw : IsRed w) (hw0 : w ≠ 0) :
    ¬ IsRed (w + fun i => x i * (f ⬝ᵥ w)) := by
  obtain ⟨h0, h1⟩ := pair_red hf hw hw0
  have hx0 := ne_zero_of_not_red hx
  unfold IsRed at hw ⊢
  have h2 := nrm_mul_right (mulVec_ne_zero hx0) h0
  rw [nrm_of_not_red hx, h1] at h2
  rw [mulVec_add, mulVec_col, nrm_add_eq (by omega), h2]
  have h3 := nrm_add_le w (fun i => x i * (f ⬝ᵥ w))
  rw [nrm_mul_right hx0 h0, h1] at h3
  have h4 := h3.trans (max_le (c := nrm x + (nrm f + nrm w)) (by omega) le_rfl)
  omega

/-- The norm of the row `g (1 + x f)`, for reducible `g`, multiplied by `X`. -/
theorem nrm_transv_row {f x g : Idx m → Rg k m} (hf : ¬ IsRedR f) (hx : ¬ IsRed x)
    (hg : IsRedR g) (hg0 : g ≠ 0) :
    nrm ((g + fun i => (g ⬝ᵥ x) * f i) ᵥ* X k m) = nrm g + nrm x + nrm f + 1 := by
  obtain ⟨h0, h1⟩ := pair_redR hg hg0 hx
  have hf0 := ne_zero_of_not_redR hf
  unfold IsRedR at hg
  have h2 := nrm_mul_left (vecMul_ne_zero hf0) h0
  rw [nrm_of_not_redR hf, h1] at h2
  rw [add_vecMul, vecMul_row, nrm_add_eq (by omega), h2]
  omega

theorem not_redR_transv {f x g : Idx m → Rg k m} (hf : ¬ IsRedR f) (hx : ¬ IsRed x)
    (hg : IsRedR g) (hg0 : g ≠ 0) :
    ¬ IsRedR (g + fun i => (g ⬝ᵥ x) * f i) := by
  have h := nrm_transv_row hf hx hg hg0
  obtain ⟨h0, h1⟩ := pair_redR hg hg0 hx
  unfold IsRedR
  rw [h]
  have h3 := nrm_add_le g (fun i => (g ⬝ᵥ x) * f i)
  rw [nrm_mul_left (ne_zero_of_not_redR hf) h0, h1] at h3
  have h4 := h3.trans (max_le (c := nrm g + nrm x + nrm f) (by omega) le_rfl)
  omega

theorem transv_col_ne_zero {f x w : Idx m → Rg k m} (hfx : f ⬝ᵥ x = 0) (hw : w ≠ 0) :
    (w + fun i => x i * (f ⬝ᵥ w)) ≠ 0 := by
  intro h
  have h1 := congrArg (fun y => f ⬝ᵥ y) h
  simp only [dotProduct_add, dot_col, hfx, zero_mul, add_zero, dotProduct_zero] at h1
  apply hw
  rw [← h, h1]; funext i; simp

theorem transv_row_ne_zero {f x g : Idx m → Rg k m} (hfx : f ⬝ᵥ x = 0) (hg : g ≠ 0) :
    (g + fun i => (g ⬝ᵥ x) * f i) ≠ 0 := by
  intro h
  have h1 := congrArg (fun y => y ⬝ᵥ x) h
  simp only [add_dotProduct, row_dot, hfx, mul_zero, add_zero, zero_dotProduct] at h1
  apply hg
  rw [← h, h1]; funext i; simp

/-- The descent: the two equations have no solution with `g`, `w` reducible. -/
theorem descent (N : ℕ) : ∀ (f x g w : Idx m → Rg k m), nrm g < N → ¬ IsRedR f → ¬ IsRed x →
    f ⬝ᵥ x = 0 → IsRedR g → g ≠ 0 → IsRed w → w ≠ 0 →
    g ⬝ᵥ (X k m *ᵥ w) + (g ⬝ᵥ (X k m *ᵥ x)) * (f ⬝ᵥ w) = 0 →
    g ⬝ᵥ (X k m *ᵥ w) + (g ⬝ᵥ x) * (f ⬝ᵥ (X k m *ᵥ w)) = 0 → False := by
  induction N with
  | zero => intro f x g w h; omega
  | succ N ih =>
    intro f x g w hN hf hx hfx hg hg0 hw hw0 E1 E2
    obtain ⟨a0, a1⟩ := pair_red hf hw hw0
    obtain ⟨b0, b1⟩ := pair_redR hg hg0 hx
    have c1 := triple_red hg hg0 hw hw0
    -- `g X` is shorter than `g`
    have hg2 : nrm (g ᵥ* X k m) < nrm g := by
      by_contra hlt
      have hr : IsRedR (g ᵥ* X k m) := by
        unfold IsRedR; rw [vecMul_X_X, nrm_neg]; exact not_lt.1 hlt
      obtain ⟨d0, d1⟩ := pair_redR hr (vecMul_ne_zero hg0) hx
      rw [vecMul_dot] at d0 d1
      have h := (deg_mul d0 a0).2
      rw [← neg_eq_of_add_eq_zero_right E1, deg_neg] at h
      omega
    have hw2 : nrm (X k m *ᵥ w) < nrm w := by
      by_contra hlt
      have hr : IsRed (X k m *ᵥ w) := by
        unfold IsRed; rw [mulVec_X_X, nrm_neg]; exact not_lt.1 hlt
      obtain ⟨d0, d1⟩ := pair_red hf hr (mulVec_ne_zero hw0)
      have h := (deg_mul b0 d0).2
      rw [← neg_eq_of_add_eq_zero_right E2, deg_neg] at h
      omega
    have ng2 : ¬ IsRedR (g ᵥ* X k m) := by
      unfold IsRedR; rw [vecMul_X_X, nrm_neg]; omega
    have nw2 : ¬ IsRed (X k m *ᵥ w) := by
      unfold IsRed; rw [mulVec_X_X, nrm_neg]; omega
    set g2 := g ᵥ* X k m with hg2d
    set w2 := X k m *ᵥ w with hw2d
    set g3 := g2 + fun i => (g2 ⬝ᵥ x) * f i with hg3d
    set w3 := w2 + fun i => x i * (f ⬝ᵥ w2) with hw3d
    have F1 : g2 ⬝ᵥ (X k m *ᵥ w3) = 0 := by
      rw [hw3d, mulVec_add, mulVec_col, dotProduct_add, dot_col, hg2d, vecMul_dot, vecMul_dot,
        mulVec_X_X, mulVec_X_X, dotProduct_neg, dotProduct_neg, neg_mul, ← neg_add, E2, neg_zero]
    have F2 : g3 ⬝ᵥ (X k m *ᵥ w2) = 0 := by
      rw [hg3d, add_dotProduct, row_dot, hw2d, mulVec_X_X, dotProduct_neg, dotProduct_neg, mul_neg,
        ← neg_add, hg2d, vecMul_dot, vecMul_dot, E1, neg_zero]
    have rw3 : IsRed w3 := by
      by_contra h; exact triple_ne_zero ng2 h F1
    have rg3 : IsRedR g3 := by
      by_contra h; exact triple_ne_zero h nw2 F2
    have g30 : g3 ≠ 0 := transv_row_ne_zero hfx (vecMul_ne_zero hg0)
    have w30 : w3 ≠ 0 := transv_col_ne_zero hfx (mulVec_ne_zero hw0)
    have e1 : g3 ⬝ᵥ x = g2 ⬝ᵥ x := by
      rw [hg3d, add_dotProduct, row_dot, hfx, mul_zero, add_zero]
    have e2 : f ⬝ᵥ w3 = f ⬝ᵥ w2 := by
      rw [hw3d, dotProduct_add, dot_col, hfx, zero_mul, add_zero]
    have nf : ¬ IsRedR (-f) := by rwa [isRedR_neg]
    have hlen : nrm g3 < nrm g := by
      have h := nrm_transv_row nf hx rg3 g30
      have h2 : (g3 + fun i => (g3 ⬝ᵥ x) * (-f) i) = g2 := by
        funext i
        simp only [Pi.add_apply, e1, Pi.neg_apply]
        simp only [hg3d, Pi.add_apply]
        rw [mul_neg]; abel
      rw [h2, hg2d, vecMul_X_X, nrm_neg] at h
      omega
    refine ih (-f) x g3 w3 (by omega) nf hx (by rw [neg_dotProduct, hfx, neg_zero]) rg3 g30 rw3 w30
      ?_ ?_
    · rw [neg_dotProduct, e2, hw3d, mulVec_add, mulVec_col, dotProduct_add, dot_col, F2]
      rw [zero_add, mul_neg]; abel
    · rw [neg_dotProduct, e1, hg3d, add_dotProduct, row_dot, F1]
      rw [zero_add, mul_neg]; abel

/-- The two equations have no solution when `f` and `x` are not reducible. -/
theorem key_not_red {f x g w : Idx m → Rg k m} (hf : ¬ IsRedR f) (hx : ¬ IsRed x)
    (hfx : f ⬝ᵥ x = 0) (hg0 : g ≠ 0) (hw0 : w ≠ 0)
    (E1 : g ⬝ᵥ (X k m *ᵥ w) + (g ⬝ᵥ (X k m *ᵥ x)) * (f ⬝ᵥ w) = 0)
    (E2 : g ⬝ᵥ (X k m *ᵥ w) + (g ⬝ᵥ x) * (f ⬝ᵥ (X k m *ᵥ w)) = 0) : False := by
  set g' := g + fun i => (g ⬝ᵥ x) * f i with hg'
  set w' := w + fun i => x i * (f ⬝ᵥ w) with hw'
  have F1 : g ⬝ᵥ (X k m *ᵥ w') = 0 := by
    rw [hw', mulVec_add, mulVec_col, dotProduct_add, dot_col, E1]
  have F2 : g' ⬝ᵥ (X k m *ᵥ w) = 0 := by
    rw [hg', add_dotProduct, row_dot, E2]
  by_cases hg : IsRedR g
  · by_cases hw : IsRed w
    · exact descent _ f x g w (Nat.lt_succ_self _) hf hx hfx hg hg0 hw hw0 E1 E2
    · exact triple_ne_zero (not_redR_transv hf hx hg hg0) hw F2
  · by_cases hw : IsRed w
    · exact triple_ne_zero hg (not_red_transv hf hx hw hw0) F1
    · have rw' : IsRed w' := by by_contra h; exact triple_ne_zero hg h F1
      have rg' : IsRedR g' := by by_contra h; exact triple_ne_zero h hw F2
      have e1 : g' ⬝ᵥ x = g ⬝ᵥ x := by
        rw [hg', add_dotProduct, row_dot, hfx, mul_zero, add_zero]
      have e2 : f ⬝ᵥ w' = f ⬝ᵥ w := by
        rw [hw', dotProduct_add, dot_col, hfx, zero_mul, add_zero]
      refine descent _ (-f) x g' w' (Nat.lt_succ_self _) (by rwa [isRedR_neg]) hx
        (by rw [neg_dotProduct, hfx, neg_zero]) rg' (transv_row_ne_zero hfx hg0) rw'
        (transv_col_ne_zero hfx hw0) ?_ ?_
      · rw [neg_dotProduct, e2, hw', mulVec_add, mulVec_col, dotProduct_add, dot_col, F2]
        rw [zero_add, mul_neg]; abel
      · rw [neg_dotProduct, e1, hg', add_dotProduct, row_dot, F1]
        rw [zero_add, mul_neg]; abel

theorem dot_smulr (g w : Idx m → Rg k m) (c : k) : g ⬝ᵥ (c • w) = c • (g ⬝ᵥ w) := by
  simp [dotProduct, Finset.smul_sum]

theorem smul_dotl (g w : Idx m → Rg k m) (c : k) : (c • g) ⬝ᵥ w = c • (g ⬝ᵥ w) := by
  simp [dotProduct, Finset.smul_sum]

theorem mulVec_smulk (w : Idx m → Rg k m) (c : k) : X k m *ᵥ (c • w) = c • (X k m *ᵥ w) := by
  funext i; exact dot_smulr _ _ _

/-- `(a (X + l)) ((X - l) b) = -(1 + l²) (a b)`. -/
theorem conj_pair (a b : Idx m → Rg k m) (l : k) :
    (a ᵥ* X k m + l • a) ⬝ᵥ (X k m *ᵥ b - l • b) = (-(1 + l * l)) • (a ⬝ᵥ b) := by
  simp only [add_dotProduct, dotProduct_sub, vecMul_dot, mulVec_X_X, dot_smulr, smul_dotl,
    dotProduct_neg]
  module

/-- **Key statement.** In the ring generated by the entries of a matrix `X` with `X * X = -1`,
for nonzero `x, f` with `f x = 0` and nonzero `g, w`, the elements `g X T w` and `g T X w`,
with `T = 1 + x f`, are not both zero. -/
theorem key (hk : ∀ l : k, 1 + l * l ≠ 0) (N : ℕ) : ∀ {f x g w : Idx m → Rg k m}, nrm f < N →
    f ≠ 0 → x ≠ 0 → f ⬝ᵥ x = 0 → g ≠ 0 → w ≠ 0 →
    g ⬝ᵥ (X k m *ᵥ w) + (g ⬝ᵥ (X k m *ᵥ x)) * (f ⬝ᵥ w) = 0 →
    g ⬝ᵥ (X k m *ᵥ w) + (g ⬝ᵥ x) * (f ⬝ᵥ (X k m *ᵥ w)) = 0 → False := by
  induction N with
  | zero => intro f x g w h; omega
  | succ N ih =>
    intro f x g w hN hf0 hx0 hfx hg0 hw0 E1 E2
    by_cases hf : IsRedR f
    · by_cases hx : IsRed x
      · obtain ⟨l, hl⟩ := shrink hf hf0 hx hx0 hfx
        set μ : k := -(1 + l * l) with hμ
        have hμ0 : μ ≠ 0 := neg_ne_zero.2 (hk l)
        have colne : ∀ b : Idx m → Rg k m, b ≠ 0 → X k m *ᵥ b - l • b ≠ 0 := by
          intro b hb h
          obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
          have h1 := conj_pair (Pi.single i 1) b l
          rw [h, dotProduct_zero, single_one_dotProduct] at h1
          exact smul_ne_zero hμ0 hi h1.symm
        have rowne : ∀ a : Idx m → Rg k m, a ≠ 0 → a ᵥ* X k m + l • a ≠ 0 := by
          intro a ha h
          obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
          have h1 := conj_pair a (Pi.single i 1) l
          rw [h, zero_dotProduct, dotProduct_single_one] at h1
          exact smul_ne_zero hμ0 hi h1.symm
        have comm : ∀ b : Idx m → Rg k m, X k m *ᵥ (X k m *ᵥ b - l • b) =
            X k m *ᵥ (X k m *ᵥ b) - l • (X k m *ᵥ b) := by
          intro b; rw [mulVec_sub, mulVec_smulk]
        refine ih (f := f ᵥ* X k m + l • f) (x := μ⁻¹ • (X k m *ᵥ x - l • x))
          (g := g ᵥ* X k m + l • g) (w := X k m *ᵥ w - l • w) (by omega) (rowne f hf0)
          (smul_ne_zero (inv_ne_zero hμ0) (colne x hx0)) ?_ (rowne g hg0) (colne w hw0) ?_ ?_
        · rw [dot_smulr, conj_pair, hfx, smul_zero, smul_zero]
        · rw [mulVec_smulk, comm, comm, dot_smulr, conj_pair, conj_pair, conj_pair, ← hμ, smul_smul,
            inv_mul_cancel₀ hμ0, one_smul, mul_smul_comm, ← smul_add, E1, smul_zero]
        · rw [comm, dot_smulr, conj_pair, conj_pair, conj_pair, ← hμ, smul_smul,
            inv_mul_cancel₀ hμ0, one_smul, mul_smul_comm, ← smul_add, E2, smul_zero]
      · exact (pair_redR hf hf0 hx).1 hfx
    · by_cases hx : IsRed x
      · exact (pair_red hf hx hx0).1 hfx
      · exact key_not_red hf hx hfx hg0 hw0 E1 E2

end Kourovka1046
