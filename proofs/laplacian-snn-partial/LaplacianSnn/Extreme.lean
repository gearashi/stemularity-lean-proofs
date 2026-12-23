module

public import LaplacianSnn.Compare

@[expose] public section

/-!
# The inequality from the four extreme vertices (Lemma 4.14)
-/

open Finset

set_option linter.unusedSectionVars false

namespace Snn

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- the polynomial upper bound for one rational term of `κ` (Appendix B.1) -/
noncomputable def zeta (η a b : ℝ) : ℝ := (a - η * b) ^ 2 + ((1 - 2 * a) * b + η) ^ 2 / 30

/-- polynomial lower bound for `κ(X, Y)` with four free parameters -/
noncomputable def kk (η₁ η₂ η₃ η₄ X Y : ℝ) : ℝ :=
  1 - 4 * X * (1 - X) * Y * (1 - Y) - zeta η₁ X Y - zeta η₂ (1 - X) (1 - Y)
    - zeta η₃ (1 - Y) X - zeta η₄ Y (1 - X)

set_option maxHeartbeats 400000 in
/-- Lemma 4.14 in terms of `X = x p / (x p - x s)` and `Y = y q / (y q - y r)` -/
lemma extreme {x y : V → ℝ} (hx : One G x) (hy : One Gᶜ y) (hn : 32 ≤ Fintype.card V)
    {p q r s : V} (h : Conf G x y p q r s) (η₁ η₂ η₃ η₄ : ℝ) :
    1 ≤ (x p - x s) ^ 2 + (y q - y r) ^ 2 - (x p - x s) ^ 2 * (y q - y r) ^ 2 *
      kk η₁ η₂ η₃ η₄ (x p / (x p - x s)) (y q / (y q - y r)) := by
  have hn' : (32 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hEx : Eig G x := hx.eig
  have hEy : Eig Gᶜ y := hy.eig
  have hp := h.fx.pos
  have hs := h.fx.neg
  have hq := h.fy.pos
  have hr := h.fy.neg
  have hps := h.fx.ne
  have hqr := h.fy.ne
  have hpr : p ≠ r := fun e => h.fx.nadj (e ▸ h.rs)
  have hqs : q ≠ s := fun e => h.fx.nadj (e ▸ h.pq)
  have hGpr : Gᶜ.Adj p r := by
    rw [SimpleGraph.compl_adj]; exact ⟨hpr, fun e => h.fx.ncom r e h.rs.symm⟩
  have hGqs : Gᶜ.Adj q s := by
    rw [SimpleGraph.compl_adj]; exact ⟨hqs, fun e => h.fx.ncom q h.pq e.symm⟩
  -- signs (12)
  have hxq0 := nbr_max hEx h.fx.max h.pq
  have hxr0 := nbr_min hEx h.fx.min h.rs.symm
  have hys0 := nbr_max hEy h.fy.max hGqs
  have hyp0 := nbr_min hEy h.fy.min hGpr.symm
  have hxq1 := h.fx.max q
  have hxr1 := h.fx.min r
  have hys1 := h.fy.max s
  have hyp1 := h.fy.min p
  have hid := ident hx hy (by omega) ((x p - x s) ^ 2) ((y q - y r) ^ 2)
  have hRx := diff_sq_le h.fx.max h.fx.min
  have hRy := diff_sq_le h.fy.max h.fy.min
  have hE1 := EE_two (G := G) (x := x) hRy h.pq h.rs.symm hps hpr hqs hqr
  have hE2 := EE_two (G := Gᶜ) (x := y) hRx hGpr hGqs h.pq.ne hps hqr.symm h.rs.ne
  have hsum : x p ^ 2 * y p ^ 2 + x q ^ 2 * y q ^ 2 + x r ^ 2 * y r ^ 2 + x s ^ 2 * y s ^ 2
      ≤ ∑ v, x v ^ 2 * y v ^ 2 := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ ({p, q, r, s} : Finset V))
      (f := fun v => x v ^ 2 * y v ^ 2) fun v _ _ => by positivity
    rw [Finset.sum_insert (by simp [h.pq.ne, hpr, hps]), Finset.sum_insert (by simp [hqr, hqs]),
      Finset.sum_pair h.rs.ne] at this
    linarith
  set ρ := x p - x s with hρ
  set σ := y q - y r with hσ
  have hρ0 : 0 < ρ := by linarith
  have hσ0 : 0 < σ := by linarith
  obtain ⟨X, hX⟩ : ∃ X, X = x p / ρ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = y q / σ := ⟨_, rfl⟩
  obtain ⟨z₁, hz₁⟩ : ∃ z, z = x q / ρ := ⟨_, rfl⟩
  obtain ⟨z₂, hz₂⟩ : ∃ z, z = - x r / ρ := ⟨_, rfl⟩
  obtain ⟨z₃, hz₃⟩ : ∃ z, z = - y p / σ := ⟨_, rfl⟩
  obtain ⟨z₄, hz₄⟩ : ∃ z, z = y s / σ := ⟨_, rfl⟩
  rw [← hX, ← hY]
  have e1 : x p = ρ * X := by rw [hX]; field_simp
  have e2 : x s = - (ρ * (1 - X)) := by rw [mul_sub, ← e1]; linarith
  have e3 : y q = σ * Y := by rw [hY]; field_simp
  have e4 : y r = - (σ * (1 - Y)) := by rw [mul_sub, ← e3]; linarith
  have e5 : x q = ρ * z₁ := by rw [hz₁]; field_simp
  have e6 : x r = - (ρ * z₂) := by rw [hz₂]; field_simp
  have e7 : y p = - (σ * z₃) := by rw [hz₃]; field_simp
  have e8 : y s = σ * z₄ := by rw [hz₄]; field_simp
  have b1 : 0 ≤ z₁ ∧ z₁ ≤ X := by
    rw [hz₁, hX]; exact ⟨by positivity, by gcongr⟩
  have b2 : 0 ≤ z₂ ∧ z₂ ≤ 1 - X := by
    constructor
    · rw [hz₂]; exact div_nonneg (by linarith) hρ0.le
    · rw [e6, e2] at hxr1; exact le_of_mul_le_mul_left (by linarith) hρ0
  have b3 : 0 ≤ z₃ ∧ z₃ ≤ 1 - Y := by
    constructor
    · rw [hz₃]; exact div_nonneg (by linarith) hσ0.le
    · rw [e7, e4] at hyp1; exact le_of_mul_le_mul_left (by linarith) hσ0
  have b4 : 0 ≤ z₄ ∧ z₄ ≤ Y := by
    rw [hz₄, hY]; exact ⟨by positivity, by gcongr⟩
  clear hX hY hz₁ hz₂ hz₃ hz₄
  set S₀ := ∑ v, x v ^ 2 * y v ^ 2 with hSdef
  have hSn : 32 * (x p ^ 2 * y p ^ 2 + x q ^ 2 * y q ^ 2 + x r ^ 2 * y r ^ 2 + x s ^ 2 * y s ^ 2)
      ≤ Fintype.card V * S₀ := by
    have h0 : 0 ≤ x p ^ 2 * y p ^ 2 + x q ^ 2 * y q ^ 2 + x r ^ 2 * y r ^ 2 + x s ^ 2 * y s ^ 2 := by
      positivity
    exact mul_le_mul hn' hsum h0 (by positivity)
  rw [e1, e2, e3, e4, e5, e6, e7, e8] at hSn
  rw [e1, e3, e5, e7, e2, e4, e6, e8] at hE1
  rw [e1, e3, e5, e7, e2, e4, e6, e8] at hE2
  -- dropped products and squares
  have d1 : 0 ≤ (z₁ * (2 * X - z₁)) * (z₃ * (2 * Y + z₃)) := by
    have := b1.1; have := b1.2; have := b3.1; have := b4.1.trans b4.2
    exact mul_nonneg (mul_nonneg b1.1 (by linarith)) (mul_nonneg b3.1 (by linarith))
  have d2 : 0 ≤ (z₂ * (2 * (1 - X) - z₂)) * (z₄ * (2 * (1 - Y) + z₄)) :=
    mul_nonneg (mul_nonneg b2.1 (by linarith [b2.1, b2.2]))
      (mul_nonneg b4.1 (by linarith [b4.1, b3.1, b3.2]))
  have d3 : 0 ≤ (z₃ * (2 * (1 - Y) - z₃)) * (z₂ * (2 * X + z₂)) :=
    mul_nonneg (mul_nonneg b3.1 (by linarith [b3.1, b3.2]))
      (mul_nonneg b2.1 (by linarith [b1.1, b1.2, b2.1]))
  have d4 : 0 ≤ (z₄ * (2 * Y - z₄)) * (z₁ * (2 * (1 - X) + z₁)) :=
    mul_nonneg (mul_nonneg b4.1 (by linarith [b4.1, b4.2]))
      (mul_nonneg b1.1 (by linarith [b1.1, b2.1, b2.2]))
  have key : (ρ * X - ρ * z₁) ^ 2 * (σ ^ 2 - (-(σ * z₃) - σ * Y) ^ 2)
      + (-(ρ * (1 - X)) - -(ρ * z₂)) ^ 2 * (σ ^ 2 - (σ * z₄ - -(σ * (1 - Y))) ^ 2)
      + ((-(σ * z₃) - -(σ * (1 - Y))) ^ 2 * (ρ ^ 2 - (ρ * X - -(ρ * z₂)) ^ 2)
      + (σ * Y - σ * z₄) ^ 2 * (ρ ^ 2 - (ρ * z₁ - -(ρ * (1 - X))) ^ 2))
      + 32 * ((ρ * X) ^ 2 * (-(σ * z₃)) ^ 2 + (ρ * z₁) ^ 2 * (σ * Y) ^ 2
        + (-(ρ * z₂)) ^ 2 * (-(σ * (1 - Y))) ^ 2 + (-(ρ * (1 - X))) ^ 2 * (σ * z₄) ^ 2)
      - ρ ^ 2 * σ ^ 2 * kk η₁ η₂ η₃ η₄ X Y
      = ρ ^ 2 * σ ^ 2 * ((z₁ * (2 * X - z₁)) * (z₃ * (2 * Y + z₃))
        + (z₂ * (2 * (1 - X) - z₂)) * (z₄ * (2 * (1 - Y) + z₄))
        + (z₃ * (2 * (1 - Y) - z₃)) * (z₂ * (2 * X + z₂))
        + (z₄ * (2 * Y - z₄)) * (z₁ * (2 * (1 - X) + z₁))
        + ((z₁ - (X - η₁ * Y)) ^ 2 + 30 * (Y * z₁ - ((1 - 2 * X) * Y + η₁) / 30) ^ 2)
        + ((z₂ - ((1 - X) - η₂ * (1 - Y))) ^ 2
          + 30 * ((1 - Y) * z₂ - ((1 - 2 * (1 - X)) * (1 - Y) + η₂) / 30) ^ 2)
        + ((z₃ - ((1 - Y) - η₃ * X)) ^ 2 + 30 * (X * z₃ - ((1 - 2 * (1 - Y)) * X + η₃) / 30) ^ 2)
        + ((z₄ - (Y - η₄ * (1 - X))) ^ 2
          + 30 * ((1 - X) * z₄ - ((1 - 2 * Y) * (1 - X) + η₄) / 30) ^ 2)) := by
    unfold kk zeta; ring
  have hpos : 0 ≤ ρ ^ 2 * σ ^ 2 * ((z₁ * (2 * X - z₁)) * (z₃ * (2 * Y + z₃))
        + (z₂ * (2 * (1 - X) - z₂)) * (z₄ * (2 * (1 - Y) + z₄))
        + (z₃ * (2 * (1 - Y) - z₃)) * (z₂ * (2 * X + z₂))
        + (z₄ * (2 * Y - z₄)) * (z₁ * (2 * (1 - X) + z₁))
        + ((z₁ - (X - η₁ * Y)) ^ 2 + 30 * (Y * z₁ - ((1 - 2 * X) * Y + η₁) / 30) ^ 2)
        + ((z₂ - ((1 - X) - η₂ * (1 - Y))) ^ 2
          + 30 * ((1 - Y) * z₂ - ((1 - 2 * (1 - X)) * (1 - Y) + η₂) / 30) ^ 2)
        + ((z₃ - ((1 - Y) - η₃ * X)) ^ 2 + 30 * (X * z₃ - ((1 - 2 * (1 - Y)) * X + η₃) / 30) ^ 2)
        + ((z₄ - (Y - η₄ * (1 - X))) ^ 2
          + 30 * ((1 - X) * z₄ - ((1 - 2 * Y) * (1 - X) + η₄) / 30) ^ 2)) := by positivity
  rw [← key] at hpos
  linarith [hE1, hE2, hSn, hid, hpos]

end Snn
