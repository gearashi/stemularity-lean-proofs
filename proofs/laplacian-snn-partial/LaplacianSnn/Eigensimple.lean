module

public import LaplacianSnn.Numeric
public import LaplacianSnn.Star

@[expose] public section

/-!
# There are no eigensimple graphs on 32 or more vertices (Theorem 4.2)
-/

open Finset

set_option linter.unusedSectionVars false

namespace Snn

lemma kk_rot (a b c d X Y : ℝ) : kk a b c d X Y = kk c d b a (1 - Y) X := by
  unfold kk zeta; ring

lemma kk_le_one {a b c d X Y : ℝ} (h1 : 0 ≤ X) (h2 : X ≤ 1) (h3 : 0 ≤ Y) (h4 : Y ≤ 1) :
    kk a b c d X Y ≤ 1 := by
  have h5 : 0 ≤ X * (1 - X) * (Y * (1 - Y)) :=
    mul_nonneg (mul_nonneg h1 (by linarith)) (mul_nonneg h3 (by linarith))
  have hz : ∀ η a b, 0 ≤ zeta η a b := fun η a b => by unfold zeta; positivity
  unfold kk
  linarith [hz a X Y, hz b (1 - X) (1 - Y), hz c (1 - Y) X, hz d Y (1 - X)]

/-- `K` may be used for `κ` -/
def Adm (rx ry K : ℝ) : Prop := K ≤ 1 ∧ 1 ≤ rx + ry - rx * ry * K

lemma Adm.mix {rx ry K₁ K₂ : ℝ} (h1 : Adm rx ry K₁) (h2 : Adm rx ry K₂) :
    Adm rx ry (19 / 32 * K₁ + 13 / 32 * K₂) :=
  ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

lemma Adm.symm {rx ry K : ℝ} (h : Adm rx ry K) : Adm ry rx K :=
  ⟨h.1, by linarith [h.2]⟩

/-- the conclusion of Lemma 4.14 -/
def PP (rx ry X Y : ℝ) : Prop := ∀ a b c d, 1 ≤ rx + ry - rx * ry * kk a b c d X Y

lemma PP.adm {rx ry X Y : ℝ} (h : PP rx ry X Y) (hx : 0 < rx) (hy : 0 < ry) (hX0 : 0 ≤ X)
    (hX1 : X ≤ 1) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1) {K : ℝ}
    (h1 : ∃ a b c d, K ≤ kk a b c d (min X (1 - X)) (min Y (1 - Y)))
    (h2 : ∃ a b c d, K ≤ kk a b c d (min Y (1 - Y)) (min X (1 - X))) : Adm rx ry K := by
  have key : ∃ a b c d, K ≤ kk a b c d X Y := by
    rcases le_total X (1 - X) with hX | hX <;> rcases le_total Y (1 - Y) with hY | hY
    · rw [min_eq_left hX, min_eq_left hY] at h1; exact h1
    · rw [min_eq_left hX, min_eq_right hY] at h2
      obtain ⟨a, b, c, d, h⟩ := h2
      exact ⟨d, c, a, b, by rw [kk_rot]; exact h⟩
    · rw [min_eq_right hX, min_eq_left hY] at h2
      obtain ⟨a, b, c, d, h⟩ := h2
      refine ⟨c, d, b, a, ?_⟩
      rwa [kk_rot a b c d Y (1 - X), sub_sub_cancel] at h
    · rw [min_eq_right hX, min_eq_right hY] at h1
      obtain ⟨a, b, c, d, h⟩ := h1
      exact ⟨b, a, d, c, by rw [kk_rot, kk_rot]; exact h⟩
  obtain ⟨a, b, c, d, hK⟩ := key
  refine ⟨hK.trans (kk_le_one hX0 hX1 hY0 hY1), ?_⟩
  have := h a b c d
  have := mul_le_mul_of_nonneg_left hK (mul_pos hx hy).le
  linarith

/-- Lemma 4.8 -/
lemma RR_ge_one {h t : ℝ} (h0 : 0 < h) (h1 : h ≤ 5 / 13) : 1 ≤ RR h t := by
  unfold RR
  have : 13 / 5 * t ^ 2 ≤ t ^ 2 / h := by
    rw [le_div_iff₀ h0]; nlinarith [sq_nonneg t]
  nlinarith [sq_nonneg (t - 1 / 2)]

lemma claim1 {rx ry A B K : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hx : 0 < rx) (hy : 0 < ry)
    (h1 : rx * A ≤ 1) (h2 : ry * B ≤ 1) (hK : Adm rx ry K) : A * B ≤ A + B - K := by
  obtain ⟨hK1, h⟩ := hK
  have hAB : 0 < A * B := by positivity
  have h3 := mul_le_mul_of_nonneg_left h hAB.le
  set u := 1 - rx * A with hu
  set v := 1 - ry * B with hv
  have hu0 : 0 ≤ u := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hu1 : u ≤ 1 := by have : 0 < rx * A := by positivity
                         linarith
  have hv1 : v ≤ 1 := by have : 0 < ry * B := by positivity
                         linarith
  have h4 : A * B * (rx + ry - rx * ry * K) = (1 - u) * B + (1 - v) * A - (1 - u) * (1 - v) * K := by
    rw [hu, hv]; ring
  rw [h4] at h3
  have h5 : (u + v - u * v) * K ≤ u + v - u * v := by
    have : 0 ≤ u + v - u * v := by nlinarith
    nlinarith
  have h6 : 0 ≤ u * v := mul_nonneg hu0 hv0
  nlinarith [mul_nonneg hu0 (sub_nonneg.2 hB), mul_nonneg hv0 (sub_nonneg.2 hA)]

lemma claim2 {rx ry A B S T c : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (h1 : rx * A ≤ 1) (h2 : ry * B ≤ 1) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (h : 1 ≤ S * rx + T * ry + c) : (1 - c) * (A * B) ≤ S * B + T * A := by
  have hAB : 0 < A * B := by positivity
  have h3 := mul_le_mul_of_nonneg_left h hAB.le
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ S * B)
  have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ T * A)
  linarith

lemma KA_adm {rx ry X Y : ℝ} (h : PP rx ry X Y) (hx : 0 < rx) (hy : 0 < ry) (hX0 : 0 ≤ X)
    (hX1 : X ≤ 1) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1) :
    Adm rx ry (KA (min X (1 - X)) (min Y (1 - Y))) := by
  have hy2 : min Y (1 - Y) ≤ 1 / 2 := by
    rcases le_total Y (1 - Y) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  obtain ⟨h1, a, b, c, d, h2⟩ := KA_le (min X (1 - X)) (min Y (1 - Y)) hy2
  refine h.adm hx hy hX0 hX1 hY0 hY1 h1 ⟨c, d, b, a, ?_⟩
  rw [kk_rot] at h2
  convert h2 using 2; ring

lemma PP.swap {rx ry X Y : ℝ} (h : PP rx ry X Y) : PP ry rx (1 - Y) X := by
  intro a b c d
  have := h d c a b
  rw [kk_rot] at this
  linarith

lemma min_flip (Y : ℝ) : min (1 - Y) (1 - (1 - Y)) = min Y (1 - Y) := by
  rw [min_comm]; congr 1; ring

/-- Case 1 of the proof of Theorem 4.2 -/
lemma caseA {rx ry X Y : ℝ} (h : PP rx ry X Y) (hx : 0 < rx) (hy : 0 < ry) (hX0 : 0 ≤ X)
    (hX1 : X ≤ 1) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1) (h1 : rx * RR (7 / 43) (min X (1 - X)) ≤ 1)
    (h2 : ry * RR (4 / 13) (min Y (1 - Y)) ≤ 1) : False := by
  have h3 := claim1 (RR_ge_one (by norm_num) (by norm_num)) (RR_ge_one (by norm_num) (by norm_num))
    hx hy h1 h2 (KA_adm h hx hy hX0 hX1 hY0 hY1)
  have h4 := FA_pos (min X (1 - X)) (min Y (1 - Y))
  linarith

lemma TS_nonneg {t : ℝ} (_ : 0 ≤ t) (h1 : t ≤ 1 / 2) : 0 ≤ TS t := by unfold TS; nlinarith
lemma T3_nonneg {t : ℝ} (_ : 0 ≤ t) (h1 : t ≤ 1 / 2) : 0 ≤ T3 t := by unfold T3; nlinarith
lemma T4_nonneg {t : ℝ} (_ : 0 ≤ t) (h1 : t ≤ 1 / 2) : 0 ≤ T4 t := by unfold T4; nlinarith
lemma T6_nonneg {t : ℝ} (_ : 0 ≤ t) (h1 : t ≤ 1 / 2) : 0 ≤ T6 t := by unfold T6; nlinarith

lemma min_mem {X : ℝ} (hX0 : 0 ≤ X) (hX1 : X ≤ 1) : 0 ≤ min X (1 - X) ∧ min X (1 - X) ≤ 1 / 2 := by
  refine ⟨le_min hX0 (by linarith), ?_⟩
  rcases le_total X (1 - X) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

lemma caseB {rx ry X Y : ℝ} (h : PP rx ry X Y) (hx : 0 < rx) (hy : 0 < ry) (hX0 : 0 ≤ X)
    (hX1 : X ≤ 1) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1) (h1 : rx * RR (7 / 43) (min X (1 - X)) ≤ 1)
    (h2 : ry * RR (5 / 13) (min Y (1 - Y)) ≤ 1)
    (hs : 1 ≤ rx + TS (min Y (1 - Y)) * ry + 1 / 13) : False := by
  have hK := h.adm hx hy hX0 hX1 hY0 hY1 (KB_le _ _).1 (KB_le _ _).2
  have hA := RR_ge_one (t := min X (1 - X)) (show (0 : ℝ) < 7 / 43 by norm_num) (by norm_num)
  have hB := RR_ge_one (t := min Y (1 - Y)) (show (0 : ℝ) < 5 / 13 by norm_num) (by norm_num)
  have hY := min_mem hY0 hY1
  have h3 := claim1 hA hB hx hy h1 h2 hK
  have h4 := claim2 (S := 1) (c := 1 / 13) hA hB h1 h2 zero_le_one (TS_nonneg hY.1 hY.2) (by linarith)
  have h5 := FB_pos (min X (1 - X)) (min Y (1 - Y))
  linarith

/-- the expression of Definition 4.17, without `κ` -/
def FF (A S c B T d : ℝ) : ℝ := (2 - c - d) * A * B - (1 + S) * B - (1 + T) * A

lemma FF_symm (A S c B T d : ℝ) : FF A S c B T d = FF B T d A S c := by unfold FF; ring

/-- the interpolation step for degree four -/
lemma mixL {rx ry t B T d : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B)
    (h3 : ∃ K, Adm rx ry K ∧ 0 < FF (RR (5 / 13) t) (T3 t) (15 / 392) B T d + K)
    (h6 : ∃ K, Adm rx ry K ∧ 0 < FF (RR (5 / 21) t) (T6 t) (12 / 125) B T d + K) :
    ∃ K, Adm rx ry K ∧ 0 < FF (RR (4 / 13) t) (T4 t) (40 / 729) B T d + K := by
  obtain ⟨K₁, hK₁, h3⟩ := h3
  obtain ⟨K₂, hK₂, h6⟩ := h6
  refine ⟨_, hK₁.mix hK₂, ?_⟩
  have h7 := mul_le_mul_of_nonneg_right (B_mix t ht) hB
  have h8 := RR_mix t
  unfold FF at *
  rw [h8] at h7 ⊢
  linarith

/-- one of the three degree classes of Case 2 -/
def Cls (t A S c : ℝ) : Prop :=
  (A = RR (5 / 13) t ∧ S = T3 t ∧ c = 15 / 392) ∨ (A = RR (4 / 13) t ∧ S = T4 t ∧ c = 40 / 729) ∨
    (A = RR (5 / 21) t ∧ S = T6 t ∧ c = 12 / 125)

lemma caseC {rx ry X Y : ℝ} (h : PP rx ry X Y) (hx : 0 < rx) (hy : 0 < ry) (hX0 : 0 ≤ X)
    (hX1 : X ≤ 1) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1) {A S c B T d : ℝ}
    (hc : Cls (min X (1 - X)) A S c) (hd : Cls (min Y (1 - Y)) B T d)
    (h1 : rx * A ≤ 1) (h2 : ry * B ≤ 1) (hs : 1 ≤ S * rx + T * ry + (c + d)) : False := by
  have hXm := min_mem hX0 hX1
  have hYm := min_mem hY0 hY1
  set x := min X (1 - X) with hxdef
  set y := min Y (1 - Y) with hydef
  have hswap := h.swap
  have e33 : ∃ K, Adm rx ry K ∧
      0 < FF (RR (5 / 13) x) (T3 x) (15 / 392) (RR (5 / 13) y) (T3 y) (15 / 392) + K :=
    ⟨_, h.adm hx hy hX0 hX1 hY0 hY1 (K33_le _ _).1 (K33_le _ _).2, by
      have := F33_pos x y; unfold FF; linarith⟩
  have e66 : ∃ K, Adm rx ry K ∧
      0 < FF (RR (5 / 21) x) (T6 x) (12 / 125) (RR (5 / 21) y) (T6 y) (12 / 125) + K :=
    ⟨_, h.adm hx hy hX0 hX1 hY0 hY1 (K66_le _ _).1 (K66_le _ _).2, by
      have := F66_pos x y; unfold FF; linarith⟩
  have e63 : ∃ K, Adm rx ry K ∧
      0 < FF (RR (5 / 21) x) (T6 x) (12 / 125) (RR (5 / 13) y) (T3 y) (15 / 392) + K :=
    ⟨_, h.adm hx hy hX0 hX1 hY0 hY1 (K63_le _ _).1 (K63_le _ _).2, by
      have := F63_pos x y; unfold FF; linarith⟩
  have e36 : ∃ K, Adm rx ry K ∧
      0 < FF (RR (5 / 13) x) (T3 x) (15 / 392) (RR (5 / 21) y) (T6 y) (12 / 125) + K := by
    refine ⟨K63 y x, h.adm hx hy hX0 hX1 hY0 hY1 (K63_le _ _).2 (K63_le _ _).1, ?_⟩
    have := F63_pos y x; unfold FF; linarith
  have hB3 : 0 ≤ RR (5 / 13) y := by unfold RR; positivity
  have hB4 : 0 ≤ RR (4 / 13) y := by unfold RR; positivity
  have hB6 : 0 ≤ RR (5 / 21) y := by unfold RR; positivity
  have hA3 : 0 ≤ RR (5 / 13) x := by unfold RR; positivity
  have hA6 : 0 ≤ RR (5 / 21) x := by unfold RR; positivity
  have flip : ∀ {A S c B T d : ℝ}, (∃ K, Adm rx ry K ∧ 0 < FF A S c B T d + K) →
      ∃ K, Adm ry rx K ∧ 0 < FF B T d A S c + K := by
    rintro A S c B T d ⟨K, h1, h2⟩; exact ⟨K, h1.symm, by rwa [FF_symm]⟩
  have flip' : ∀ {A S c B T d : ℝ}, (∃ K, Adm ry rx K ∧ 0 < FF A S c B T d + K) →
      ∃ K, Adm rx ry K ∧ 0 < FF B T d A S c + K := by
    rintro A S c B T d ⟨K, h1, h2⟩; exact ⟨K, h1.symm, by rwa [FF_symm]⟩
  have e43 := mixL hXm.1 hB3 e33 e63
  have e46 := mixL hXm.1 hB6 e36 e66
  have e34 := flip' (mixL hYm.1 hA3 (flip e33) (flip e36))
  have e64 := flip' (mixL hYm.1 hA6 (flip e63) (flip e66))
  have e44 := mixL hXm.1 hB4 e34 e64
  have hall : ∃ K, Adm rx ry K ∧ 0 < FF A S c B T d + K := by
    rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    exacts [e33, e34, e36, e43, e44, e46, e63, e64, e66]
  have hA : 1 ≤ A ∧ 0 ≤ S := by
    rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨RR_ge_one (by norm_num) (by norm_num), T3_nonneg hXm.1 hXm.2⟩
    · exact ⟨RR_ge_one (by norm_num) (by norm_num), T4_nonneg hXm.1 hXm.2⟩
    · exact ⟨RR_ge_one (by norm_num) (by norm_num), T6_nonneg hXm.1 hXm.2⟩
  have hB : 1 ≤ B ∧ 0 ≤ T := by
    rcases hd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨RR_ge_one (by norm_num) (by norm_num), T3_nonneg hYm.1 hYm.2⟩
    · exact ⟨RR_ge_one (by norm_num) (by norm_num), T4_nonneg hYm.1 hYm.2⟩
    · exact ⟨RR_ge_one (by norm_num) (by norm_num), T6_nonneg hYm.1 hYm.2⟩
  obtain ⟨K, hK, hpos⟩ := hall
  have h3 := claim1 hA.1 hB.1 hx hy h1 h2 hK
  have h4 := claim2 hA.1 hB.1 h1 h2 hA.2 hB.2 hs
  unfold FF at hpos
  linarith

/-- the squares of the two extreme entries in terms of range and spread -/
lemma sq_ext {a b : ℝ} (ha : 0 < a) (hb : b < 0) :
    a ^ 2 ≤ (1 - min (a / (a - b)) (1 - a / (a - b))) ^ 2 * (a - b) ^ 2 ∧
    b ^ 2 ≤ (1 - min (a / (a - b)) (1 - a / (a - b))) ^ 2 * (a - b) ^ 2 ∧
    a ^ 2 + b ^ 2 = (min (a / (a - b)) (1 - a / (a - b)) ^ 2
      + (1 - min (a / (a - b)) (1 - a / (a - b))) ^ 2) * (a - b) ^ 2 := by
  have h0 : 0 < a - b := by linarith
  set σ := a - b with hσ
  obtain ⟨Y, hY⟩ : ∃ Y, Y = a / σ := ⟨_, rfl⟩
  rw [← hY]
  have e1 : a = σ * Y := by rw [hY]; field_simp
  have e2 : b = - (σ * (1 - Y)) := by rw [mul_sub, ← e1]; linarith
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hY1 : 0 ≤ 1 - Y := by
    by_contra hc; push Not at hc
    rw [e2] at hb; nlinarith
  rw [e1, e2]
  have hs : 0 ≤ σ ^ 2 := sq_nonneg _
  rcases le_total Y (1 - Y) with h | h
  · rw [min_eq_left h]
    refine ⟨?_, le_of_eq (by ring), by ring⟩
    have : Y ^ 2 ≤ (1 - Y) ^ 2 := by nlinarith
    calc _ = Y ^ 2 * σ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this hs
  · rw [min_eq_right h]
    refine ⟨le_of_eq (by ring), ?_, by ring⟩
    have : (1 - Y) ^ 2 ≤ Y ^ 2 := by nlinarith
    calc _ = (1 - Y) ^ 2 * σ ^ 2 := by ring
      _ ≤ Y ^ 2 * σ ^ 2 := mul_le_mul_of_nonneg_right this hs
      _ = _ := by ring

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Theorem 4.2 of arXiv:2609.26895: there is no eigensimple graph on 32 or more vertices. -/
theorem no_eigensimple {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V → ℝ} (hx : One G x)
    (hy : One Gᶜ y) (hn : 32 ≤ Fintype.card V) : False := by
  obtain ⟨y, p, q, r, s, hy, h⟩ := exists_conf hx hy
  have hn' : (32 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hx' := one_compl_compl hx
  have hp := h.fx.pos
  have hs := h.fx.neg
  have hq := h.fy.pos
  have hr := h.fy.neg
  have hP := extreme hx hy hn h
  have hid := ident hx hy (by omega) ((x p - x s) ^ 2) ((y q - y r) ^ 2)
  have hRx := diff_sq_le h.fx.max h.fx.min
  have hRy := diff_sq_le h.fy.max h.fy.min
  have hE1 : 0 ≤ EE G x y ((y q - y r) ^ 2) := EE_nonneg hRy
  have hE2 : 0 ≤ EE Gᶜ y x ((x p - x s) ^ 2) := EE_nonneg hRx
  set S := ∑ v, x v ^ 2 * y v ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  have hRB1 := fun {h' : ℝ} h0 h1 hh => range_bound hx hy hn h.fx (h := h') h0 h1 hh
  have hRB2 := fun {h' : ℝ} h0 h1 hh => range_bound hy hx' hn h.fy (h := h') h0 h1 hh
  obtain ⟨ax1, ax2, ax3⟩ := sq_ext hp hs
  obtain ⟨ay1, ay2, ay3⟩ := sq_ext hq hr
  have hx2 : x p ^ 2 + x s ^ 2 ≤ 1 := by
    rw [← hx.unit, ← Finset.sum_pair (f := fun v => x v ^ 2) h.fx.ne]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have hy2 : y q ^ 2 + y r ^ 2 ≤ 1 := by
    rw [← hy.unit, ← Finset.sum_pair (f := fun v => y v ^ 2) h.fy.ne]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  -- the two stars
  have hqr : G.Adj q r := by
    by_contra hc; exact h.fy.nadj (by rw [SimpleGraph.compl_adj]; exact ⟨h.fy.ne, hc⟩)
  have hdom : ∀ w, w ≠ q → w ≠ r → G.Adj q w ∨ G.Adj r w := by
    intro w h1 h2
    by_contra hc
    push Not at hc
    refine h.fy.ncom w ?_ ?_ <;> rw [SimpleGraph.compl_adj]
    · exact ⟨h1.symm, hc.1⟩
    · exact ⟨h2.symm, hc.2⟩
  have hps : Gᶜ.Adj p s := by rw [SimpleGraph.compl_adj]; exact ⟨h.fx.ne, h.fx.nadj⟩
  have hdom' : ∀ w, w ≠ p → w ≠ s → Gᶜ.Adj p w ∨ Gᶜ.Adj s w := by
    intro w h1 h2
    simp only [SimpleGraph.compl_adj]
    by_contra hc
    push Not at hc
    exact h.fx.ncom w (hc.1 h1.symm) (hc.2 h2.symm)
  have hst1 := fun {j α β δ M : ℝ} hj0 hj hdq hdr hα hβ hαβ hδ0 hδ hMq hMr =>
    star (G := G) (x := x) (y := y) hx.eig hx.sum_zero hx.unit hy.unit hqr hdom hRy hn
      (j := j) (α := α) (β := β) (δ := δ) (M := M) hj0 hj hdq hdr hα hβ hαβ hδ0 hδ hMq hMr
  have hst2 := fun {j α β δ M : ℝ} hj0 hj hdq hdr hα hβ hαβ hδ0 hδ hMq hMr =>
    star (G := Gᶜ) (x := y) (y := x) hy.eig hy.sum_zero hy.unit hx.unit hps hdom' hRx hn
      (j := j) (α := α) (β := β) (δ := δ) (M := M) hj0 hj hdq hdr hα hβ hαβ hδ0 hδ hMq hMr
  have hSS : ∑ v, y v ^ 2 * x v ^ 2 = S := Finset.sum_congr rfl fun v _ => mul_comm _ _
  rw [hSS] at hst2
  -- degrees in the complement
  have cq := deg_compl G q
  have cr := deg_compl G r
  have cp := deg_compl G p
  have cs := deg_compl G s
  have hdeg : ∀ {u : V} {k : ℕ}, Gᶜ.degree u ≤ k → (Fintype.card V : ℝ) - 1 - k ≤ G.degree u := by
    intro u k hk
    have h1 := deg_compl G u
    have h2 : (Gᶜ.degree u : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hdeg' : ∀ {u : V} {k : ℕ}, G.degree u ≤ k → (Fintype.card V : ℝ) - 1 - k ≤ Gᶜ.degree u := by
    intro u k hk
    have h1 := deg_compl G u
    have h2 : (G.degree u : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hrx : 0 < (x p - x s) ^ 2 := by have : 0 < x p - x s := by linarith
                                       positivity
  have hry : 0 < (y q - y r) ^ 2 := by have : 0 < y q - y r := by linarith
                                       positivity
  have hX0 : 0 ≤ x p / (x p - x s) := div_nonneg hp.le (by linarith)
  have hX1 : x p / (x p - x s) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hY0 : 0 ≤ y q / (y q - y r) := div_nonneg hq.le (by linarith)
  have hY1 : y q / (y q - y r) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  set X := x p / (x p - x s) with hXdef
  set Y := y q / (y q - y r) with hYdef
  set rx := (x p - x s) ^ 2 with hrxdef
  set ry := (y q - y r) ^ 2 with hrydef
  set tx := min X (1 - X) with htx
  set ty := min Y (1 - Y) with hty
  replace hP : PP rx ry X Y := hP
  have hPs : PP ry rx (1 - Y) X := hP.swap
  have hY0' : 0 ≤ 1 - Y := by linarith
  have hY1' : 1 - Y ≤ 1 := by linarith
  rcases Nat.lt_or_ge (max (G.degree p) (G.degree s)) 7 with hdx | hdx
  · rcases Nat.lt_or_ge (max (Gᶜ.degree q) (Gᶜ.degree r)) 7 with hdy | hdy
    · -- Case 2
      rw [max_lt_iff] at hdx hdy
      have hc : ∃ A T c, Cls tx A T c ∧ rx * A ≤ 1 ∧
          (1 - T) * rx - c - 16 * S ≤ EE Gᶜ y x rx / 2 := by
        by_cases h3 : G.degree p ≤ 3 ∧ G.degree s ≤ 3
        · refine ⟨_, _, _, Or.inl ⟨rfl, rfl, rfl⟩, hRB1 (by norm_num) le_rfl (Or.inl rfl), ?_⟩
          have := hst2 (j := 3) (α := 40 / 9) (β := 40 / 31) (δ := 347 / 392) (M := (1 - tx) ^ 2 * rx)
            (by norm_num) (by norm_num) (hdeg' h3.1) (hdeg' h3.2) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) ax1 ax2
          rw [sub_sub 1, ax3] at this
          unfold T3
          linarith
        by_cases h4 : G.degree p ≤ 4 ∧ G.degree s ≤ 4
        · refine ⟨_, _, _, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), hRB1 (by norm_num) (by norm_num)
            (Or.inr ⟨4, le_rfl, by omega, by norm_num⟩), ?_⟩
          have := hst2 (j := 4) (α := 40 / 9) (β := 40 / 31) (δ := 613 / 729) (M := (1 - tx) ^ 2 * rx)
            (by norm_num) (by norm_num) (hdeg' h4.1) (hdeg' h4.2) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) ax1 ax2
          rw [sub_sub 1, ax3] at this
          unfold T4
          linarith
        · refine ⟨_, _, _, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), hRB1 (by norm_num) (by norm_num)
            (Or.inr ⟨5, by norm_num, by omega, by norm_num⟩), ?_⟩
          have := hst2 (j := 6) (α := 40 / 9) (β := 40 / 31) (δ := 463 / 625) (M := (1 - tx) ^ 2 * rx)
            (by norm_num) (by norm_num) (hdeg' (k := 6) (by omega)) (hdeg' (k := 6) (by omega))
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ax1 ax2
          rw [sub_sub 1, ax3] at this
          unfold T6
          linarith
      have hd : ∃ A T c, Cls ty A T c ∧ ry * A ≤ 1 ∧
          (1 - T) * ry - c - 16 * S ≤ EE G x y ry / 2 := by
        by_cases h3 : Gᶜ.degree q ≤ 3 ∧ Gᶜ.degree r ≤ 3
        · refine ⟨_, _, _, Or.inl ⟨rfl, rfl, rfl⟩, hRB2 (by norm_num) le_rfl (Or.inl rfl), ?_⟩
          have := hst1 (j := 3) (α := 40 / 9) (β := 40 / 31) (δ := 347 / 392) (M := (1 - ty) ^ 2 * ry)
            (by norm_num) (by norm_num) (hdeg h3.1) (hdeg h3.2) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) ay1 ay2
          rw [sub_sub 1, ay3] at this
          unfold T3
          linarith
        by_cases h4 : Gᶜ.degree q ≤ 4 ∧ Gᶜ.degree r ≤ 4
        · refine ⟨_, _, _, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), hRB2 (by norm_num) (by norm_num)
            (Or.inr ⟨4, le_rfl, by omega, by norm_num⟩), ?_⟩
          have := hst1 (j := 4) (α := 40 / 9) (β := 40 / 31) (δ := 613 / 729) (M := (1 - ty) ^ 2 * ry)
            (by norm_num) (by norm_num) (hdeg h4.1) (hdeg h4.2) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) ay1 ay2
          rw [sub_sub 1, ay3] at this
          unfold T4
          linarith
        · refine ⟨_, _, _, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), hRB2 (by norm_num) (by norm_num)
            (Or.inr ⟨5, by norm_num, by omega, by norm_num⟩), ?_⟩
          have := hst1 (j := 6) (α := 40 / 9) (β := 40 / 31) (δ := 463 / 625) (M := (1 - ty) ^ 2 * ry)
            (by norm_num) (by norm_num) (hdeg (k := 6) (by omega)) (hdeg (k := 6) (by omega))
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ay1 ay2
          rw [sub_sub 1, ay3] at this
          unfold T6
          linarith
      obtain ⟨A, T, c, hc1, hc2, hc3⟩ := hc
      obtain ⟨B, U, d, hd1, hd2, hd3⟩ := hd
      refine caseC hP hrx hry hX0 hX1 hY0 hY1 hc1 hd1 hc2 hd2 ?_
      have : 32 * S ≤ Fintype.card V * S := mul_le_mul_of_nonneg_right hn' hS0
      linarith
    · -- Case 1 with the roles of `G` and its complement exchanged
      have h7 := hRB2 (h' := 7 / 43) (by norm_num) (by norm_num)
        (Or.inr ⟨7, by norm_num, le_max_iff.1 hdy, by norm_num⟩)
      rw [hty, ← min_flip] at h7
      by_cases h4 : 4 ≤ G.degree p ∨ 4 ≤ G.degree s
      · exact caseA hPs hry hrx hY0' hY1' hX0 hX1 h7
          (hRB1 (by norm_num) (by norm_num) (Or.inr ⟨4, le_rfl, h4, by norm_num⟩))
      · refine caseB hPs hry hrx hY0' hY1' hX0 hX1 h7 (hRB1 (by norm_num) le_rfl (Or.inl rfl)) ?_
        have := hst2 (j := 3) (α := 8) (β := 8 / 7) (δ := 7 / 8) (M := (1 - tx) ^ 2 * rx)
          (by norm_num) (by norm_num) (hdeg' (k := 3) (by omega)) (hdeg' (k := 3) (by omega))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ax1 ax2
        rw [sub_sub 1, ax3] at this
        rw [ax3] at hx2
        have h8 : 144 / 5 * S ≤ Fintype.card V * S := mul_le_mul_of_nonneg_right (by linarith) hS0
        unfold TS
        rw [← htx]
        linarith
  · -- Case 1
    have h7 := hRB1 (h' := 7 / 43) (by norm_num) (by norm_num)
      (Or.inr ⟨7, by norm_num, le_max_iff.1 hdx, by norm_num⟩)
    by_cases h4 : 4 ≤ Gᶜ.degree q ∨ 4 ≤ Gᶜ.degree r
    · exact caseA hP hrx hry hX0 hX1 hY0 hY1 h7
        (hRB2 (by norm_num) (by norm_num) (Or.inr ⟨4, le_rfl, h4, by norm_num⟩))
    · refine caseB hP hrx hry hX0 hX1 hY0 hY1 h7 (hRB2 (by norm_num) le_rfl (Or.inl rfl)) ?_
      have := hst1 (j := 3) (α := 8) (β := 8 / 7) (δ := 7 / 8) (M := (1 - ty) ^ 2 * ry)
        (by norm_num) (by norm_num) (hdeg (k := 3) (by omega)) (hdeg (k := 3) (by omega))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ay1 ay2
      rw [sub_sub 1, ay3] at this
      rw [ay3] at hy2
      have h8 : 144 / 5 * S ≤ Fintype.card V * S := mul_le_mul_of_nonneg_right (by linarith) hS0
      unfold TS
      rw [← hty]
      linarith

end Snn
