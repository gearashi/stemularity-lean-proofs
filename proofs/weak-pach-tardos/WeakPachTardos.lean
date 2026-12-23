module

public import Mathlib

@[expose] public section

/-!
# The weak Pach-Tardos conjecture for acyclic 0-1 matrix patterns

For every acyclic pattern `P`, `Ex(n,P) ≤ n^(1+o(1))` (`PachTardos.weak_pach_tardos`,
`PachTardos.weak_pach_tardos_eps`), and even `Ex(n,P) ≤ n * 2^(C * √(log₂ n))` for all `n ≥ 1`
(`PachTardos.strong_pach_tardos`).

The theorem is due to Lior Gishboliner and Xiangyu Li, "Extremal numbers of acyclic matrices",
arXiv:2609.20726v3 (4 December 2026). Cuts and regular sets below are their Definitions 4.2, 4.3 and
Lemma 4.4. Their entropy argument along a random walk on the tree (Lemmas 3.2, 3.3 and Claim 4.6) is
replaced by a count of "bad" edges over `s + t + 2` rounds, followed by a greedy embedding, so the proof
needs no probability theory and treats all acyclic patterns at once.

First written for Lean 4.33.1, now for the Lean and Mathlib versions of this repository.
-/

/-! ## Part 1: the counting lemma on words -/
namespace PT
open Finset

abbrev W (r k : ℕ) := Fin k → Fin r

/-- tangent line of `t log t` at `t = 1` -/
lemma tlog_ge (t : ℝ) (ht : 0 ≤ t) : t - 1 ≤ t * Real.log t := by
  rcases ht.eq_or_lt with h | h
  · subst h; simp
  · have := Real.one_sub_inv_le_log_of_pos h
    have h2 := mul_le_mul_of_nonneg_left this h.le
    have : t * (1 - t⁻¹) = t - 1 := by field_simp
    linarith

lemma tlog_ge_half (t : ℝ) (ht : 0 ≤ t) (h2 : t ≤ 1 / 2) : t - 1 + 1 / 8 ≤ t * Real.log t := by
  have hl : Real.log 2 ≤ 3 / 4 := by have := Real.log_two_lt_d9; linarith
  have key := tlog_ge (2 * t) (by linarith)
  rcases ht.eq_or_lt with h | h
  · subst h; norm_num
  · rw [Real.log_mul (by norm_num) h.ne'] at key
    nlinarith

/-- the entropy inequality needed at one node -/
lemma node_ineq {r : ℕ} (hr : 0 < r) (s : Fin r → ℝ) (hs : ∀ i, 0 ≤ s i) (S : ℝ) (hS : ∑ i, s i = S)
    (hpos : 0 < S) :
    0 ≤ ∑ i, s i * (Real.log r + Real.log (s i) - Real.log S) ∧
    ((∃ i, 2 * r * s i < S) → S ≤ 8 * r * ∑ i, s i * (Real.log r + Real.log (s i) - Real.log S)) := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have term : ∀ i, s i * (Real.log r + Real.log (s i) - Real.log S)
      = (S / r) * ((r * s i / S) * Real.log (r * s i / S)) := by
    intro i
    rcases (hs i).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [Real.log_div (by positivity) hpos.ne', Real.log_mul hr'.ne' h.ne']
      field_simp
  have sumt : ∑ i, (r * s i / S - 1) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, hS]
    simp; field_simp; simp
  have hnn : ∀ i, 0 ≤ r * s i / S := fun i => by have := hs i; positivity
  have hSr : 0 < S / r := by positivity
  constructor
  · simp_rw [term]
    rw [← Finset.mul_sum]
    refine mul_nonneg hSr.le ?_
    rw [← sumt]
    exact Finset.sum_le_sum fun i _ => tlog_ge _ (hnn i)
  · rintro ⟨i0, hi0⟩
    have h1 : (1:ℝ) / 8 ≤ ∑ i, (r * s i / S) * Real.log (r * s i / S) := by
      have : ∑ i, ((r * s i / S - 1) + if i = i0 then (1:ℝ)/8 else 0)
          ≤ ∑ i, (r * s i / S) * Real.log (r * s i / S) := by
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs with h
        · subst h
          refine tlog_ge_half _ (hnn i) ?_
          rw [div_le_iff₀ hpos]; linarith
        · rw [add_zero]; exact tlog_ge _ (hnn i)
      rw [Finset.sum_add_distrib, sumt] at this
      simpa using this
    simp_rw [term]
    rw [← Finset.mul_sum]
    calc S = 8 * r * (S / r * (1 / 8)) := by field_simp
      _ ≤ _ := by gcongr

/-- words of `F` starting with the letter `i`, with that letter removed -/
def sl {r k : ℕ} (i : Fin r) (F : Finset (W r (k+1))) : Finset (W r k) :=
  univ.filter fun x => (Fin.cons i x : W r (k+1)) ∈ F

lemma mem_sl {r k : ℕ} {i : Fin r} {F : Finset (W r (k+1))} {x : W r k} :
    x ∈ sl i F ↔ (Fin.cons i x : W r (k+1)) ∈ F := by simp [sl]

lemma card_sl {r k : ℕ} (F : Finset (W r (k+1))) : F.card = ∑ i, (sl i F).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : W r (k+1) => x 0) (t := univ) (by simp)]
  refine Finset.sum_congr rfl fun i _ => ?_
  symm
  refine Finset.card_bij (fun x _ => (Fin.cons i x : W r (k+1))) ?_ ?_ ?_
  · intro x hx; simp [mem_sl.1 hx]
  · intro x _ y _ h; exact (Fin.cons_right_injective (α := fun _ => Fin r) i) h
  · intro x hx
    simp only [Finset.mem_filter] at hx
    refine ⟨Fin.tail x, ?_, ?_⟩
    · rw [mem_sl, ← hx.2, Fin.cons_self_tail]; exact hx.1
    · rw [← hx.2, Fin.cons_self_tail]

noncomputable def Phi {r : ℕ} (k : ℕ) (F : Finset (W r k)) : ℝ :=
  F.card * (k * Real.log r - Real.log F.card)

lemma phi_step {r k : ℕ} (hr : 0 < r) (F : Finset (W r (k+1))) (hF : F.Nonempty) :
    ∑ i, Phi k (sl i F) ≤ Phi (k+1) F ∧
    ((∃ i, 2 * r * ((sl i F).card : ℝ) < F.card) →
      (F.card : ℝ) + 8 * r * ∑ i, Phi k (sl i F) ≤ 8 * r * Phi (k+1) F) := by
  have hc : (∑ i, ((sl i F).card : ℝ)) = F.card := by rw [card_sl F]; push_cast; rfl
  have hp : (0:ℝ) < F.card := by exact_mod_cast hF.card_pos
  have key : ∑ i, ((sl i F).card : ℝ) * (Real.log r + Real.log ((sl i F).card : ℝ) - Real.log F.card)
      = Phi (k+1) F - ∑ i, Phi k (sl i F) := by
    have : Phi (k+1) F = ∑ i, ((sl i F).card : ℝ) * (((k+1 : ℕ):ℝ) * Real.log r - Real.log F.card) := by
      rw [← Finset.sum_mul, hc]; rfl
    rw [this, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold Phi; push_cast; ring
  obtain ⟨h1, h2⟩ := node_ineq hr (fun i => ((sl i F).card : ℝ)) (fun i => by positivity) _ hc hp
  rw [key] at h1 h2
  exact ⟨by linarith, fun h => by have := h2 h; linarith⟩

lemma phi_empty {r k : ℕ} : Phi k (∅ : Finset (W r k)) = 0 := by simp [Phi]

/-- **Counting lemma on words.** -/
lemma word_lemma {r : ℕ} (hr : 0 < r) : ∀ (k : ℕ) (F : Finset (W r k)) (B C : Fin k → Finset (W r k)),
    (∀ a, ∀ x ∈ C a, x ∈ F ∧ ∃ i, ∀ x' ∈ F, (∀ a' < a, x' a' = x a') → x' a = i → x' ∈ B a) →
    (∑ a, ((C a).card : ℝ)) ≤ 2 * r * ∑ a, ((B a).card : ℝ) + 8 * r * Phi k F := by
  intro k
  induction k with
  | zero =>
    intro F B C _
    have h : F.card ≤ 1 := by
      calc F.card ≤ Fintype.card (W r 0) := Finset.card_le_univ F
        _ = 1 := by simp
    have : Phi 0 F = 0 := by
      unfold Phi
      interval_cases h' : F.card <;> simp
    simp [this]
  | succ k ih =>
    intro F B C h
    rcases F.eq_empty_or_nonempty with hF | hF
    · have hC : ∀ a, C a = ∅ := fun a => by
        refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
        have := (h a x hx).1; simp [hF] at this
      simp only [hC, hF, phi_empty, Finset.card_empty]
      simp; positivity
    have hr' : (0:ℝ) < r := by exact_mod_cast hr
    -- levels ≥ 1
    have tailpart : ∑ a : Fin k, ((C a.succ).card : ℝ) ≤
        2 * r * ∑ a : Fin k, ((B a.succ).card : ℝ) + 8 * r * ∑ i, Phi k (sl i F) := by
      have e : ∀ D : Fin (k+1) → Finset (W r (k+1)),
          ∑ a : Fin k, ((D a.succ).card : ℝ) = ∑ i, ∑ a : Fin k, ((sl i (D a.succ)).card : ℝ) := by
        intro D
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [card_sl]; push_cast; rfl
      rw [e C, e B, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      refine ih (sl i F) (fun a => sl i (B a.succ)) (fun a => sl i (C a.succ)) ?_
      intro a x hx
      obtain ⟨h1, j, hj⟩ := h a.succ _ (mem_sl.1 hx)
      refine ⟨mem_sl.2 h1, j, fun x' hx' hpre hj' => mem_sl.2 ?_⟩
      refine hj _ (mem_sl.1 hx') ?_ (by simpa using hj')
      intro a'
      refine Fin.cases ?_ (fun a'' => ?_) a'
      · intro _; simp
      · intro hlt; simpa using hpre a'' (Fin.succ_lt_succ_iff.1 hlt)
    obtain ⟨p1, p2⟩ := phi_step hr F hF
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    rcases (C 0).eq_empty_or_nonempty with h0 | ⟨x0, hx0⟩
    · rw [h0]
      have : (0:ℝ) ≤ (B 0).card := by positivity
      have h3 := mul_le_mul_of_nonneg_left p1 (by positivity : (0:ℝ) ≤ 8 * r)
      have h4 : (0:ℝ) ≤ 2 * r * (B 0).card := by positivity
      simp only [Finset.card_empty, Nat.cast_zero, zero_add]
      nlinarith
    · obtain ⟨_, i, hi⟩ := h 0 x0 hx0
      have hCF : ((C 0).card : ℝ) ≤ F.card := by
        exact_mod_cast Finset.card_le_card fun x hx => (h 0 x hx).1
      have hBi : ((sl i F).card : ℝ) ≤ (B 0).card := by
        have : (sl i F).card ≤ (sl i (B 0)).card := Finset.card_le_card fun x hx =>
          mem_sl.2 (hi _ (mem_sl.1 hx) (by simp) (by simp))
        have h2 : (sl i (B 0)).card ≤ (B 0).card := by
          rw [card_sl (B 0)]; exact Finset.single_le_sum (f := fun i => (sl i (B 0)).card) (by simp) (Finset.mem_univ i)
        exact_mod_cast this.trans h2
      by_cases hl : 2 * r * ((sl i F).card : ℝ) < F.card
      · have := p2 ⟨i, hl⟩
        have h4 : (0:ℝ) ≤ 2 * r * (B 0).card := by positivity
        nlinarith
      · push Not at hl
        have h3 := mul_le_mul_of_nonneg_left p1 (by positivity : (0:ℝ) ≤ 8 * r)
        have h4 := mul_le_mul_of_nonneg_left hBi (by positivity : (0:ℝ) ≤ 2 * r)
        nlinarith

/-- entropy of a partition into at most `M` classes -/
lemma phi_sum_le {r k : ℕ} (hr : 0 < r) {ι : Type*} (T : Finset ι) (F : ι → Finset (W r k)) (M : ℕ)
    (hM : T.card ≤ M) (hM3 : 3 ≤ M) (hdisj : ∑ m ∈ T, (F m).card ≤ r ^ k) :
    ∑ m ∈ T, Phi k (F m) ≤ (r:ℝ) ^ k * Real.log M := by
  have hM3' : (3:ℝ) ≤ M := by exact_mod_cast hM3
  have hM' : (0:ℝ) < M := by linarith
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hlM : 1 ≤ Real.log M := by
    rw [Real.le_log_iff_exp_le hM']
    have := Real.exp_one_lt_d9; linarith
  have hdisj' : ∑ m ∈ T, ((F m).card : ℝ) ≤ (r:ℝ) ^ k := by exact_mod_cast hdisj
  have one : ∀ m, Phi k (F m) ≤ (r:ℝ)^k / M - (F m).card + (F m).card * Real.log M := by
    intro m
    unfold Phi
    rcases Nat.eq_zero_or_pos (F m).card with h | h
    · rw [h]; simp; positivity
    · have hp : (0:ℝ) < (F m).card := by exact_mod_cast h
      have hx : 0 < (r:ℝ)^k / (M * (F m).card) := by positivity
      have := Real.log_le_sub_one_of_pos hx
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul hM'.ne' hp.ne', Real.log_pow] at this
      have h2 := mul_le_mul_of_nonneg_left this hp.le
      have h3 : ((F m).card:ℝ) * ((r:ℝ)^k / (M * (F m).card) - 1) = (r:ℝ)^k / M - (F m).card := by
        field_simp
      rw [h3] at h2
      nlinarith
  calc ∑ m ∈ T, Phi k (F m) ≤ ∑ m ∈ T, ((r:ℝ)^k / M - (F m).card + (F m).card * Real.log M) :=
        Finset.sum_le_sum fun m _ => one m
    _ = T.card * ((r:ℝ)^k / M) - ∑ m ∈ T, ((F m).card:ℝ) + (∑ m ∈ T, ((F m).card:ℝ)) * Real.log M := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul]; simp
    _ ≤ (r:ℝ) ^ k * Real.log M := by
        have h1 : (T.card : ℝ) * ((r:ℝ)^k / M) ≤ (r:ℝ)^k := by
          have : (T.card : ℝ) ≤ M := by exact_mod_cast hM
          calc (T.card : ℝ) * ((r:ℝ)^k / M) ≤ M * ((r:ℝ)^k / M) := by gcongr
            _ = _ := by field_simp
        nlinarith


/-! ## Part 2: cuts and regular sets -/

/-- An `r`-cut: a level `j < ℓ`, a node `σ` of that level and separators among the `d` children. -/
abbrev Cut (r d ℓ : ℕ) := Fin ℓ × ℕ × (Fin (r+1) → Fin (d+1))

/-- `u` lies in the `i`-th part of the cut -/
def InPart {r d ℓ : ℕ} (κ : Cut r d ℓ) (i : Fin r) (u : ℕ) : Prop :=
  Monotone κ.2.2 ∧ u / d ^ (κ.1.val + 1) = κ.2.1 ∧
    (κ.2.2 i.castSucc).val ≤ u / d ^ κ.1.val % d ∧ u / d ^ κ.1.val % d < (κ.2.2 i.succ).val

lemma InPart.lt {r d ℓ : ℕ} {κ : Cut r d ℓ} {i i' : Fin r} {u u' : ℕ}
    (h : InPart κ i u) (h' : InPart κ i' u') (hii : i < i') : u < u' := by
  obtain ⟨hm, h1, h2, h3⟩ := h
  obtain ⟨_, h1', h2', h3'⟩ := h'
  have hle : (κ.2.2 i.succ).val ≤ (κ.2.2 i'.castSucc).val := by
    apply hm; rw [Fin.le_def]; simp; omega
  have hd : u / d ^ κ.1.val % d < u' / d ^ κ.1.val % d := by omega
  have e : u / d ^ κ.1.val / d = u' / d ^ κ.1.val / d := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ, h1, h1']
  have : u / d ^ κ.1.val < u' / d ^ κ.1.val := by
    rw [← Nat.div_add_mod (u / d ^ κ.1.val) d, ← Nat.div_add_mod (u' / d ^ κ.1.val) d, e]
    omega
  exact Nat.lt_of_div_lt_div this

lemma InPart.unique {r d ℓ : ℕ} {κ : Cut r d ℓ} {i i' : Fin r} {u : ℕ}
    (h : InPart κ i u) (h' : InPart κ i' u) : i = i' := by
  rcases lt_trichotomy i i' with hl | hl | hl
  · exact absurd (h.lt h' hl) (lt_irrefl _)
  · exact hl
  · exact absurd (h'.lt h hl) (lt_irrefl _)

/-- all cuts that contain `u` -/
def cutsAt (r d ℓ u : ℕ) : Finset (Cut r d ℓ) :=
  (univ : Finset (Fin ℓ × (Fin (r+1) → Fin (d+1)))).image fun p => (p.1, u / d ^ (p.1.val+1), p.2)

lemma InPart.mem_cutsAt {r d ℓ : ℕ} {κ : Cut r d ℓ} {i : Fin r} {u : ℕ} (h : InPart κ i u) :
    κ ∈ cutsAt r d ℓ u := by
  simp only [cutsAt, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨(κ.1, κ.2.2), by rw [h.2.1]⟩

lemma card_cutsAt (r d ℓ u : ℕ) : (cutsAt r d ℓ u).card ≤ ℓ * (d+1)^(r+1) := by
  refine Finset.card_image_le.trans ?_
  simp

/-- A regular set of depth `k`: `g` lists its elements, `κ a x` is the cut used at level `a`. -/
structure Reg (r d ℓ k n : ℕ) where
  g : W r k → Fin n
  κ : Fin k → W r k → Cut r d ℓ
  pre : ∀ a x x', (∀ a' < a, x' a' = x a') → κ a x' = κ a x
  part : ∀ a x, InPart (κ a x) (x a) (g x)

lemma Reg.inj {r d ℓ k n : ℕ} (R : Reg r d ℓ k n) : Function.Injective R.g := by
  intro x x' h
  by_contra hne
  have hex : ∃ a : Fin k, x a ≠ x' a := by
    by_contra hc; push Not at hc; exact hne (funext hc)
  classical
  obtain ⟨a, ha, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin k)) {a | x a ≠ x' a} hex
  have hpre : R.κ a x' = R.κ a x := R.pre a x x' fun a' ha' => by
    by_contra hc
    exact hmin a' (fun h => hc h.symm) ha'
  have h1 := R.part a x
  have h2 := R.part a x'
  rw [hpre, ← h] at h2
  exact ha (h1.unique h2)

/-- greedy choice of the separators -/
lemma exists_separators (d r q : ℕ) (m : ℕ → ℕ) (hm : Monotone m) (h0 : m 0 = 0)
    (hstep : ∀ c < d, m (c+1) < m c + q) (hd : 2 * r * q ≤ m d) :
    ∃ c : Fin (r+1) → Fin (d+1), Monotone c ∧
      ∀ i : Fin r, m (c i.castSucc) + q ≤ m (c i.succ) := by
  classical
  have hex : ∀ i : Fin (r+1), ∃ x, 2 * i.val * q ≤ m x := fun i =>
    ⟨d, le_trans (by gcongr; omega) hd⟩
  have hle : ∀ i : Fin (r+1), Nat.find (hex i) ≤ d := fun i =>
    Nat.find_min' _ (le_trans (by gcongr; omega) hd)
  refine ⟨fun i => ⟨Nat.find (hex i), Nat.lt_succ_of_le (hle i)⟩, ?_, ?_⟩
  · intro i j hij
    rw [Fin.le_def]
    refine Nat.find_min' _ (le_trans ?_ (Nat.find_spec (hex j)))
    gcongr; exact hij
  · intro i
    have h1 := Nat.find_spec (hex i.succ)
    have hq : 0 < q ∨ q = 0 := by omega
    rcases hq with hq | hq
    · have h2 : m (Nat.find (hex i.castSucc)) < 2 * i.val * q + q := by
        rcases Nat.eq_zero_or_pos (Nat.find (hex i.castSucc)) with hz | hz
        · rw [hz, h0]; positivity
        · have h3 := Nat.find_min (hex i.castSucc) (Nat.sub_lt hz one_pos)
          have h4 := hstep (Nat.find (hex i.castSucc) - 1) (by have := hle i.castSucc; omega)
          rw [Nat.sub_add_cancel hz] at h4
          simp only [Fin.val_castSucc] at h3
          omega
      simp only [Fin.val_succ] at h1 ⊢
      have : 2 * (i.val + 1) * q = 2 * i.val * q + q + q := by ring
      omega
    · subst hq
      simp only [add_zero]
      apply hm
      refine Nat.find_min' _ (le_trans ?_ (Nat.find_spec (hex i.succ)))
      simp

/-- **Regular sets exist in every set with at least `(2r)^(l+k)` elements.** -/
lemma exists_reg {r d ℓ n : ℕ} (hr : 0 < r) (hd : 0 < d) : ∀ (l : ℕ), l ≤ ℓ → ∀ (k σ : ℕ) (S : Finset (Fin n)),
    (∀ u ∈ S, u.val / d ^ l = σ) → (2 * r) ^ (l + k) ≤ S.card →
    ∃ R : Reg r d ℓ k n, ∀ x, R.g x ∈ S := by
  classical
  have zero : ∀ (S : Finset (Fin n)), S.Nonempty → ∃ R : Reg r d ℓ 0 n, ∀ x, R.g x ∈ S := by
    rintro S ⟨u, hu⟩
    exact ⟨⟨fun _ => u, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩, fun _ => hu⟩
  intro l
  induction l with
  | zero =>
    intro _ k σ S hS hc
    have h1 : S.card ≤ 1 := Finset.card_le_one.2 fun u hu v hv => by
      have := hS u hu; have := hS v hv; simp at *; omega
    rcases k with _ | k
    · exact zero S (Finset.card_pos.1 (lt_of_lt_of_le (by positivity) hc))
    · exfalso
      have : 2 * r ≤ (2 * r) ^ (0 + (k+1)) := Nat.le_self_pow (by omega) _
      omega
  | succ l ihl =>
    intro hl k
    induction k with
    | zero =>
      intro σ S hS hc
      exact zero S (Finset.card_pos.1 (lt_of_lt_of_le (by positivity) hc))
    | succ k ihk =>
      intro σ S hS hc
      set q := (2 * r) ^ (l + (k + 1)) with hq
      by_cases hbig : ∃ c < d, q ≤ (S.filter fun u => u.val / d ^ l % d = c).card
      · obtain ⟨c, hcd, hcc⟩ := hbig
        obtain ⟨R, hR⟩ := ihl (by omega) (k+1) (d * σ + c) (S.filter fun u => u.val / d ^ l % d = c)
          (fun u hu => by
            rw [Finset.mem_filter] at hu
            have h1 := hS u hu.1
            rw [pow_succ, ← Nat.div_div_eq_div_mul] at h1
            rw [← Nat.div_add_mod (u.val / d ^ l) d, h1, hu.2]) hcc
        exact ⟨R, fun x => (Finset.mem_filter.1 (hR x)).1⟩
      · push Not at hbig
        let m : ℕ → ℕ := fun x => (S.filter fun u => u.val / d ^ l % d < x).card
        obtain ⟨c, hcm, hc2⟩ := exists_separators d r q m
          (fun x y hxy => Finset.card_le_card fun u hu => by
            simp only [Finset.mem_filter] at hu ⊢; exact ⟨hu.1, lt_of_lt_of_le hu.2 hxy⟩)
          (by simp [m])
          (fun x hx => by
            have : m (x+1) = m x + (S.filter fun u => u.val / d ^ l % d = x).card := by
              simp only [m]
              rw [← Finset.card_union_of_disjoint]
              · congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_union]
                constructor
                · rintro ⟨h1, h2⟩; rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h
                  · exact Or.inl ⟨h1, h⟩
                  · exact Or.inr ⟨h1, h⟩
                · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                  · exact ⟨h1, by omega⟩
                  · exact ⟨h1, by omega⟩
              · rw [Finset.disjoint_left]; intro u h1 h2
                simp only [Finset.mem_filter] at h1 h2; omega
            rw [this]; have := hbig x hx; omega)
          (by
            have : m d = S.card := by
              simp only [m]; congr 1
              exact Finset.filter_true_of_mem fun u _ => Nat.mod_lt _ hd
            rw [this]; refine le_trans (le_of_eq ?_) hc
            rw [hq]; ring)
        let κ0 : Cut r d ℓ := (⟨l, by omega⟩, σ, c)
        let S' : Fin r → Finset (Fin n) := fun i => S.filter fun u =>
          (c i.castSucc).val ≤ u.val / d ^ l % d ∧ u.val / d ^ l % d < (c i.succ).val
        have hS'c : ∀ i, q ≤ (S' i).card := by
          intro i
          have h1 : m (c i.succ) = m (c i.castSucc) + (S' i).card := by
            have hle : (c i.castSucc).val ≤ (c i.succ).val := hcm (Fin.castSucc_le_succ i)
            simp only [m, S']
            rw [← Finset.card_union_of_disjoint]
            · congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_union]
              constructor
              · rintro ⟨h1, h2⟩
                by_cases h : u.val / d ^ l % d < (c i.castSucc).val
                · exact Or.inl ⟨h1, h⟩
                · exact Or.inr ⟨h1, by omega, h2⟩
              · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
                · exact ⟨h1, by omega⟩
                · exact ⟨h1, h3⟩
            · rw [Finset.disjoint_left]; intro u h1 h2
              simp only [Finset.mem_filter] at h1 h2; omega
          have := hc2 i; omega
        have hch : ∀ i, ∃ R : Reg r d ℓ k n, ∀ x, R.g x ∈ S' i := fun i =>
          ihk σ (S' i) (fun u hu => hS u (Finset.mem_filter.1 hu).1)
            (le_trans (le_of_eq (by rw [hq]; congr 1; omega)) (hS'c i))
        choose R hR using hch
        refine ⟨⟨fun x => (R (x 0)).g (Fin.tail x),
          fun a x => Fin.cases κ0 (fun a' => (R (x 0)).κ a' (Fin.tail x)) a, ?_, ?_⟩, ?_⟩
        · intro a x x'
          refine Fin.cases ?_ (fun a' => ?_) a
          · intro _; rfl
          · intro h
            have h0 : x' 0 = x 0 := h 0 (Fin.succ_pos a')
            simp only [Fin.cases_succ]
            rw [h0]
            exact (R (x 0)).pre a' _ _ fun a'' ha'' => h a''.succ (Fin.succ_lt_succ_iff.2 ha'')
        · intro a x
          have hmem := Finset.mem_filter.1 (hR (x 0) (Fin.tail x))
          refine Fin.cases ?_ (fun a' => ?_) a
          · exact ⟨hcm, hS _ hmem.1, hmem.2.1, hmem.2.2⟩
          · exact (R (x 0)).part a' (Fin.tail x)
        · intro x; exact (Finset.mem_filter.1 (hR (x 0) (Fin.tail x))).1

/-- **Covering**: all but fewer than `(2r)^(ℓ+k)` elements of `S` lie in disjoint regular subsets. -/
lemma exists_cover {r d ℓ n k : ℕ} (hr : 0 < r) (hd : 0 < d) (hn : n ≤ d ^ ℓ) :
    ∀ (N : ℕ) (S : Finset (Fin n)), S.card ≤ N →
    ∃ (m : ℕ) (ρ : Fin m → Reg r d ℓ k n),
      Function.Injective (fun p : Fin m × W r k => (ρ p.1).g p.2) ∧
      (∀ i x, (ρ i).g x ∈ S) ∧
      (S.filter fun u => ∀ i x, (ρ i).g x ≠ u).card ≤ (2 * r) ^ (ℓ + k) := by
  classical
  intro N
  induction N with
  | zero =>
    intro S hS
    have : S = ∅ := Finset.card_eq_zero.1 (by omega)
    subst this
    exact ⟨0, fun i => i.elim0, fun p => p.1.elim0, fun i => i.elim0, by simp⟩
  | succ N ih =>
    intro S hS
    by_cases hc : S.card ≤ (2 * r) ^ (ℓ + k)
    · exact ⟨0, fun i => i.elim0, fun p => p.1.elim0, fun i => i.elim0,
        (Finset.card_filter_le _ _).trans hc⟩
    · obtain ⟨R, hR⟩ := exists_reg (ℓ := ℓ) hr hd ℓ le_rfl k 0 S
        (fun u _ => Nat.div_eq_of_lt (lt_of_lt_of_le u.2 hn)) (by omega)
      let S' := S.filter fun u => ∀ x, R.g x ≠ u
      have hlt : S'.card < S.card := by
        refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => ?_⟩
        have x0 : W r k := fun _ => ⟨0, hr⟩
        exact (Finset.mem_filter.1 (h (hR x0))).2 x0 rfl
      obtain ⟨m, ρ, h1, h2, h3⟩ := ih S' (by omega)
      refine ⟨m+1, Fin.cons R ρ, ?_, ?_, ?_⟩
      · rintro ⟨i, x⟩ ⟨j, y⟩
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · intro h; simp only [Fin.cons_zero] at h; rw [R.inj h]
        · intro h; simp only [Fin.cons_zero, Fin.cons_succ] at h
          exact absurd h ((Finset.mem_filter.1 (h2 j' y)).2 x)
        · intro h; simp only [Fin.cons_zero, Fin.cons_succ] at h
          exact absurd h.symm ((Finset.mem_filter.1 (h2 i' x)).2 y)
        · intro h; simp only [Fin.cons_succ] at h
          have := h1 (a₁ := (i', x)) (a₂ := (j', y)) h
          simp only [Prod.mk.injEq] at this
          rw [this.1, this.2]
      · intro i x
        refine Fin.cases ?_ (fun i' => ?_) i
        · exact hR x
        · exact (Finset.mem_filter.1 (h2 i' x)).1
      · refine le_trans (Finset.card_le_card fun u hu => ?_) h3
        rw [Finset.mem_filter] at hu ⊢
        exact ⟨Finset.mem_filter.2 ⟨hu.1, fun x => hu.2 0 x⟩, fun i x => hu.2 i.succ x⟩



/-! ## Part 3: leaves and the embedding of an acyclic graph -/
lemma exists_leaf {X : Type*} [Finite X] {F : SimpleGraph X} (hF : F.IsAcyclic) (s : Finset X)
    (hs : s.Nonempty) : ∃ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, F.Adj x y → F.Adj x z → y = z := by
  classical
  have hG : (F.induce (s : Set X)).IsAcyclic := hF.induce _
  have : Nonempty (s : Set X) := by obtain ⟨x, hx⟩ := hs; exact ⟨⟨x, hx⟩⟩
  obtain ⟨u, v, p, hp, hmax⟩ :=
    SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length (F.induce (s : Set X))
  refine ⟨u, u.2, fun y hy z hz h1 h2 => ?_⟩
  have key : ∀ w : (s : Set X), (F.induce (s : Set X)).Adj u w → w = p.snd := by
    intro w hadj
    apply hG.eq_snd_of_adj_start hp hadj
    have : ¬(p.cons hadj.symm).IsPath := by
      intro h
      have := hmax _ _ _ h
      simp at this
    grind [hp.cons]
  have e1 := key ⟨y, hy⟩ h1
  have e2 := key ⟨z, hz⟩ h2
  exact congrArg Subtype.val (e1.trans e2.symm)

/-- greedy embedding of an acyclic graph -/
lemma embed {X Z : Type*} [Finite X] {F : SimpleGraph X} (hF : F.IsAcyclic)
    (cls : X → Z → Prop) (R : Z → Z → Prop) (good : ℕ → Z → Prop)
    (hsymm : ∀ z z', R z z' → R z' z)
    (mono : ∀ h z, good (h+1) z → good h z)
    (H : ℕ) (h0 : ∀ x, ∃ z, cls x z ∧ good H z)
    (h1 : ∀ h x y z, F.Adj x y → cls x z → good (h+1) z → ∃ z', cls y z' ∧ R z z' ∧ good h z') :
    ∀ (m : ℕ), ∀ s : Finset X, s.card = m → m ≤ H →
      ∃ φ : X → Z, (∀ x ∈ s, cls x (φ x) ∧ good (H - m) (φ x)) ∧
        ∀ x ∈ s, ∀ y ∈ s, F.Adj x y → R (φ x) (φ y) := by
  classical
  have mono' : ∀ h h' z, h ≤ h' → good h' z → good h z := by
    intro h h' z hh
    induction hh with
    | refl => exact id
    | step _ ih => exact fun hg => ih (mono _ _ hg)
  intro m
  induction m with
  | zero =>
    intro s hs _
    have : s = ∅ := Finset.card_eq_zero.1 hs
    subst this
    choose φ _ using h0
    exact ⟨φ, by simp, by simp⟩
  | succ m ih =>
    intro s hs hm
    obtain ⟨x, hx, hleaf⟩ := exists_leaf hF s (Finset.card_pos.1 (by omega))
    obtain ⟨φ, hφ1, hφ2⟩ := ih (s.erase x) (by rw [Finset.card_erase_of_mem hx]; omega) (by omega)
    have hH : H - m = (H - (m+1)) + 1 := by omega
    -- image of `x`
    obtain ⟨z, hz1, hz2, hz3⟩ : ∃ z, cls x z ∧ good (H - (m+1)) z ∧
        ∀ y ∈ s, F.Adj x y → R (φ y) z := by
      by_cases hn : ∃ y ∈ s, F.Adj x y
      · obtain ⟨y, hy, hxy⟩ := hn
        have hy' : y ∈ s.erase x := Finset.mem_erase.2 ⟨hxy.ne', hy⟩
        obtain ⟨hc, hg⟩ := hφ1 y hy'
        rw [hH] at hg
        obtain ⟨z, a1, a2, a3⟩ := h1 _ y x _ hxy.symm hc hg
        refine ⟨z, a1, a3, fun y' hy'' hxy' => ?_⟩
        rw [hleaf y' hy'' y hy hxy' hxy]; exact a2
      · obtain ⟨z, a1, a2⟩ := h0 x
        exact ⟨z, a1, mono' _ _ _ (by omega) a2, fun y hy hxy => absurd ⟨y, hy, hxy⟩ hn⟩
    refine ⟨Function.update φ x z, ?_, ?_⟩
    · intro y hy
      by_cases h : y = x
      · subst h; simp only [Function.update_self]; exact ⟨hz1, hz2⟩
      · rw [Function.update_of_ne h]
        obtain ⟨a1, a2⟩ := hφ1 y (Finset.mem_erase.2 ⟨h, hy⟩)
        exact ⟨a1, mono' _ _ _ (by omega) a2⟩
    · intro y hy y' hy' hadj
      by_cases h : y = x
      · subst h
        rw [Function.update_self, Function.update_of_ne hadj.ne']
        exact hsymm _ _ (hz3 y' hy' hadj)
      · by_cases h' : y' = x
        · subst h'
          rw [Function.update_self, Function.update_of_ne h]
          exact hz3 y hy hadj.symm
        · rw [Function.update_of_ne h, Function.update_of_ne h']
          exact hφ2 y (Finset.mem_erase.2 ⟨h, hy⟩) y' (Finset.mem_erase.2 ⟨h', hy'⟩) hadj


/-! ## Part 4: the recursion on the number of bad edges -/
section step
open Finset Classical

variable {r d ℓ k n : ℕ}

/-- Regular sets covering the neighbourhoods of all vertices of one side. -/
structure Cov (r d ℓ k n : ℕ) (E : Fin n → Fin n → Prop) (T : ℕ) where
  m : Fin n → ℕ
  ρ : ∀ w, Fin (m w) → Reg r d ℓ k n
  inj : ∀ w, Function.Injective (fun p : Fin (m w) × W r k => (ρ w p.1).g p.2)
  mem : ∀ w i x, E w ((ρ w i).g x)
  few : ∀ w, (univ.filter fun z => E w z ∧ ∀ i x, (ρ w i).g x ≠ z).card ≤ T

variable {E E' : Fin n → Fin n → Prop} {T : ℕ}

/-- the edge `w z` has colour `κ` at level `a`, seen from `w` -/
def Col (C : Cov r d ℓ k n E T) (w : Fin n) (a : Fin k) (z : Fin n) (κ : Cut r d ℓ) : Prop :=
  ∃ i x, (C.ρ w i).g x = z ∧ (C.ρ w i).κ a x = κ

lemma Col.unique {C : Cov r d ℓ k n E T} {w z : Fin n} {a : Fin k} {κ κ' : Cut r d ℓ}
    (h : Col C w a z κ) (h' : Col C w a z κ') : κ = κ' := by
  obtain ⟨i, x, h1, h2⟩ := h
  obtain ⟨i', x', h1', h2'⟩ := h'
  have := C.inj w (a₁ := (i, x)) (a₂ := (i', x')) (by simp [h1, h1'])
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  rw [← h2, ← h2']

lemma Col.adj {C : Cov r d ℓ k n E T} {w z : Fin n} {a : Fin k} {κ : Cut r d ℓ}
    (h : Col C w a z κ) : E w z := by
  obtain ⟨i, x, h1, _⟩ := h; rw [← h1]; exact C.mem w i x

lemma Col.mem_cutsAt {C : Cov r d ℓ k n E T} {w z : Fin n} {a : Fin k} {κ : Cut r d ℓ}
    (h : Col C w a z κ) : κ ∈ cutsAt r d ℓ z := by
  obtain ⟨i, x, h1, h2⟩ := h
  have := (C.ρ w i).part a x
  rw [h1, h2] at this
  exact this.mem_cutsAt

abbrev Pd (r d ℓ k n : ℕ) := Fin n → Fin k → Fin k → Cut r d ℓ → Cut r d ℓ → Prop

/-- `w` has in every part of the cut `κ` a neighbour of the same colour that is good -/
def step (C : Cov r d ℓ k n E T) (C' : Cov r d ℓ k n E' T) (G : Pd r d ℓ k n) : Pd r d ℓ k n :=
  fun w a b κ κ' => ∀ i, ∃ z, Col C w a z κ ∧ Col C' z b w κ' ∧ InPart κ i z ∧ G z b a κ' κ

def Bad (C : Cov r d ℓ k n E T) (C' : Cov r d ℓ k n E' T) (G : Pd r d ℓ k n)
    (w z : Fin n) (a b : Fin k) : Prop :=
  ¬ ∃ κ κ', Col C w a z κ ∧ Col C' z b w κ' ∧ G w a b κ κ'

noncomputable def cnt {α : Type*} [Fintype α] (p : α → Prop) : ℝ := ((univ.filter p).card : ℝ)

lemma cnt_eq_card {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    cnt p = ((univ.filter p).card : ℝ) := by
  unfold cnt; congr!

lemma cnt_nonneg {α : Type*} [Fintype α] (p : α → Prop) : 0 ≤ cnt p := by unfold cnt; positivity

lemma cnt_mono {α : Type*} [Fintype α] {p q : α → Prop} (h : ∀ x, p x → q x) : cnt p ≤ cnt q := by
  unfold cnt
  exact_mod_cast Finset.card_le_card fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact h x hx

lemma cnt_or {α : Type*} [Fintype α] (p q : α → Prop) : cnt (fun x => p x ∨ q x) ≤ cnt p + cnt q := by
  simp only [cnt_eq_card]
  have h : (univ.filter fun x => p x ∨ q x) ⊆ univ.filter p ∪ univ.filter q := fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢; exact hx
  exact_mod_cast (Finset.card_le_card h).trans (Finset.card_union_le _ _)

lemma cnt_swap {α β : Type*} [Fintype α] [Fintype β] (p : α → β → Prop) :
    ∑ x, cnt (fun y => p x y) = ∑ y, cnt (fun x => p x y) := by
  unfold cnt
  simp only [Finset.card_filter]
  push_cast
  exact Finset.sum_comm

lemma sum_card_le_disj {ι α : Type*} (S : Finset ι) (f : ι → Finset α) (D : Finset α)
    (hsub : ∀ i ∈ S, f i ⊆ D) (hd : ∀ i ∈ S, ∀ j ∈ S, ∀ x, x ∈ f i → x ∈ f j → i = j) :
    ∑ i ∈ S, (f i).card ≤ D.card := by
  rw [← Finset.card_biUnion]
  · exact Finset.card_le_card (Finset.biUnion_subset.2 hsub)
  · intro i hi j hj hij
    change Disjoint (f i) (f j)
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact hij (hd i hi j hj x h1 h2)

/-- sums over the regular sets of `w` -/
lemma sum_regs_le (C : Cov r d ℓ k n E T) (w : Fin n) (Q : Fin n → Prop) :
    ∑ i : Fin (C.m w), cnt (fun x : W r k => Q ((C.ρ w i).g x)) ≤ cnt (fun z => E w z ∧ Q z) := by
  have := sum_card_le_disj (univ : Finset (Fin (C.m w)))
    (fun i => (univ.filter fun x : W r k => Q ((C.ρ w i).g x)).image (C.ρ w i).g)
    (univ.filter fun z => E w z ∧ Q z)
    (by
      intro i _ z hz
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      obtain ⟨x, h1, rfl⟩ := hz
      exact ⟨C.mem w i x, h1⟩)
    (by
      intro i _ j _ z h1 h2
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      obtain ⟨x, _, hx⟩ := h1
      obtain ⟨y, _, hy⟩ := h2
      have := C.inj w (a₁ := (i, x)) (a₂ := (j, y)) (by simp [hx, hy])
      exact congrArg Prod.fst this)
  simp only [Finset.card_image_of_injective _ (C.ρ w _).inj] at this
  have h := (Nat.cast_le (α := ℝ)).2 this
  rw [Nat.cast_sum] at h
  simp only [cnt_eq_card]
  exact h

lemma few_cnt (C : Cov r d ℓ k n E T) (w : Fin n) (a : Fin k) :
    cnt (fun z => E w z ∧ ∀ κ, ¬ Col C w a z κ) ≤ T := by
  refine le_trans (cnt_mono (q := fun z => E w z ∧ ∀ i x, (C.ρ w i).g x ≠ z) ?_) ?_
  · rintro z ⟨h1, h2⟩
    exact ⟨h1, fun i x hx => h2 _ ⟨i, x, hx, rfl⟩⟩
  · unfold cnt; exact_mod_cast C.few w

/-- one vertex `w` and one level `b` of the other side -/
lemma local_step (hr : 0 < r) (C : Cov r d ℓ k n E T) (C' : Cov r d ℓ k n E' T) (G : Pd r d ℓ k n)
    (M : ℕ) (hM3 : 3 ≤ M) (hM : ∀ u : Fin n, (cutsAt r d ℓ u).card ≤ M) (w : Fin n) (b : Fin k) :
    ∑ a, cnt (fun z => E w z ∧ Bad C C' (step C C' G) w z a b) ≤
      k * T + ∑ a : Fin k, cnt (fun z => E w z ∧ ∀ κ', ¬ Col C' z b w κ')
      + 2 * r * ∑ a, cnt (fun z => E w z ∧ Bad C' C G z w b a)
      + 8 * r * Real.log M * cnt (fun z => E w z) := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  let F : Fin (C.m w) → Cut r d ℓ → Finset (W r k) := fun i κ' =>
    univ.filter fun x => Col C' ((C.ρ w i).g x) b w κ'
  let Bs : Fin (C.m w) → Cut r d ℓ → Fin k → Finset (W r k) := fun i κ' a =>
    univ.filter fun x => Bad C' C G ((C.ρ w i).g x) w b a ∧ Col C' ((C.ρ w i).g x) b w κ'
  let Cs : Fin (C.m w) → Cut r d ℓ → Fin k → Finset (W r k) := fun i κ' a =>
    univ.filter fun x => Bad C C' (step C C' G) w ((C.ρ w i).g x) a b ∧ Col C' ((C.ρ w i).g x) b w κ'
  -- the word lemma on each regular set and colour
  have hw : ∀ i κ', ∑ a, ((Cs i κ' a).card : ℝ) ≤
      2 * r * ∑ a, ((Bs i κ' a).card : ℝ) + 8 * r * Phi k (F i κ') := by
    intro i κ'
    refine word_lemma hr k (F i κ') (Bs i κ') (Cs i κ') ?_
    intro a x hx
    simp only [Cs, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨hbad, hcol⟩ := hx
    refine ⟨by simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]; exact hcol, ?_⟩
    have hcolC : ∀ y, Col C w a ((C.ρ w i).g y) ((C.ρ w i).κ a y) := fun y => ⟨i, y, rfl, rfl⟩
    have hns : ¬ step C C' G w a b ((C.ρ w i).κ a x) κ' := fun hs =>
      hbad ⟨_, κ', hcolC x, hcol, hs⟩
    unfold step at hns
    push Not at hns
    obtain ⟨j, hj⟩ := hns
    refine ⟨j, fun x' hx' hpre hxj => ?_⟩
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
    simp only [Bs, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, hx'⟩
    have hk : (C.ρ w i).κ a x' = (C.ρ w i).κ a x := (C.ρ w i).pre a x x' hpre
    have hcol' := hcolC x'
    have hpart := (C.ρ w i).part a x'
    rw [hxj, hk] at hpart
    rw [hk] at hcol'
    have hnG := hj _ hcol' hx' hpart
    rintro ⟨κ1, κ2, h1, h2, h3⟩
    rw [h1.unique hx', h2.unique hcol'] at h3
    exact hnG h3
  -- splitting the bad edges at `w`
  have split : ∀ a, cnt (fun z => E w z ∧ Bad C C' (step C C' G) w z a b) ≤
      T + cnt (fun z => E w z ∧ ∀ κ', ¬ Col C' z b w κ')
        + ∑ i, ∑ κ' ∈ cutsAt r d ℓ w, ((Cs i κ' a).card : ℝ) := by
    intro a
    have h1 : cnt (fun z => E w z ∧ Bad C C' (step C C' G) w z a b) ≤
        cnt (fun z => (E w z ∧ ∀ κ, ¬ Col C w a z κ) ∨ ((E w z ∧ ∀ κ', ¬ Col C' z b w κ') ∨
          ∃ i, ∃ κ' ∈ cutsAt r d ℓ w, ∃ x ∈ Cs i κ' a, (C.ρ w i).g x = z)) := by
      refine cnt_mono ?_
      rintro z ⟨hE, hb⟩
      by_cases c1 : ∀ κ, ¬ Col C w a z κ
      · exact Or.inl ⟨hE, c1⟩
      · by_cases c2 : ∀ κ', ¬ Col C' z b w κ'
        · exact Or.inr (Or.inl ⟨hE, c2⟩)
        · push Not at c1 c2
          obtain ⟨κ, i, x, hx, _⟩ := c1
          obtain ⟨κ', hκ'⟩ := c2
          refine Or.inr (Or.inr ⟨i, κ', hκ'.mem_cutsAt, x, ?_, hx⟩)
          simp only [Cs, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hx]; exact ⟨hb, hκ'⟩
    have h3 : cnt (fun z => ∃ i, ∃ κ' ∈ cutsAt r d ℓ w, ∃ x ∈ Cs i κ' a, (C.ρ w i).g x = z) ≤
        ∑ i, ∑ κ' ∈ cutsAt r d ℓ w, ((Cs i κ' a).card : ℝ) := by
      have : (univ.filter fun z => ∃ i, ∃ κ' ∈ cutsAt r d ℓ w, ∃ x ∈ Cs i κ' a, (C.ρ w i).g x = z)
          ⊆ univ.biUnion fun i => (cutsAt r d ℓ w).biUnion fun κ' => (Cs i κ' a).image (C.ρ w i).g := by
        intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
        exact hz
      have h4 := (Finset.card_le_card this).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun i _ => Finset.card_biUnion_le.trans
          (Finset.sum_le_sum fun κ' _ => Finset.card_image_le)))
      have h5 := (Nat.cast_le (α := ℝ)).2 h4
      simp only [Nat.cast_sum] at h5
      simp only [cnt_eq_card]
      exact h5
    have h5 := cnt_or (fun z => E w z ∧ ∀ κ, ¬ Col C w a z κ) (fun z => (E w z ∧ ∀ κ', ¬ Col C' z b w κ') ∨
          ∃ i, ∃ κ' ∈ cutsAt r d ℓ w, ∃ x ∈ Cs i κ' a, (C.ρ w i).g x = z)
    have h6 := cnt_or (fun z => E w z ∧ ∀ κ', ¬ Col C' z b w κ') (fun z =>
          ∃ i, ∃ κ' ∈ cutsAt r d ℓ w, ∃ x ∈ Cs i κ' a, (C.ρ w i).g x = z)
    have h7 := few_cnt C w a
    linarith
  -- the three sums
  have sB : ∑ i, ∑ κ' ∈ cutsAt r d ℓ w, ∑ a, ((Bs i κ' a).card : ℝ) ≤
      ∑ a, cnt (fun z => E w z ∧ Bad C' C G z w b a) := by
    have : ∑ i, ∑ κ' ∈ cutsAt r d ℓ w, ∑ a, ((Bs i κ' a).card : ℝ)
        = ∑ a, ∑ i, ∑ κ' ∈ cutsAt r d ℓ w, ((Bs i κ' a).card : ℝ) := by
      rw [Finset.sum_comm (s := univ (α := Fin k))]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [this]
    refine Finset.sum_le_sum fun a _ => ?_
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (sum_regs_le C w fun z => Bad C' C G z w b a)
    unfold cnt
    have := sum_card_le_disj (cutsAt r d ℓ w) (fun κ' => Bs i κ' a)
      (univ.filter fun x => Bad C' C G ((C.ρ w i).g x) w b a)
      (by
        intro κ' _ x hx
        simp only [Bs, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx.1)
      (by
        intro κ1 _ κ2 _ x h1 h2
        simp only [Bs, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact h1.2.unique h2.2)
    exact_mod_cast this
  have sP : ∑ i, ∑ κ' ∈ cutsAt r d ℓ w, Phi k (F i κ') ≤ Real.log M * cnt (fun z => E w z) := by
    have hl : 0 ≤ Real.log M := Real.log_natCast_nonneg M
    calc ∑ i, ∑ κ' ∈ cutsAt r d ℓ w, Phi k (F i κ') ≤ ∑ i : Fin (C.m w), (r:ℝ)^k * Real.log M := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine phi_sum_le hr (cutsAt r d ℓ w) (F i) M (hM w) hM3 ?_
          have := sum_card_le_disj (cutsAt r d ℓ w) (F i) univ (by simp)
            (by
              intro κ1 _ κ2 _ x h1 h2
              simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              exact h1.unique h2)
          simpa using this
      _ = Real.log M * ∑ i : Fin (C.m w), cnt (fun x : W r k => True) := by
          unfold cnt; simp; ring
      _ ≤ Real.log M * cnt (fun z => E w z) := by
          have := sum_regs_le C w fun _ => True
          simp only [and_true] at this
          gcongr
  calc ∑ a, cnt (fun z => E w z ∧ Bad C C' (step C C' G) w z a b)
      ≤ ∑ a : Fin k, (T + cnt (fun z => E w z ∧ ∀ κ', ¬ Col C' z b w κ')
        + ∑ i, ∑ κ' ∈ cutsAt r d ℓ w, ((Cs i κ' a).card : ℝ)) := Finset.sum_le_sum fun a _ => split a
    _ = k * T + ∑ a : Fin k, cnt (fun z => E w z ∧ ∀ κ', ¬ Col C' z b w κ')
        + ∑ i, ∑ κ' ∈ cutsAt r d ℓ w, ∑ a, ((Cs i κ' a).card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        congr 1
        · simp
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
    _ ≤ k * T + ∑ a : Fin k, cnt (fun z => E w z ∧ ∀ κ', ¬ Col C' z b w κ')
        + ∑ i, ∑ κ' ∈ cutsAt r d ℓ w, (2 * r * ∑ a, ((Bs i κ' a).card : ℝ) + 8 * r * Phi k (F i κ')) := by
        gcongr with i _ κ' _
        exact hw i κ'
    _ = k * T + ∑ a : Fin k, cnt (fun z => E w z ∧ ∀ κ', ¬ Col C' z b w κ')
        + (2 * r * ∑ i, ∑ κ' ∈ cutsAt r d ℓ w, ∑ a, ((Bs i κ' a).card : ℝ)
          + 8 * r * ∑ i, ∑ κ' ∈ cutsAt r d ℓ w, Phi k (F i κ')) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
        have h1 := mul_le_mul_of_nonneg_left sB (by positivity : (0:ℝ) ≤ 2 * r)
        have h2 := mul_le_mul_of_nonneg_left sP (by positivity : (0:ℝ) ≤ 8 * r)
        linarith

end step

/-! ## Part 5: the global recursion and the embedding -/
section global
open Finset Classical

variable {r d ℓ k n : ℕ} {E E' : Fin n → Fin n → Prop} {T : ℕ}

noncomputable def badsum (C : Cov r d ℓ k n E T) (C' : Cov r d ℓ k n E' T) (G : Pd r d ℓ k n) : ℝ :=
  ∑ w, ∑ b, ∑ a, cnt (fun z => E w z ∧ Bad C C' G w z a b)

lemma cnt_congr {α : Type*} [Fintype α] {p q : α → Prop} (h : ∀ x, p x ↔ q x) : cnt p = cnt q :=
  le_antisymm (cnt_mono fun x => (h x).1) (cnt_mono fun x => (h x).2)

/-- edges `w z` with `w` outside the regular sets at `z` -/
lemma few_other (C' : Cov r d ℓ k n E' T) (hE : ∀ w z, E w z ↔ E' z w) :
    ∑ w : Fin n, ∑ b : Fin k, ∑ _a : Fin k, cnt (fun z => E w z ∧ ∀ κ', ¬ Col C' z b w κ')
      ≤ n * k * k * T := by
  calc ∑ w : Fin n, ∑ b : Fin k, ∑ _a : Fin k, cnt (fun z => E w z ∧ ∀ κ', ¬ Col C' z b w κ')
      = ∑ b : Fin k, ∑ _a : Fin k, ∑ w : Fin n, cnt (fun z => E w z ∧ ∀ κ', ¬ Col C' z b w κ') := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ b : Fin k, ∑ _a : Fin k, ∑ z : Fin n, cnt (fun w => E' z w ∧ ∀ κ', ¬ Col C' z b w κ') := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun _ _ => ?_
        rw [cnt_swap]
        exact Finset.sum_congr rfl fun z _ => cnt_congr fun w => by rw [hE]
    _ ≤ ∑ b : Fin k, ∑ _a : Fin k, ∑ z : Fin n, (T : ℝ) := by
        gcongr with b _ a _ z _
        exact few_cnt C' z b
    _ = _ := by simp; ring

lemma badsum_swap (C : Cov r d ℓ k n E T) (C' : Cov r d ℓ k n E' T) (hE : ∀ w z, E w z ↔ E' z w)
    (G : Pd r d ℓ k n) :
    ∑ w : Fin n, ∑ b : Fin k, ∑ a : Fin k, cnt (fun z => E w z ∧ Bad C' C G z w b a)
      = badsum C' C G := by
  unfold badsum
  calc ∑ w : Fin n, ∑ b : Fin k, ∑ a : Fin k, cnt (fun z => E w z ∧ Bad C' C G z w b a)
      = ∑ b : Fin k, ∑ a : Fin k, ∑ w : Fin n, cnt (fun z => E w z ∧ Bad C' C G z w b a) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ b : Fin k, ∑ a : Fin k, ∑ z : Fin n, cnt (fun w => E' z w ∧ Bad C' C G z w b a) := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        rw [cnt_swap]
        exact Finset.sum_congr rfl fun z _ => cnt_congr fun w => by rw [hE]
    _ = ∑ a : Fin k, ∑ b : Fin k, ∑ z : Fin n, cnt (fun w => E' z w ∧ Bad C' C G z w b a) :=
        Finset.sum_comm
    _ = ∑ z : Fin n, ∑ a : Fin k, ∑ b : Fin k, cnt (fun w => E' z w ∧ Bad C' C G z w b a) := by
        rw [Finset.sum_comm (s := (univ : Finset (Fin n)))]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

lemma global_step (hr : 0 < r) (C : Cov r d ℓ k n E T) (C' : Cov r d ℓ k n E' T)
    (hE : ∀ w z, E w z ↔ E' z w) (G : Pd r d ℓ k n)
    (M : ℕ) (hM3 : 3 ≤ M) (hM : ∀ u : Fin n, (cutsAt r d ℓ u).card ≤ M) :
    badsum C C' (step C C' G) ≤ 2 * n * k * k * T + 8 * r * Real.log M * k * ∑ w, cnt (fun z => E w z)
      + 2 * r * badsum C' C G := by
  have h1 : badsum C C' (step C C' G) ≤ ∑ w : Fin n, ∑ b : Fin k,
      (k * T + ∑ a : Fin k, cnt (fun z => E w z ∧ ∀ κ', ¬ Col C' z b w κ')
      + 2 * r * ∑ a, cnt (fun z => E w z ∧ Bad C' C G z w b a)
      + 8 * r * Real.log M * cnt (fun z => E w z)) :=
    Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun b _ => local_step hr C C' G M hM3 hM w b
  have h2 := few_other C' hE
  have h3 := badsum_swap C C' hE G
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  rw [h3] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at h1 h2
  linarith

/-- good vertices of both sides after `h` rounds -/
def gp (C : Cov r d ℓ k n E T) (C' : Cov r d ℓ k n E' T) : ℕ → Pd r d ℓ k n × Pd r d ℓ k n
  | 0 => (fun _ _ _ _ _ => True, fun _ _ _ _ _ => True)
  | h+1 => (step C C' (gp C C' h).2, step C' C (gp C C' h).1)

lemma badsum_zero (C : Cov r d ℓ k n E T) (C' : Cov r d ℓ k n E' T) (hE : ∀ w z, E w z ↔ E' z w) :
    badsum C C' (fun _ _ _ _ _ => True) ≤ 2 * n * k * k * T := by
  have h1 : badsum C C' (fun _ _ _ _ _ => True) ≤ ∑ w : Fin n, ∑ b : Fin k, ∑ a : Fin k,
      ((T : ℝ) + cnt (fun z => E w z ∧ ∀ κ', ¬ Col C' z b w κ')) := by
    refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun a _ => ?_
    have h2 : cnt (fun z => E w z ∧ Bad C C' (fun _ _ _ _ _ => True) w z a b) ≤
        cnt (fun z => (E w z ∧ ∀ κ, ¬ Col C w a z κ) ∨ (E w z ∧ ∀ κ', ¬ Col C' z b w κ')) := by
      refine cnt_mono ?_
      rintro z ⟨h, hb⟩
      by_cases c1 : ∀ κ, ¬ Col C w a z κ
      · exact Or.inl ⟨h, c1⟩
      · refine Or.inr ⟨h, fun κ' hκ' => ?_⟩
        push Not at c1
        obtain ⟨κ, hκ⟩ := c1
        exact hb ⟨κ, κ', hκ, hκ', trivial⟩
    have h3 := cnt_or (fun z => E w z ∧ ∀ κ, ¬ Col C w a z κ) (fun z => E w z ∧ ∀ κ', ¬ Col C' z b w κ')
    have h4 := few_cnt C w a
    linarith
  have h2 := few_other C' hE
  simp only [Finset.sum_add_distrib] at h1
  have h5 : ∑ _w : Fin n, ∑ _b : Fin k, ∑ _a : Fin k, (T:ℝ) = n * k * k * T := by simp; ring
  rw [h5] at h1
  linarith

lemma badsum_gp (hr : 0 < r) (C : Cov r d ℓ k n E T) (C' : Cov r d ℓ k n E' T)
    (hE : ∀ w z, E w z ↔ E' z w)
    (M : ℕ) (hM3 : 3 ≤ M) (hM : ∀ u : Fin n, (cutsAt r d ℓ u).card ≤ M) (h : ℕ) :
    badsum C C' (gp C C' h).1 ≤ (2 * n * k * k * T + 8 * r * Real.log M * k * ∑ w, cnt (fun z => E w z))
        * (2 * r + 1) ^ h ∧
    badsum C' C (gp C C' h).2 ≤ (2 * n * k * k * T + 8 * r * Real.log M * k * ∑ w, cnt (fun z => E w z))
        * (2 * r + 1) ^ h := by
  have hE' : ∀ w z, E' w z ↔ E z w := fun w z => (hE z w).symm
  have hdeg : ∑ w, cnt (fun z => E' w z) = ∑ w, cnt (fun z => E w z) := by
    rw [cnt_swap]
    exact Finset.sum_congr rfl fun z _ => cnt_congr fun w => hE' w z
  have hlog : 0 ≤ Real.log M := Real.log_natCast_nonneg M
  have hs : 0 ≤ ∑ w, cnt (fun z => E w z) := Finset.sum_nonneg fun w _ => cnt_nonneg _
  set D := 2 * n * k * k * T + 8 * r * Real.log M * k * ∑ w, cnt (fun z => E w z) with hD
  have hx : 0 ≤ 8 * r * Real.log M * k * ∑ w, cnt (fun z => E w z) := by positivity
  have hy : (0:ℝ) ≤ 2 * n * k * k * T := by positivity
  have hD0 : 0 ≤ D := by linarith
  induction h with
  | zero =>
    have a1 := badsum_zero C C' hE
    have a2 := badsum_zero C' C hE'
    simp only [gp, pow_zero, mul_one]
    constructor <;> linarith
  | succ h ih =>
    obtain ⟨i1, i2⟩ := ih
    have a1 := global_step hr C C' hE (gp C C' h).2 M hM3 hM
    have a2 := global_step hr C' C hE' (gp C C' h).1 M hM3 hM
    rw [hdeg] at a2
    have hr' : (0:ℝ) < r := by exact_mod_cast hr
    have hp : (1:ℝ) ≤ (2 * r + 1) ^ h := one_le_pow₀ (by linarith)
    have hDp : D ≤ D * (2 * r + 1) ^ h := le_mul_of_one_le_right hD0 hp
    have e : D * (2 * r + 1) ^ (h+1) = 2 * r * (D * (2 * r + 1) ^ h) + D * (2 * r + 1) ^ h := by ring
    have j1 := mul_le_mul_of_nonneg_left i1 (by positivity : (0:ℝ) ≤ 2 * r)
    have j2 := mul_le_mul_of_nonneg_left i2 (by positivity : (0:ℝ) ≤ 2 * r)
    simp only [gp]
    rw [e]
    constructor <;> linarith

/-- a good vertex exists when the graph has enough edges -/
lemma exists_good (hr : 0 < r) (C : Cov r d ℓ k n E T) (C' : Cov r d ℓ k n E' T)
    (hE : ∀ w z, E w z ↔ E' z w)
    (M : ℕ) (hM3 : 3 ≤ M) (hM : ∀ u : Fin n, (cutsAt r d ℓ u).card ≤ M) (h : ℕ)
    (hbig : (2 * n * k * k * T + 8 * r * Real.log M * k * ∑ w, cnt (fun z => E w z)) * (2 * r + 1) ^ h
      < k * k * ∑ w, cnt (fun z => E w z)) :
    ∃ w a b κ κ', (gp C C' h).1 w a b κ κ' := by
  by_contra hc
  push Not at hc
  have h1 := (badsum_gp hr C C' hE M hM3 hM h).1
  have h2 : badsum C C' (gp C C' h).1 = k * k * ∑ w, cnt (fun z => E w z) := by
    unfold badsum
    have : ∀ w a b, cnt (fun z => E w z ∧ Bad C C' (gp C C' h).1 w z a b) = cnt (fun z => E w z) := by
      intro w a b
      refine cnt_congr fun z => ⟨fun h => h.1, fun hz => ⟨hz, ?_⟩⟩
      rintro ⟨κ, κ', _, _, h3⟩
      exact hc _ _ _ _ _ h3
    simp only [this]
    simp [← Finset.mul_sum]; ring
  linarith

lemma gp_mono (C : Cov r d ℓ k n E T) (C' : Cov r d ℓ k n E' T) (h : ℕ) :
    (∀ w a b κ κ', (gp C C' (h+1)).1 w a b κ κ' → (gp C C' h).1 w a b κ κ') ∧
    (∀ w a b κ κ', (gp C C' (h+1)).2 w a b κ κ' → (gp C C' h).2 w a b κ κ') := by
  induction h with
  | zero => exact ⟨fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩
  | succ h ih =>
    constructor
    · intro w a b κ κ' hg i
      obtain ⟨z, h1, h2, h3, h4⟩ := hg i
      exact ⟨z, h1, h2, h3, ih.2 _ _ _ _ _ h4⟩
    · intro w a b κ κ' hg i
      obtain ⟨z, h1, h2, h3, h4⟩ := hg i
      exact ⟨z, h1, h2, h3, ih.1 _ _ _ _ _ h4⟩

lemma exists_Cov (hr : 0 < r) (hd : 0 < d) (hn : n ≤ d ^ ℓ) (E : Fin n → Fin n → Prop) :
    Nonempty (Cov r d ℓ k n E ((2 * r) ^ (ℓ + k))) := by
  have h := fun w => exists_cover (k := k) (ℓ := ℓ) hr hd hn _ (univ.filter fun z => E w z) le_rfl
  choose m ρ h1 h2 h3 using h
  refine ⟨⟨m, ρ, h1, fun w i x => (Finset.mem_filter.1 (h2 w i x)).2, fun w => ?_⟩⟩
  refine le_trans (Finset.card_le_card fun z hz => ?_) (h3 w)
  simpa using hz

/-- **From a good vertex to a copy of the pattern.** `A` is the relation "row `i`, column `j` is a one". -/
lemma copy_of_good {s t : ℕ} (hs : s ≤ r) (ht : t ≤ r) (P : Fin s → Fin t → Prop)
    (F : SimpleGraph (Fin s ⊕ Fin t)) (hF : F.IsAcyclic) (hP : ∀ i j, P i j → F.Adj (.inl i) (.inr j))
    (hF1 : ∀ i i', ¬ F.Adj (.inl i) (.inl i')) (hF2 : ∀ j j', ¬ F.Adj (.inr j) (.inr j'))
    (C : Cov r d ℓ k n E T) (C' : Cov r d ℓ k n E' T) (hr : 0 < r)
    (hg : ∃ w a b κ κ', (gp C C' (s + t + 2)).1 w a b κ κ') :
    ∃ f : Fin s → Fin n, ∃ g : Fin t → Fin n, StrictMono f ∧ StrictMono g ∧
      ∀ i j, P i j → E (g j) (f i) := by
  obtain ⟨w0, a, b, κ, κ', hw0⟩ := hg
  -- targets: `inl` = rows (seen from `C'`), `inr` = columns (seen from `C`)
  let good : ℕ → Fin n ⊕ Fin n → Prop := fun h z => match z with
    | .inl u => (gp C C' h).2 u b a κ' κ
    | .inr v => (gp C C' h).1 v a b κ κ'
  let cls : Fin s ⊕ Fin t → Fin n ⊕ Fin n → Prop := fun x z => match x, z with
    | .inl i, .inl u => InPart κ (Fin.castLE hs i) u
    | .inr j, .inr v => InPart κ' (Fin.castLE ht j) v
    | _, _ => False
  let R : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Prop := fun z z' => match z, z' with
    | .inl u, .inr v => E v u
    | .inr v, .inl u => E v u
    | _, _ => False
  have key := embed hF cls R good
    (by rintro (u | u) (v | v) h <;> exact h)
    (by
      rintro h (u | v) hz
      · exact (gp_mono C C' h).2 _ _ _ _ _ hz
      · exact (gp_mono C C' h).1 _ _ _ _ _ hz)
    (s + t)
    (by
      have z1 : ∀ i : Fin r, ∃ u, InPart κ i u.val ∧ (gp C C' (s+t+1)).2 u b a κ' κ := fun i => by
        obtain ⟨u, _, _, h3, h4⟩ := hw0 i; exact ⟨u, h3, h4⟩
      rintro (i | j)
      · obtain ⟨u, h1, h2⟩ := z1 (Fin.castLE hs i)
        exact ⟨.inl u, h1, (gp_mono C C' _).2 _ _ _ _ _ h2⟩
      · obtain ⟨u, _, h2⟩ := z1 ⟨0, hr⟩
        obtain ⟨v, _, _, h3, h4⟩ := h2 (Fin.castLE ht j)
        exact ⟨.inr v, h3, h4⟩)
    (by
      rintro h (i | j) (i' | j') (u | v) hadj hc hz
      · exact absurd hadj (hF1 _ _)
      · exact hc.elim
      · obtain ⟨v, h1, h2, h3, h4⟩ := hz (Fin.castLE ht j')
        exact ⟨.inr v, h3, h2.adj, h4⟩
      · exact hc.elim
      · exact hc.elim
      · obtain ⟨u, h1, h2, h3, h4⟩ := hz (Fin.castLE hs i')
        exact ⟨.inl u, h3, h1.adj, h4⟩
      · exact hc.elim
      · exact absurd hadj (hF2 _ _))
    (s + t) univ (by simp) le_rfl
  obtain ⟨φ, h1, h2⟩ := key
  have hl : ∀ i : Fin s, ∃ u, φ (.inl i) = .inl u ∧ InPart κ (Fin.castLE hs i) u.val := fun i => by
    have := (h1 (.inl i) (Finset.mem_univ _)).1
    rcases hφ : φ (.inl i) with u | v
    · rw [hφ] at this; exact ⟨u, rfl, this⟩
    · rw [hφ] at this; exact this.elim
  have hrr : ∀ j : Fin t, ∃ v, φ (.inr j) = .inr v ∧ InPart κ' (Fin.castLE ht j) v.val := fun j => by
    have := (h1 (.inr j) (Finset.mem_univ _)).1
    rcases hφ : φ (.inr j) with u | v
    · rw [hφ] at this; exact this.elim
    · rw [hφ] at this; exact ⟨v, rfl, this⟩
  choose f hf1 hf2 using hl
  choose g hg1 hg2 using hrr
  refine ⟨f, g, ?_, ?_, ?_⟩
  · intro i i' hii
    exact (hf2 i).lt (hf2 i') (show (Fin.castLE hs i).val < (Fin.castLE hs i').val from hii)
  · intro j j' hjj
    exact (hg2 j).lt (hg2 j') (show (Fin.castLE ht j).val < (Fin.castLE ht j').val from hjj)
  · intro i j hij
    have := h2 (.inl i) (Finset.mem_univ _) (.inr j) (Finset.mem_univ _) (hP i j hij)
    rw [hf1, hg1] at this
    exact this

end global

end PT

/-! ## The statement: 0-1 matrices, patterns, the extremal function -/
namespace PachTardos
open Finset

/-- `A` contains the pattern `P`: some rows `f 1 < f 2 < ...` and columns `g 1 < g 2 < ...` of `A`
have a one wherever `P` has a one. -/
def Contains {m n s t : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin s) (Fin t) Bool) : Prop :=
  ∃ (f : Fin s → Fin m) (g : Fin t → Fin n), StrictMono f ∧ StrictMono g ∧
    ∀ i j, P i j = true → A (f i) (g j) = true

/-- the number of ones of a 0-1 matrix -/
def weight {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) : ℕ :=
  (univ.filter fun p : Fin m × Fin n => A p.1 p.2 = true).card

/-- the bipartite graph of a pattern: rows and columns are the vertices, ones are the edges -/
def patternGraph {s t : ℕ} (P : Matrix (Fin s) (Fin t) Bool) : SimpleGraph (Fin s ⊕ Fin t) where
  Adj x y := match x, y with
    | .inl i, .inr j => P i j = true
    | .inr j, .inl i => P i j = true
    | _, _ => False
  symm := ⟨by rintro (i | j) (i' | j') h <;> exact h⟩
  loopless := ⟨by rintro (i | j) h <;> exact h⟩

/-- a pattern is acyclic when its bipartite graph is a forest -/
def IsAcyclicPattern {s t : ℕ} (P : Matrix (Fin s) (Fin t) Bool) : Prop := (patternGraph P).IsAcyclic

open Classical in
/-- `Ex n P`: the largest number of ones in an `n × n` 0-1 matrix that does not contain `P` -/
noncomputable def Ex {s t : ℕ} (n : ℕ) (P : Matrix (Fin s) (Fin t) Bool) : ℕ :=
  (univ.filter fun A : Matrix (Fin n) (Fin n) Bool => ¬ Contains A P).sup weight

/-- `Ex n P` is an upper bound for matrices avoiding `P` ... -/
theorem weight_le_Ex {s t n : ℕ} {P : Matrix (Fin s) (Fin t) Bool} {A : Matrix (Fin n) (Fin n) Bool}
    (h : ¬ Contains A P) : weight A ≤ Ex n P := by
  classical
  exact Finset.le_sup (f := weight) (Finset.mem_filter.2 ⟨Finset.mem_univ A, h⟩)

/-- ... and it is attained as soon as `P` has a one. -/
theorem exists_weight_eq_Ex {s t : ℕ} (n : ℕ) (P : Matrix (Fin s) (Fin t) Bool)
    (hP : ∃ i j, P i j = true) : ∃ A : Matrix (Fin n) (Fin n) Bool, ¬ Contains A P ∧ weight A = Ex n P := by
  classical
  have hne : (univ.filter fun A : Matrix (Fin n) (Fin n) Bool => ¬ Contains A P).Nonempty := by
    refine ⟨fun _ _ => false, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    rintro ⟨f, g, _, _, h⟩
    obtain ⟨i, j, hij⟩ := hP
    exact absurd (h i j hij) (by simp)
  obtain ⟨A, hA, h⟩ := Finset.exists_mem_eq_sup _ hne weight
  exact ⟨A, (Finset.mem_filter.1 hA).2, h.symm⟩

lemma weight_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    (weight A : ℝ) = ∑ w : Fin n, PT.cnt (fun z : Fin n => A z w = true) := by
  classical
  simp only [PT.cnt_eq_card, weight, Finset.card_filter]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  push_cast
  rfl

/-- the quantitative core -/
theorem core {s t : ℕ} (P : Matrix (Fin s) (Fin t) Bool) (hP : IsAcyclicPattern P) :
    ∃ Q : ℕ, 1 ≤ Q ∧ ∀ (ℓ n : ℕ), 1 ≤ ℓ → n ≤ (2 ^ ℓ) ^ ℓ → ∀ A : Matrix (Fin n) (Fin n) Bool,
      n * Q ^ ℓ < weight A → Contains A P := by
  classical
  set r := s + t + 1 with hr
  set h := s + t + 2 with hh
  set L := (2 * r + 1) ^ h with hL
  set c := 32 * r * (2 * r + 5) * L with hc
  have hr0 : 0 < r := by omega
  have hL0 : 0 < L := by positivity
  have hc0 : 0 < c := by positivity
  refine ⟨8 * L * (2 * r) ^ (1 + c), Nat.one_le_iff_ne_zero.2 (by positivity), ?_⟩
  intro ℓ n hℓ hn A hA
  set k := c * ℓ with hk
  set d := 2 ^ ℓ with hd
  set T := (2 * r) ^ (ℓ + k) with hT
  have hd0 : 0 < d := by positivity
  obtain ⟨C⟩ := PT.exists_Cov (k := k) hr0 hd0 hn (fun w z : Fin n => A z w = true)
  obtain ⟨C'⟩ := PT.exists_Cov (k := k) hr0 hd0 hn (fun z w : Fin n => A z w = true)
  set M := 2 ^ ((2 * r + 5) * ℓ) with hM
  have hM3 : 3 ≤ M := by
    calc 3 ≤ 2 ^ 2 := by norm_num
      _ ≤ M := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hcut : ∀ u : Fin n, (PT.cutsAt r d ℓ u).card ≤ M := by
    intro u
    refine (PT.card_cutsAt r d ℓ u).trans ?_
    have h1 : ℓ ≤ 2 ^ ℓ := Nat.lt_two_pow_self.le
    have h2 : d + 1 ≤ 2 ^ (ℓ + 1) := by
      have : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
      rw [hd, pow_succ]; omega
    calc ℓ * (d + 1) ^ (r + 1) ≤ 2 ^ ℓ * (2 ^ (ℓ + 1)) ^ (r + 1) := by gcongr
      _ = 2 ^ (ℓ + (ℓ + 1) * (r + 1)) := by rw [← pow_mul, ← pow_add]
      _ ≤ M := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hlogM : Real.log M ≤ (2 * r + 5) * ℓ := by
    rw [hM]; push_cast
    rw [Real.log_pow]; push_cast
    have : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have h0 : (0:ℝ) ≤ (2 * r + 5) * ℓ := by positivity
    nlinarith
  -- the number of edges is large
  have he8 : 8 * n * L * T ≤ weight A := by
    refine le_trans ?_ hA.le
    have h1 : 8 * L ≤ (8 * L) ^ ℓ := Nat.le_self_pow (by omega) _
    have h2 : T = ((2 * r) ^ (1 + c)) ^ ℓ := by rw [hT, hk, ← pow_mul]; congr 1; ring
    calc 8 * n * L * T = n * (8 * L * T) := by ring
      _ ≤ n * ((8 * L) ^ ℓ * T) := by gcongr
      _ = n * (8 * L * (2 * r) ^ (1 + c)) ^ ℓ := by rw [h2, ← mul_pow]
  have hepos : 0 < weight A := by omega
  have hgood := PT.exists_good hr0 C C' (fun w z => Iff.rfl) M hM3 hcut h (by
    rw [← weight_eq_sum]
    set e : ℝ := (weight A : ℝ) with he
    have he0 : 0 < e := by rw [he]; exact_mod_cast hepos
    have hkpos : (0:ℝ) < k := by rw [hk]; exact_mod_cast (by positivity : 0 < c * ℓ)
    have hL' : ((2 * r + 1 : ℝ)) ^ h = L := by rw [hL]; push_cast; ring
    rw [hL']
    have hT' : (((2 * r) ^ (ℓ + k) : ℕ) : ℝ) = (T:ℝ) := by rw [hT]
    rw [hT']
    have e8 : 8 * (n:ℝ) * L * T ≤ e := by rw [he]; exact_mod_cast he8
    have ck : (k:ℝ) = 32 * r * (2 * r + 5) * L * ℓ := by rw [hk, hc]; push_cast; ring
    have b1 : 2 * (n:ℝ) * k * k * T * L ≤ k * k * e / 4 := by
      have := mul_le_mul_of_nonneg_left e8 (by positivity : (0:ℝ) ≤ k * k / 4)
      nlinarith
    have b2 : 8 * (r:ℝ) * Real.log M * k * e * L ≤ k * k * e / 4 := by
      have h1 : 8 * (r:ℝ) * Real.log M * k * e * L ≤ 8 * r * ((2 * r + 5) * ℓ) * k * e * L := by gcongr
      have h2 : 8 * (r:ℝ) * ((2 * r + 5) * ℓ) * k * e * L = (32 * r * (2 * r + 5) * L * ℓ) * k * e / 4 := by
        ring
      rw [h2, ← ck] at h1
      exact h1
    have b3 : 0 < k * k * e := by positivity
    nlinarith)
  obtain ⟨f, g, h1, h2, h3⟩ := PT.copy_of_good (s := s) (t := t) (by omega) (by omega)
    (fun i j => P i j = true) (patternGraph P) hP (fun i j hij => hij) (fun i i' hi => hi)
    (fun j j' hj => hj) C C' hr0 hgood
  exact ⟨f, g, h1, h2, h3⟩

lemma weight_le {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) : weight A ≤ n * n := by
  unfold weight
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- **The strong form.** For every acyclic pattern `P` there is a constant `C` with
`Ex(n,P) ≤ n * 2^(C * √(log₂ n))` for all `n ≥ 1`. -/
theorem strong_pach_tardos {s t : ℕ} (P : Matrix (Fin s) (Fin t) Bool) (hP : IsAcyclicPattern P) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (Ex n P : ℝ) ≤ n * (2:ℝ) ^ (C * √(Real.logb 2 n)) := by
  classical
  obtain ⟨Q, hQ, hcore⟩ := core P hP
  have hQ' : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hlQ : 0 ≤ Real.logb 2 Q := Real.logb_nonneg (by norm_num) hQ'
  refine ⟨2 * Real.logb 2 Q, fun n hn => ?_⟩
  rcases hn.eq_or_lt with h1 | h2
  · subst h1
    have : Ex 1 P ≤ 1 := by
      unfold Ex
      exact Finset.sup_le fun A _ => (weight_le A).trans (by norm_num)
    have h' : (Ex 1 P : ℝ) ≤ 1 := by exact_mod_cast this
    simpa using h'
  · have hn2 : (2:ℝ) ≤ n := by exact_mod_cast h2
    have hn0 : (0:ℝ) < n := by linarith
    set x := Real.logb 2 n with hx
    have hx1 : 1 ≤ x := by
      rw [hx, Real.le_logb_iff_rpow_le (by norm_num) hn0]; simpa using hn2
    set ℓ := ⌈√x⌉₊ with hℓ
    have hsq : 1 ≤ √x := by rw [Real.one_le_sqrt]; exact hx1
    have hℓ1 : 1 ≤ ℓ := by rw [hℓ, Nat.one_le_ceil_iff]; linarith
    have hℓx : √x ≤ ℓ := Nat.le_ceil _
    have hℓ2 : (ℓ:ℝ) ≤ 2 * √x := by
      have := Nat.ceil_lt_add_one (by linarith : (0:ℝ) ≤ √x)
      rw [← hℓ] at this; linarith
    have hnd : n ≤ (2 ^ ℓ) ^ ℓ := by
      have h3 : (n:ℝ) ≤ ((2:ℝ) ^ ℓ) ^ ℓ := by
        have h4 : x ≤ (ℓ * ℓ : ℕ) := by
          push_cast
          calc x = √x * √x := (Real.mul_self_sqrt (by linarith)).symm
            _ ≤ ℓ * ℓ := by gcongr
        rw [← pow_mul, ← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow (by norm_num) hn0]
        exact h4
      exact_mod_cast h3
    have hEx : Ex n P ≤ n * Q ^ ℓ := by
      unfold Ex
      refine Finset.sup_le fun A hA => ?_
      by_contra hc
      exact (Finset.mem_filter.1 hA).2 (hcore ℓ n hℓ1 hnd A (not_le.1 hc))
    calc (Ex n P : ℝ) ≤ n * (Q:ℝ) ^ ℓ := by exact_mod_cast hEx
      _ = n * (2:ℝ) ^ (Real.logb 2 Q * ℓ) := by
          rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by linarith),
            Real.rpow_natCast]
      _ ≤ n * (2:ℝ) ^ (2 * Real.logb 2 Q * √x) := by
          have : Real.logb 2 Q * ℓ ≤ 2 * Real.logb 2 Q * √x := by nlinarith
          gcongr
          norm_num

/-- **The weak Pach-Tardos conjecture.** For every acyclic pattern `P`, `Ex(n,P) ≤ n^(1+o(1))`. -/
theorem weak_pach_tardos {s t : ℕ} (P : Matrix (Fin s) (Fin t) Bool) (hP : IsAcyclicPattern P) :
    ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ n : ℕ, 1 ≤ n → (Ex n P : ℝ) ≤ (n:ℝ) ^ (1 + o n) := by
  obtain ⟨C, hC⟩ := strong_pach_tardos P hP
  refine ⟨fun n => C / √(Real.logb 2 n), ?_, fun n hn => ?_⟩
  · refine Filter.Tendsto.div_atTop tendsto_const_nhds ?_
    exact Real.tendsto_sqrt_atTop.comp
      ((Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
  · refine (hC n hn).trans (le_of_eq ?_)
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    rw [Real.rpow_add hn0, Real.rpow_one]
    congr 1
    have hx0 : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
    nth_rewrite 2 [← Real.rpow_logb (b := 2) (by norm_num) (by norm_num) hn0]
    rw [← Real.rpow_mul (by norm_num)]
    congr 1
    rcases hx0.eq_or_lt with h | h
    · rw [← h]; simp
    · have hs : √(Real.logb 2 n) ≠ 0 := (Real.sqrt_pos.2 h).ne'
      rw [mul_div_assoc', eq_div_iff hs, mul_assoc, Real.mul_self_sqrt hx0, mul_comm]

/-- The same with `ε`: for every `ε > 0` and all large `n`, `Ex(n,P) ≤ n^(1+ε)`. -/
theorem weak_pach_tardos_eps {s t : ℕ} (P : Matrix (Fin s) (Fin t) Bool) (hP : IsAcyclicPattern P)
    (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (Ex n P : ℝ) ≤ (n:ℝ) ^ (1 + ε) := by
  obtain ⟨o, ho, h⟩ := weak_pach_tardos P hP
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ho.eventually (gt_mem_nhds hε))
  refine ⟨max N 1, fun n hn => (h n (le_of_max_le_right hn)).trans ?_⟩
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  exact Real.rpow_le_rpow_of_exponent_le h1 (by have := hN n (le_of_max_le_left hn); linarith)

end PachTardos
