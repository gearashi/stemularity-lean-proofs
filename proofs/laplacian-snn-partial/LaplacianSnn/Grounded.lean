module

public import LaplacianSnn.Basic

@[expose] public section

/-!
# Grounded Laplacians (Lemma A.1 of arXiv:2609.26895), without matrix inverses
-/

open Finset

set_option linter.unusedSectionVars false

namespace Snn

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- the grounded Laplacian of `H[T]` with weights `b` -/
noncomputable def gl (H : SimpleGraph V) [DecidableRel H.Adj] (T : Finset V) (b : V → ℝ)
    (u : V → ℝ) (i : V) : ℝ :=
  b i * u i + ∑ j ∈ T.filter (H.Adj i), (u i - u j)

structure Grounded (H : SimpleGraph V) [DecidableRel H.Adj] (T : Finset V) (b : V → ℝ) : Prop where
  wt : ∀ i ∈ T, b i = 0 ∨ 1 ≤ b i
  con : ∀ S ⊆ T, S.Nonempty → (∀ i ∈ S, b i = 0) → ∃ i ∈ S, ∃ j ∈ T, j ∉ S ∧ H.Adj i j

namespace Grounded
variable {H : SimpleGraph V} [DecidableRel H.Adj] {T : Finset V} {b : V → ℝ}

lemma nonneg (h : Grounded H T b) {i : V} (hi : i ∈ T) : 0 ≤ b i := by
  rcases h.wt i hi with h | h <;> linarith

lemma maxp (h : Grounded H T b) (u : V → ℝ) (hu : ∀ i ∈ T, 0 ≤ gl H T b u i) :
    ∀ i ∈ T, 0 ≤ u i := by
  intro i0 hi0
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image T u ⟨i0, hi0⟩
  by_contra hneg
  push Not at hneg
  have hm0 : u m < 0 := lt_of_le_of_lt (hmin i0 hi0) hneg
  set S := T.filter fun i => u i = u m with hS
  have hST : S ⊆ T := Finset.filter_subset _ _
  have key : ∀ i ∈ S, b i = 0 ∧ ∀ j ∈ T, H.Adj i j → j ∈ S := by
    intro i hi
    have hi' := Finset.mem_filter.1 hi
    have h1 := hu i hi'.1
    unfold gl at h1
    have h2 : ∀ j ∈ T.filter (H.Adj i), u i - u j ≤ 0 := by
      intro j hj
      have := hmin j (Finset.mem_filter.1 hj).1
      rw [hi'.2]; linarith
    have h3 : b i * u i ≤ 0 := by
      rw [hi'.2]; exact mul_nonpos_of_nonneg_of_nonpos (h.nonneg hi'.1) hm0.le
    have h4 : ∑ j ∈ T.filter (H.Adj i), (u i - u j) ≤ 0 := Finset.sum_nonpos h2
    refine ⟨?_, fun j hj hij => ?_⟩
    · have : b i * u i = 0 := by linarith
      rcases mul_eq_zero.1 this with h5 | h5
      · exact h5
      · rw [hi'.2] at h5; exact absurd h5 hm0.ne
    · have h5 : ∑ j ∈ T.filter (H.Adj i), (u i - u j) = 0 := by linarith
      have h6 := (Finset.sum_eq_zero_iff_of_nonpos h2).1 h5 j (by simp [hj, hij])
      rw [hS, Finset.mem_filter]
      exact ⟨hj, by rw [← hi'.2]; linarith⟩
  obtain ⟨i, hi, j, hj, hjS, hij⟩ := h.con S hST ⟨m, by simp [hS, hm]⟩ fun i hi => (key i hi).1
  exact hjS ((key i hi).2 j hj hij)

lemma gl_add (u v : V → ℝ) (i : V) :
    gl H T b (fun k => u k + v k) i = gl H T b u i + gl H T b v i := by
  unfold gl
  have : ∀ j, u i + v i - (u j + v j) = (u i - u j) + (v i - v j) := fun j => by ring
  simp_rw [this, Finset.sum_add_distrib]; ring

lemma gl_smul (c : ℝ) (u : V → ℝ) (i : V) :
    gl H T b (fun k => c * u k) i = c * gl H T b u i := by
  unfold gl
  have : ∀ j, c * u i - c * u j = c * (u i - u j) := fun j => by ring
  simp_rw [this, ← Finset.mul_sum]; ring

lemma gl_const (c : ℝ) (i : V) : gl H T b (fun _ => c) i = c * b i := by
  unfold gl; simp; ring

lemma exists_sol (h : Grounded H T b) (f : V → ℝ) : ∃ u, ∀ i ∈ T, gl H T b u i = f i := by
  let Φ : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun u i => if i ∈ T then gl H T b u i else u i
      map_add' := by
        intro u v; ext i
        by_cases hi : i ∈ T
        · simp only [hi, ite_true, Pi.add_apply]; exact gl_add u v i
        · simp [hi]
      map_smul' := by
        intro c u; ext i
        by_cases hi : i ∈ T
        · simp only [hi, ite_true, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
          exact gl_smul c u i
        · simp [hi] }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have h1 : ∀ i ∈ T, gl H T b u i = 0 := by
      intro i hi
      have := congrFun hu i
      simpa [Φ, hi] using this
    have h2 := h.maxp u fun i hi => (h1 i hi).ge
    have h3 := h.maxp (fun k => (-1) * u k) fun i hi => by rw [gl_smul, h1 i hi]; simp
    ext i
    by_cases hi : i ∈ T
    · have := h2 i hi; have := h3 i hi; simp only [Pi.zero_apply]; linarith
    · have := congrFun hu i
      simpa [Φ, hi] using this
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.1 hinj) f
  refine ⟨u, fun i hi => ?_⟩
  have := congrFun hu i
  simpa [Φ, hi] using this

lemma pair_comm (S : Finset V) (f : V → V → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S.filter (H.Adj i), f i j = ∑ i ∈ S, ∑ j ∈ S.filter (H.Adj i), f j i := by
  rw [Finset.sum_comm' (s := S) (t := fun i => S.filter (H.Adj i)) (t' := S)
    (s' := fun j => S.filter (H.Adj j))]
  intro i j; simp [H.adj_comm]; tauto

lemma gl_symm (u v : V → ℝ) :
    ∑ i ∈ T, u i * gl H T b v i = ∑ i ∈ T, v i * gl H T b u i := by
  unfold gl
  have e : ∀ p q : V → ℝ, ∑ i ∈ T, p i * (b i * q i + ∑ j ∈ T.filter (H.Adj i), (q i - q j))
      = ∑ i ∈ T, (b i * p i * q i) + ∑ i ∈ T, ∑ j ∈ T.filter (H.Adj i), p i * q i
        - ∑ i ∈ T, ∑ j ∈ T.filter (H.Adj i), p i * q j := by
    intro p q
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add, Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, e, pair_comm T (fun i j => u i * v j)]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- equation (29): only the edges leaving `S` survive -/
lemma flow (u : V → ℝ) {S : Finset V} (hS : S ⊆ T) :
    ∑ i ∈ S, gl H T b u i = ∑ i ∈ S, b i * u i
      + ∑ i ∈ S, ∑ j ∈ (T \ S).filter (H.Adj i), (u i - u j) := by
  unfold gl
  rw [Finset.sum_add_distrib]
  congr 1
  have e : ∀ i, ∑ j ∈ T.filter (H.Adj i), (u i - u j)
      = ∑ j ∈ S.filter (H.Adj i), (u i - u j) + ∑ j ∈ (T \ S).filter (H.Adj i), (u i - u j) := by
    intro i
    rw [← Finset.sum_union]
    · congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨h1, h2⟩; by_cases h3 : j ∈ S <;> simp [h1, h2, h3]
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨hS h1, h2⟩
        · exact ⟨h1.1, h2⟩
    · rw [Finset.disjoint_left]; intro j; simp; tauto
  simp_rw [e]
  rw [Finset.sum_add_distrib]
  have h0 := pair_comm (H := H) S (fun i j => u i - u j)
  have h1 : ∑ i ∈ S, ∑ j ∈ S.filter (H.Adj i), (u j - u i)
      = - ∑ i ∈ S, ∑ j ∈ S.filter (H.Adj i), (u i - u j) := by
    simp_rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1] at h0
  linarith

/-- sum of the first squares -/
def sq (k : ℕ) : ℝ := ∑ i ∈ range k, ((i : ℝ) + 1) ^ 2

lemma sq_succ (k : ℕ) : sq (k + 1) = sq k + ((k : ℝ) + 1) ^ 2 := Finset.sum_range_succ _ _

lemma sq_mono {a b : ℕ} (h : a ≤ b) : sq a ≤ sq b :=
  Finset.sum_le_sum_of_subset_of_nonneg (by simpa using h) fun _ _ _ => by positivity

/-- the excess over a level `c` that is only exceeded where `b = 0` -/
lemma excess (h : Grounded H T b) {z : V → ℝ} (hz : ∀ i ∈ T, gl H T b z i = 1) :
    ∀ (m : ℕ) (c : ℝ), (T.filter fun i => c < z i).card = m → (∀ i ∈ T, c < z i → b i = 0) →
      ∑ i ∈ T.filter (fun i => c < z i), (z i - c) ≤ sq m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro c hm hb
    set U := T.filter fun i => c < z i with hU
    have hUT : U ⊆ T := Finset.filter_subset _ _
    rcases U.eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.sum_empty]; exact Finset.sum_nonneg fun _ _ => by positivity
    obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image U z hne
    have hv' := Finset.mem_filter.1 hv
    have hmpos : 0 < m := by rw [← hm]; exact hne.card_pos
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    -- the drop from the minimum over `U` to the level `c`
    have hdrop : z v - c ≤ (k : ℝ) + 1 := by
      have h1 := flow (H := H) (b := b) z hUT
      rw [Finset.sum_congr rfl fun i hi => hz i (hUT hi)] at h1
      have h2 : ∑ i ∈ U, b i * z i = 0 := Finset.sum_eq_zero fun i hi => by
        rw [hb i (hUT hi) (Finset.mem_filter.1 hi).2, zero_mul]
      rw [h2, zero_add] at h1
      obtain ⟨i, hi, j, hj, hjU, hij⟩ :=
        h.con U hUT hne fun i hi => hb i (hUT hi) (Finset.mem_filter.1 hi).2
      have hout : ∀ j ∈ T, j ∉ U → z j ≤ c := by
        intro j hj hjU; by_contra hc; push Not at hc; exact hjU (by simp [hU, hj, hc])
      have hterm : ∀ i ∈ U, ∀ j ∈ (T \ U).filter (H.Adj i), 0 ≤ z i - z j := by
        intro i hi j hj
        simp only [Finset.mem_filter, Finset.mem_sdiff] at hj
        have := hout j hj.1.1 hj.1.2
        have := (Finset.mem_filter.1 hi).2
        linarith
      have h3 : z i - z j ≤ ∑ j ∈ (T \ U).filter (H.Adj i), (z i - z j) :=
        Finset.single_le_sum (f := fun j => z i - z j) (hterm i hi) (by simp [hj, hjU, hij])
      have h4 : ∑ j ∈ (T \ U).filter (H.Adj i), (z i - z j)
          ≤ ∑ i ∈ U, ∑ j ∈ (T \ U).filter (H.Adj i), (z i - z j) :=
        Finset.single_le_sum (f := fun i => ∑ j ∈ (T \ U).filter (H.Adj i), (z i - z j))
          (fun i hi => Finset.sum_nonneg (hterm i hi)) hi
      have h5 := hout j hj hjU
      have h6 := hmin i hi
      have h7 : ∑ i ∈ U, (1 : ℝ) = (k : ℝ) + 1 := by
        rw [Finset.sum_const, hm, nsmul_eq_mul, mul_one]; push_cast; rfl
      rw [h7] at h1
      linarith
    -- the smaller level set
    set U' := T.filter fun i => z v < z i with hU'
    have hsub : U' ⊆ U.erase v := by
      intro i hi
      rw [hU', Finset.mem_filter] at hi
      rw [Finset.mem_erase, hU, Finset.mem_filter]
      exact ⟨fun e => by rw [e] at hi; exact lt_irrefl _ hi.2, hi.1, lt_trans hv'.2 hi.2⟩
    have hcard : U'.card ≤ k := by
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hv, hm] at this
      simpa using this
    have hrec := ih U'.card (by omega) (z v) rfl fun i hi hlt => hb i hi (lt_trans hv'.2 hlt)
    have hsplit : ∑ i ∈ U, (z i - c) = ∑ i ∈ U, (z i - z v) + ((k : ℝ) + 1) * (z v - c) := by
      have : ∀ i, z i - c = (z i - z v) + (z v - c) := fun i => by ring
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, Finset.sum_const, hm,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hsame : ∑ i ∈ U, (z i - z v) = ∑ i ∈ U', (z i - z v) := by
      symm
      apply Finset.sum_subset (hsub.trans (Finset.erase_subset _ _))
      intro i hi hi'
      have h1 := hmin i hi
      have : ¬ z v < z i := fun hc => hi' (by simp [hU', hUT hi, hc])
      linarith
    rw [hsplit, hsame, sq_succ]
    have h8 := sq_mono hcard
    have h9 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hdrop h9]

/-- Lemma A.1(d) -/
lemma sum_le (h : Grounded H T b) {z : V → ℝ} (hz : ∀ i ∈ T, gl H T b z i = 1) {k : ℕ}
    (hk : (T.filter fun i => b i = 0).card ≤ k) {W : Finset V} (hW : W ⊆ T) :
    ∑ i ∈ W, z i ≤ ((k : ℝ) + 1) * W.card + sq k := by
  have hz0 : ∀ i ∈ T, 0 ≤ z i := h.maxp z fun i hi => by rw [hz i hi]; norm_num
  have hsq : (0 : ℝ) ≤ sq k := Finset.sum_nonneg fun _ _ => by positivity
  rcases W.eq_empty_or_nonempty with rfl | hWne
  · simpa using hsq
  -- there is a vertex with positive weight
  have hNZ : (T.filter fun i => b i ≠ 0).Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hc
    obtain ⟨i, hi, j, hj, hjS, -⟩ := h.con T subset_rfl (hWne.mono hW) fun i hi => by
      have := hc hi; tauto
    exact hjS hj
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ z hNZ
  rw [Finset.mem_filter] at hm
  have hM0 := hz0 m hm.1
  have hU0 : ∀ i ∈ T, z m < z i → b i = 0 := by
    intro i hi hlt
    by_contra hc
    exact absurd (hmax i (by simp [hi, hc])) (not_le.2 hlt)
  set U := T.filter fun i => z m < z i with hU
  have hUT : U ⊆ T := Finset.filter_subset _ _
  have hUk : U.card ≤ k := by
    refine le_trans (Finset.card_le_card ?_) hk
    intro i hi
    rw [hU, Finset.mem_filter] at hi
    simp [hi.1, hU0 i hi.1 hi.2]
  have hmU : m ∉ U := by simp [hU]
  have hMk : z m ≤ (k : ℝ) + 1 := by
    have hST : insert m U ⊆ T := Finset.insert_subset hm.1 hUT
    have h1 := flow (H := H) (b := b) z hST
    rw [Finset.sum_congr rfl fun i hi => hz i (hST hi)] at h1
    have h2 : ∑ i ∈ insert m U, b i * z i = b m * z m := by
      rw [Finset.sum_insert hmU, Finset.sum_eq_zero, add_zero]
      intro i hi
      have := Finset.mem_filter.1 hi
      rw [hU0 i this.1 this.2, zero_mul]
    have h3 : 0 ≤ ∑ i ∈ insert m U, ∑ j ∈ (T \ insert m U).filter (H.Adj i), (z i - z j) := by
      refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, not_or] at hj
      have h4 : z j ≤ z m := by
        by_contra hc; push Not at hc; exact hj.1.2.2 (by simp [hU, hj.1.1, hc])
      have h5 : z m ≤ z i := by
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact le_rfl
        · exact (Finset.mem_filter.1 hi).2.le
      linarith
    have h6 : ∑ i ∈ insert m U, (1 : ℝ) = (U.card : ℝ) + 1 := by
      rw [Finset.sum_const, Finset.card_insert_of_notMem hmU]; simp
    have h7 : 1 ≤ b m := by rcases h.wt m hm.1 with h | h; exact absurd h hm.2; exact h
    have h8 : (U.card : ℝ) ≤ k := by exact_mod_cast hUk
    rw [h6, h2] at h1
    nlinarith
  have hex := h.excess hz U.card (z m) rfl hU0
  have h1 : ∑ i ∈ W, z i ≤ z m * W.card + ∑ i ∈ U, (z i - z m) := by
    have h2 : ∑ i ∈ W, (z i - z m) ≤ ∑ i ∈ U, (z i - z m) := by
      calc ∑ i ∈ W, (z i - z m) ≤ ∑ i ∈ W.filter (fun i => z m < z i), (z i - z m) := by
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun i _ => ?_
            split_ifs with hc
            · exact le_rfl
            · linarith
        _ ≤ _ := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hW) ?_
            intro i hi _
            have := (Finset.mem_filter.1 hi).2
            linarith
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h2
    linarith
  have h9 := sq_mono hUk
  have h10 : z m * W.card ≤ ((k : ℝ) + 1) * W.card :=
    mul_le_mul_of_nonneg_right hMk (by positivity)
  linarith

/-- Lemma A.1(c) -/
lemma total_le (h : Grounded H T b) {z : V → ℝ} (hz : ∀ i ∈ T, gl H T b z i = 1) {k : ℕ}
    (hk : (T.filter fun i => b i = 0).card ≤ k) :
    ∑ i ∈ T, z i ≤ T.card + ((k : ℝ) + 1) * k + sq k := by
  have hz0 : ∀ i ∈ T, 0 ≤ z i := h.maxp z fun i hi => by rw [hz i hi]; norm_num
  have h1 := flow (H := H) (b := b) z (subset_refl T)
  rw [Finset.sum_congr rfl fun i hi => hz i hi] at h1
  simp only [sdiff_self, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  have h2 := h.sum_le hz hk (Finset.filter_subset (fun i => b i = 0) T)
  rw [← Finset.sum_filter_add_sum_filter_not T (fun i => b i = 0) z]
  have h3 : ∑ i ∈ T.filter (fun i => ¬ b i = 0), z i ≤ ∑ i ∈ T, b i * z i := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun i hi => ?_
    by_cases hc : b i = 0
    · simp [hc]
    · rw [ite_eq_left hc]
      rcases h.wt i hi with h4 | h4
      · exact absurd h4 hc
      · nlinarith [hz0 i hi]
  have h4 : ((T.filter fun i => b i = 0).card : ℝ) ≤ k := by exact_mod_cast hk
  have h5 : ((k : ℝ) + 1) * (T.filter fun i => b i = 0).card ≤ ((k : ℝ) + 1) * k :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  simp at h1
  linarith

end Grounded

end Snn
