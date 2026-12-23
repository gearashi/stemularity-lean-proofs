module

public import Circulant101.MatrixTree

@[expose] public section

/-!
# Spanning trees of a circulant graph on 101 vertices as a product of eigenvalues

For `S ⊆ {1, ..., 50}` the graph `circ S` is the Cayley graph of `ZMod 101` with connection set
`{± s : s ∈ S}`. We prove `101 * tau = prod_(k ≠ 0) sum_(s ∈ S) (2 - 2 cos (2 pi s k / 101))`.
-/

open Finset Matrix

namespace Circulant101

/-- The circulant graph `Cay(Z/101, ± S)`. -/
def circ (S : Finset ℕ) : SimpleGraph (ZMod 101) :=
  SimpleGraph.circulantGraph ((fun s : ℕ => (s : ZMod 101)) '' (S : Set ℕ))

/-- The standard additive character `x ↦ exp (2 pi i x / 101)`. -/
noncomputable def e (x : ZMod 101) : ℂ := ZMod.stdAddChar x

theorem e_add (x y : ZMod 101) : e (x + y) = e x * e y := AddChar.map_add_eq_mul _ _ _

theorem e_zero : e 0 = 1 := AddChar.map_zero_eq_one _

/-- The first column of the Laplacian. -/
def phi (S : Finset ℕ) (d : ZMod 101) : ℤ :=
  ∑ s ∈ S, ((if d = 0 then 2 else 0) - (if d = (s : ZMod 101) then 1 else 0)
    - (if d = -(s : ZMod 101) then 1 else 0))

theorem cast_inj {s t : ℕ} (hs : s ∈ Icc 1 50) (ht : t ∈ Icc 1 50)
    (h : (s : ZMod 101) = t) : s = t := by
  rw [mem_Icc] at hs ht
  rw [ZMod.natCast_eq_natCast_iff'] at h
  omega

theorem cast_ne_neg {s t : ℕ} (hs : s ∈ Icc 1 50) (ht : t ∈ Icc 1 50) :
    (s : ZMod 101) ≠ -(t : ZMod 101) := by
  rw [mem_Icc] at hs ht
  intro h
  have h1 : ((s + t : ℕ) : ZMod 101) = 0 := by push_cast; rw [h]; ring
  rw [ZMod.natCast_eq_zero_iff] at h1
  omega

theorem cast_ne_zero {s : ℕ} (hs : s ∈ Icc 1 50) : (s : ZMod 101) ≠ 0 := by
  rw [mem_Icc] at hs
  rw [Ne, ZMod.natCast_eq_zero_iff]
  omega

theorem adj_indicator {S : Finset ℕ} (hS : S ⊆ Icc 1 50) (i j : ZMod 101)
    [Decidable ((circ S).Adj i j)] :
    (if (circ S).Adj i j then (1 : ℤ) else 0) =
      ∑ s ∈ S, ((if i - j = (s : ZMod 101) then 1 else 0)
        + (if i - j = -(s : ZMod 101) then 1 else 0)) := by
  have hadj : (circ S).Adj i j ↔ ∃ s ∈ S, i - j = (s : ZMod 101) ∨ i - j = -(s : ZMod 101) := by
    simp only [circ, SimpleGraph.circulantGraph_adj, Set.mem_image, mem_coe]
    constructor
    · rintro ⟨_, ⟨s, hs, h⟩ | ⟨s, hs, h⟩⟩
      · exact ⟨s, hs, Or.inl h.symm⟩
      · exact ⟨s, hs, Or.inr (by rw [h]; ring)⟩
    · rintro ⟨s, hs, h⟩
      refine ⟨?_, ?_⟩
      · rintro rfl
        have := cast_ne_zero (hS hs)
        rcases h with h | h
        · exact this (by rw [← h]; ring)
        · exact this (by rw [← neg_neg (s : ZMod 101), ← h]; ring)
      · rcases h with h | h
        · exact Or.inl ⟨s, hs, h.symm⟩
        · exact Or.inr ⟨s, hs, by rw [← neg_sub, h, neg_neg]⟩
  by_cases h : (circ S).Adj i j
  · rw [ite_eq_left h]
    obtain ⟨s, hs, h1⟩ := hadj.1 h
    rw [sum_eq_single s]
    · rcases h1 with h1 | h1
      · rw [ite_eq_left h1, ite_eq_right, add_zero]
        rw [h1]; exact cast_ne_neg (hS hs) (hS hs)
      · rw [ite_eq_left h1, ite_eq_right, zero_add]
        rw [h1]; exact (cast_ne_neg (hS hs) (hS hs)).symm
    · intro t ht hts
      rw [ite_eq_right, ite_eq_right, add_zero]
      · rcases h1 with h1 | h1
        · rw [h1]; exact cast_ne_neg (hS hs) (hS ht)
        · rw [h1]; exact fun h2 => hts (cast_inj (hS ht) (hS hs) (neg_injective h2).symm)
      · rcases h1 with h1 | h1
        · rw [h1]; exact fun h2 => hts (cast_inj (hS ht) (hS hs) h2.symm)
        · rw [h1]; exact (cast_ne_neg (hS ht) (hS hs)).symm
    · exact fun h2 => absurd hs h2
  · rw [ite_eq_right h, sum_eq_zero]
    intro s hs
    rw [ite_eq_right, ite_eq_right, add_zero]
    · exact fun h1 => h (hadj.2 ⟨s, hs, Or.inr h1⟩)
    · exact fun h1 => h (hadj.2 ⟨s, hs, Or.inl h1⟩)

theorem degree_circ {S : Finset ℕ} (hS : S ⊆ Icc 1 50) [DecidableRel (circ S).Adj]
    (i : ZMod 101) : (circ S).degree i = 2 * S.card := by
  have h : ((circ S).degree i : ℤ) = 2 * S.card := by
    rw [SimpleGraph.degree_eq_sum_if_adj]
    simp only [adj_indicator hS]
    rw [sum_comm]
    have : ∀ s ∈ S, ∑ j : ZMod 101, ((if i - j = (s : ZMod 101) then (1 : ℤ) else 0)
        + (if i - j = -(s : ZMod 101) then 1 else 0)) = 2 := by
      intro s _
      have h1 : ∀ j : ZMod 101, i - j = (s : ZMod 101) ↔ j = i - s := fun j => by
        constructor <;> intro h <;> [rw [← h]; rw [h]] <;> ring
      have h2 : ∀ j : ZMod 101, i - j = -(s : ZMod 101) ↔ j = i + s := fun j => by
        constructor
        · intro h; rw [← sub_neg_eq_add, ← h]; ring
        · intro h; rw [h]; ring
      simp only [h1, h2, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
      norm_num
    rw [sum_congr rfl this]
    simp [mul_comm]
  exact_mod_cast h

theorem lapMatrix_circ {S : Finset ℕ} (hS : S ⊆ Icc 1 50) [DecidableRel (circ S).Adj]
    (i j : ZMod 101) : (circ S).lapMatrix ℤ i j = phi S (i - j) := by
  simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply, diagonal_apply,
    SimpleGraph.adjMatrix_apply, degree_circ hS, adj_indicator hS, phi, sub_sub]
  rw [sum_sub_distrib]
  congr 1
  by_cases h : i = j
  · subst h; simp [mul_comm]
  · simp [h, sub_ne_zero.2 h]

/-- The eigenvalue at `k`. -/
noncomputable def ev (S : Finset ℕ) (k : ZMod 101) : ℂ := ∑ s ∈ S, (2 - e (s * k) - e (-(s * k)))

/-- The Fourier matrix. -/
noncomputable def F : Matrix (ZMod 101) (ZMod 101) ℂ := fun i k => e (i * k)

theorem det_F_ne_zero : F.det ≠ 0 := by
  let F' : Matrix (ZMod 101) (ZMod 101) ℂ := fun i k => e (-(i * k))
  have h : F * F' = (101 : ℂ) • (1 : Matrix (ZMod 101) (ZMod 101) ℂ) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have h1 : ∀ k : ZMod 101, F i k * F' k j = ZMod.stdAddChar (k * (i - j)) := by
      intro k
      simp only [F, F']
      rw [← e_add, e]
      congr 1; ring
    simp only [h1]
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar 101)]
    by_cases h2 : i = j
    · simp [h2]
    · simp [h2, sub_ne_zero.2 h2]
  intro h0
  have h2 := congrArg Matrix.det h
  rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one] at h2
  exact pow_ne_zero _ (by norm_num) h2.symm

theorem lap_mul_F {S : Finset ℕ} (hS : S ⊆ Icc 1 50) [DecidableRel (circ S).Adj] :
    ((Int.castRingHom ℂ).mapMatrix ((circ S).lapMatrix ℤ)) * F = F * diagonal (ev S) := by
  ext i k
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, lapMatrix_circ hS, phi, F, ev, map_sum,
    map_sub, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  have h0 : ∀ j : ZMod 101, i - j = 0 ↔ j = i := fun j => by
    rw [sub_eq_zero]; exact eq_comm
  have h1 : ∀ j : ZMod 101, i - j = (s : ZMod 101) ↔ j = i - s := fun j => by
    constructor <;> intro h <;> [rw [← h]; rw [h]] <;> ring
  have h2 : ∀ j : ZMod 101, i - j = -(s : ZMod 101) ↔ j = i + s := fun j => by
    constructor
    · intro h; rw [← sub_neg_eq_add, ← h]; ring
    · intro h; rw [h]; ring
  simp only [h0, h1, h2, sub_mul, sum_sub_distrib, apply_ite (Int.castRingHom ℂ), map_zero,
    map_one, map_ofNat, ite_mul, zero_mul, one_mul, sum_ite_eq', mem_univ, ite_true]
  rw [sub_eq_add_neg (i * k), add_mul i (s : ZMod 101) k, e_add, e_add]
  ring

theorem ev_zero (S : Finset ℕ) : ev S 0 = 0 := by
  simp only [ev, mul_zero, neg_zero, e_zero]
  exact sum_eq_zero fun _ _ => by norm_num

/-- `101 * tau` is the product of the nonzero Laplacian eigenvalues. -/
theorem numSpanningTrees_circ {S : Finset ℕ} (hS : S ⊆ Icc 1 50) :
    (101 : ℂ) * numSpanningTrees (circ S) = ∏ k ∈ univ.erase (0 : ZMod 101), ev S k := by
  classical
  set L := (circ S).lapMatrix ℤ with hL
  set M := (Int.castRingHom ℂ).mapMatrix L with hM
  have h1 : M * F = F * diagonal (ev S) := lap_mul_F hS
  have h2 : F.adjugate * M.adjugate = (diagonal (ev S)).adjugate * F.adjugate := by
    rw [← adjugate_mul_distrib, h1, adjugate_mul_distrib]
  have h3 : F.det • M.adjugate = F * (diagonal (ev S)).adjugate * F.adjugate := by
    rw [Matrix.mul_assoc, ← h2, ← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
  have h4 : F.det * M.adjugate.trace = F.det * (diagonal (ev S)).adjugate.trace := by
    have := congrArg Matrix.trace h3
    rw [trace_smul, smul_eq_mul, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, adjugate_mul,
      Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul] at this
    exact this
  have h5 := mul_left_cancel₀ det_F_ne_zero h4
  have h6 : M.adjugate.trace = 101 * numSpanningTrees (circ S) := by
    rw [hM, ← RingHom.map_adjugate, Matrix.trace]
    have : ∀ i : ZMod 101, ((Int.castRingHom ℂ).mapMatrix L.adjugate).diag i
        = numSpanningTrees (circ S) := by
      intro i
      rw [Matrix.diag_apply, RingHom.mapMatrix_apply, Matrix.map_apply, adjugate_apply, hL,
        det_updateRow_lapMatrix]
      simp
    rw [sum_congr rfl fun i _ => this i, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    norm_num
  rw [← h6, h5, adjugate_diagonal, trace_diagonal, sum_eq_single 0]
  · intro i _ hi
    exact prod_eq_zero (mem_erase.2 ⟨hi.symm, mem_univ _⟩) (ev_zero S)
  · exact fun h => absurd (mem_univ _) h

/-! ### Real form, scaling by units, and the square root -/

/-- `c x = 2 - 2 cos (2 pi x / 101)`. -/
noncomputable def c (x : ZMod 101) : ℝ := 2 - 2 * Real.cos (2 * Real.pi * x.val / 101)

theorem ofReal_c (x : ZMod 101) : ((c x : ℝ) : ℂ) = 2 - e x - e (-x) := by
  have h1 : e x = Complex.exp ((2 * Real.pi * x.val / 101 : ℝ) * Complex.I) := by
    have := ZMod.stdAddChar_coe (N := 101) (x.val : ℤ)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at this
    rw [e, this]
    congr 1; push_cast; ring
  have h2 : e (-x) = Complex.exp (-(2 * Real.pi * x.val / 101 : ℝ) * Complex.I) := by
    have h3 : e x * e (-x) = 1 := by rw [← e_add, add_neg_cancel, e_zero]
    rw [h1] at h3
    rw [neg_mul, Complex.exp_neg]
    exact eq_inv_of_mul_eq_one_right h3
  rw [h1, h2, c, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
  push_cast; ring

theorem c_neg (x : ZMod 101) : c (-x) = c x := by
  have : ((c (-x) : ℝ) : ℂ) = c x := by rw [ofReal_c, ofReal_c, neg_neg]; ring
  exact_mod_cast this

theorem numSpanningTrees_real {S : Finset ℕ} (hS : S ⊆ Icc 1 50) :
    (101 : ℝ) * numSpanningTrees (circ S) =
      ∏ k ∈ univ.erase (0 : ZMod 101), ∑ s ∈ S, c (s * k) := by
  have h := numSpanningTrees_circ hS
  have h1 : ∀ k, ev S k = ((∑ s ∈ S, c (s * k) : ℝ) : ℂ) := by
    intro k
    rw [Complex.ofReal_sum]
    exact sum_congr rfl fun s _ => (ofReal_c _).symm
  simp only [h1] at h
  rw [← Complex.ofReal_prod] at h
  exact_mod_cast h

/-- The representative of `± x` in `{0, ..., 50}`. -/
def fold (x : ZMod 101) : ℕ := x.valMinAbs.natAbs

theorem fold_cast (x : ZMod 101) : (fold x : ZMod 101) = x ∨ (fold x : ZMod 101) = -x := by
  rw [fold, ZMod.natCast_natAbs_valMinAbs]
  split_ifs <;> simp

theorem c_fold_mul (x k : ZMod 101) : c ((fold x : ZMod 101) * k) = c (x * k) := by
  rcases fold_cast x with h | h
  · rw [h]
  · rw [h, neg_mul, c_neg]

theorem fold_mem {x : ZMod 101} (hx : x ≠ 0) : fold x ∈ Icc 1 50 := by
  rw [mem_Icc]
  refine ⟨?_, ZMod.natAbs_valMinAbs_le x⟩
  rw [Nat.one_le_iff_ne_zero, fold, Int.natAbs_ne_zero, Ne, ZMod.valMinAbs_eq_zero]
  exact hx

theorem fold_natCast {s : ℕ} (hs : s ∈ Icc 1 50) : fold (s : ZMod 101) = s := by
  rw [mem_Icc] at hs
  rw [fold, ZMod.valMinAbs_natCast_of_le_half (by omega)]
  rfl

/-- Multiply a step set by `u` and fold back into `{1, ..., 50}`. -/
def scale (u : ZMod 101) (S : Finset ℕ) : Finset ℕ := S.image fun s : ℕ => fold (u * (s : ZMod 101))

instance : Fact (Nat.Prime 101) := ⟨by norm_num⟩

theorem scale_injOn {u : ZMod 101} (hu : u ≠ 0) {S : Finset ℕ} (hS : S ⊆ Icc 1 50) :
    Set.InjOn (fun s : ℕ => fold (u * s)) S := by
  intro s hs t ht h
  have h : fold (u * s) = fold (u * t) := h
  have h1 : u * (s : ZMod 101) = u * t ∨ u * (s : ZMod 101) = u * -t := by
    rcases fold_cast (u * s) with h2 | h2 <;> rcases fold_cast (u * t) with h3 | h3 <;>
      rw [h, h3] at h2
    · exact Or.inl h2.symm
    · exact Or.inr (by rw [← h2]; ring)
    · exact Or.inr (by rw [← neg_neg (u * (s : ZMod 101)), ← h2]; ring)
    · exact Or.inl (neg_injective h2).symm
  rcases h1 with h1 | h1
  · exact cast_inj (hS hs) (hS ht) (mul_left_cancel₀ hu h1)
  · exact absurd (mul_left_cancel₀ hu h1) (cast_ne_neg (hS hs) (hS ht))

theorem scale_subset {u : ZMod 101} (hu : u ≠ 0) {S : Finset ℕ} (hS : S ⊆ Icc 1 50) :
    scale u S ⊆ Icc 1 50 := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := mem_image.1 ht
  exact fold_mem (mul_ne_zero hu (cast_ne_zero (hS hs)))

theorem card_scale {u : ZMod 101} (hu : u ≠ 0) {S : Finset ℕ} (hS : S ⊆ Icc 1 50) :
    (scale u S).card = S.card := card_image_of_injOn (scale_injOn hu hS)

/-- Multiplying the steps by a unit does not change the number of spanning trees. -/
theorem numSpanningTrees_scale {u : ZMod 101} (hu : u ≠ 0) {S : Finset ℕ} (hS : S ⊆ Icc 1 50) :
    numSpanningTrees (circ (scale u S)) = numSpanningTrees (circ S) := by
  have h1 := numSpanningTrees_real (scale_subset hu hS)
  have h2 := numSpanningTrees_real hS
  have h3 : ∏ k ∈ univ.erase (0 : ZMod 101), ∑ s ∈ scale u S, c (s * k) =
      ∏ k ∈ univ.erase (0 : ZMod 101), ∑ s ∈ S, c (s * k) := by
    refine prod_equiv (Equiv.mulLeft₀ u hu) (fun k => ?_) (fun k _ => ?_)
    · simp [hu]
    · rw [scale, sum_image (scale_injOn hu hS)]
      refine sum_congr rfl fun s _ => ?_
      rw [c_fold_mul, Equiv.mulLeft₀_apply]
      congr 1; ring
  rw [h3, ← h2] at h1
  have := mul_left_cancel₀ (by norm_num : (101 : ℝ) ≠ 0) h1
  exact_mod_cast this

theorem scale_scale {u v : ZMod 101} (hvu : v * u = 1) {S : Finset ℕ} (hS : S ⊆ Icc 1 50) :
    scale v (scale u S) = S := by
  rw [scale, scale, image_image]
  have : ∀ s ∈ S, ((fun s : ℕ => fold (v * s)) ∘ fun s : ℕ => fold (u * s)) s = s := by
    intro s hs
    have h1 : v * (fold (u * s) : ZMod 101) = s ∨ v * (fold (u * s) : ZMod 101) = -s := by
      rcases fold_cast (u * s) with h | h
      · left; rw [h, ← mul_assoc, hvu, one_mul]
      · right; rw [h, mul_neg, ← mul_assoc, hvu, one_mul]
    have h2 := fold_natCast (hS hs)
    simp only [Function.comp]
    rcases h1 with h1 | h1
    · rw [h1, h2]
    · rw [h1, fold, ZMod.natAbs_valMinAbs_neg]; exact h2
  rw [image_congr (g := id) this, image_id]

/-- `sqrtProd S = prod_(k = 1..50) sum_(s ∈ S) c (s k)`. -/
noncomputable def sqrtProd (S : Finset ℕ) : ℝ :=
  ∏ i ∈ range 50, ∑ s ∈ S, c (s * ((i + 1 : ℕ) : ZMod 101))

theorem erase_zero_eq : univ.erase (0 : ZMod 101) =
    (range 50).image (fun i : ℕ => ((i + 1 : ℕ) : ZMod 101)) ∪
      (range 50).image (fun i : ℕ => -((i + 1 : ℕ) : ZMod 101)) := by decide +kernel

theorem prod_even_of_split (h : ZMod 101 → ℝ) (heven : ∀ x, h (-x) = h x) (r : Finset ℕ)
    (hm : ∀ i ∈ r, i + 1 ∈ Icc 1 50) (T : Finset (ZMod 101))
    (hT : T = r.image (fun i : ℕ => ((i + 1 : ℕ) : ZMod 101)) ∪
      r.image (fun i : ℕ => -((i + 1 : ℕ) : ZMod 101))) :
    ∏ k ∈ T, h k = (∏ i ∈ r, h ((i + 1 : ℕ) : ZMod 101)) ^ 2 := by
  have hinj : Set.InjOn (fun i : ℕ => ((i + 1 : ℕ) : ZMod 101)) r := fun i hi j hj h =>
    Nat.succ_injective (cast_inj (hm i hi) (hm j hj) h)
  have hinj' : Set.InjOn (fun i : ℕ => -((i + 1 : ℕ) : ZMod 101)) r := fun i hi j hj h =>
    hinj hi hj (neg_injective h)
  have hdisj : Disjoint (r.image (fun i : ℕ => ((i + 1 : ℕ) : ZMod 101)))
      (r.image (fun i : ℕ => -((i + 1 : ℕ) : ZMod 101))) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    obtain ⟨j, hj, h⟩ := mem_image.1 hy
    exact cast_ne_neg (hm i hi) (hm j hj) h.symm
  rw [hT, prod_union hdisj, prod_image hinj, prod_image hinj', sq]
  congr 1
  exact prod_congr rfl fun i _ => heven _

theorem numSpanningTrees_sq {S : Finset ℕ} (hS : S ⊆ Icc 1 50) :
    (101 : ℝ) * numSpanningTrees (circ S) = sqrtProd S ^ 2 := by
  rw [numSpanningTrees_real hS]
  refine prod_even_of_split (fun k => ∑ s ∈ S, c (s * k)) (fun k => ?_) (range 50)
    (fun i hi => ?_) _ erase_zero_eq
  · exact sum_congr rfl fun s _ => by rw [mul_neg, c_neg]
  · rw [mem_range] at hi; rw [mem_Icc]; omega

end Circulant101
