module

public import Sphere7.Basic
public import Sphere7.Search

@[expose] public section

namespace Sphere7

open Matrix

theorem mem_sphere {v : Fin 3 → ZMod 7} : v ∈ Sphere ↔ v ⬝ᵥ v = 1 := by
  simp only [Sphere, Finset.mem_filter, Finset.mem_univ, true_and, dotProduct,
    Fin.sum_univ_three, pow_two]

/-! ### A set of 8 or more points contains two orthogonal ones -/

/-- Seven orthogonal frames `{±u, ±v, ±w}` that partition the 42 points of the sphere. -/
def frame : Fin 7 → Finset (Fin 3 → ZMod 7) :=
  ![{![0, 0, 1], ![0, 0, 6], ![0, 1, 0], ![0, 6, 0], ![1, 0, 0], ![6, 0, 0]},
    {![0, 2, 2], ![0, 5, 5], ![2, 3, 4], ![5, 4, 3], ![2, 4, 3], ![5, 3, 4]},
    {![0, 2, 5], ![0, 5, 2], ![2, 3, 3], ![5, 4, 4], ![2, 4, 4], ![5, 3, 3]},
    {![2, 0, 2], ![5, 0, 5], ![3, 2, 4], ![4, 5, 3], ![3, 5, 4], ![4, 2, 3]},
    {![2, 0, 5], ![5, 0, 2], ![3, 2, 3], ![4, 5, 4], ![3, 5, 3], ![4, 2, 4]},
    {![2, 2, 0], ![5, 5, 0], ![3, 4, 2], ![4, 3, 5], ![3, 4, 5], ![4, 3, 2]},
    {![2, 5, 0], ![5, 2, 0], ![3, 3, 2], ![4, 4, 5], ![3, 3, 5], ![4, 4, 2]}]

theorem frame_cover : ∀ v : Fin 3 → ZMod 7, v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 →
    ∃ i, v ∈ frame i := by decide +kernel

theorem frame_orth : ∀ i, ∀ v ∈ frame i, ∀ w ∈ frame i, v = w ∨ v = -w ∨ v ⬝ᵥ w = 0 := by
  decide +kernel

theorem ZeroSumFree.neg_ne {A : Finset (Fin 3 → ZMod 7)} (hA : ZeroSumFree A) {v w}
    (hv : v ∈ A) (hw : w ∈ A) (hne : v ≠ w) : v ≠ -w := by
  intro h
  refine hA {v, w} ?_ (by simp) ?_
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · rw [Finset.sum_pair hne, h]; simp

theorem exists_orth {A : Finset (Fin 3 → ZMod 7)} (hS : A ⊆ Sphere) (hA : ZeroSumFree A)
    (hc : 7 < A.card) : ∃ a ∈ A, ∃ b ∈ A, a ⬝ᵥ b = 0 := by
  have hf : ∀ v ∈ A, ∃ i, v ∈ frame i := fun v hv =>
    frame_cover v (Finset.mem_filter.1 (hS hv)).2
  choose! f hf using hf
  obtain ⟨a, ha, b, hb, hne, hab⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := A) (t := (Finset.univ : Finset (Fin 7))) (f := f) (by simpa using hc) (by simp)
  refine ⟨a, ha, b, hb, ?_⟩
  rcases frame_orth (f a) a (hf a ha) b (hab ▸ hf b hb) with h | h | h
  · exact absurd h hne
  · exact absurd h (hA.neg_ne ha hb hne)
  · exact h

/-! ### Moving two orthogonal points to `e₁, e₂` -/

/-- Rows `a`, `b`, `a × b`. -/
def basisMatrix (a b : Fin 3 → ZMod 7) : Matrix (Fin 3) (Fin 3) (ZMod 7) :=
  !![a 0, a 1, a 2; b 0, b 1, b 2;
     a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

theorem basisMatrix_mul {a b : Fin 3 → ZMod 7} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1)
    (hab : a ⬝ᵥ b = 0) : basisMatrix a b * (basisMatrix a b)ᵀ = 1 := by
  simp only [dotProduct, Fin.sum_univ_three] at ha hb hab
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [basisMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first
    | linear_combination ha
    | linear_combination hb
    | linear_combination hab
    | ring1
    | linear_combination (b 0 * b 0 + b 1 * b 1 + b 2 * b 2) * ha + hb -
        (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) * hab

theorem upper_aux {A : Finset (Fin 3 → ZMod 7)} (hS : A ⊆ Sphere) (hA : ZeroSumFree A)
    (h1 : (![1, 0, 0] : Fin 3 → ZMod 7) ∈ A) (h2 : (![0, 1, 0] : Fin 3 → ZMod 7) ∈ A) :
    A.card < 14 := by
  have v1 : (⟨1, 0, 0⟩ : P).vec = ![1, 0, 0] := by simp [P.vec]
  have v2 : (⟨0, 1, 0⟩ : P).vec = ![0, 1, 0] := by simp [P.vec]
  have hne : (![0, 1, 0] : Fin 3 → ZMod 7) ≠ ![1, 0, 0] := by decide
  have r0 : RelFree 1 A := by
    refine ⟨by decide, fun v hv U hU hn => ?_⟩
    have hi : idx v = 0 := by
      by_contra hi
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at hv
      exact hi hv
    have hv0 : v = 0 := by
      have h0 := ZMod.val_eq_zero (v 0)
      have h1 := ZMod.val_eq_zero (v 1)
      have h2 := ZMod.val_eq_zero (v 2)
      simp only [idx] at hi
      ext i
      fin_cases i
      · exact h0.1 (by omega)
      · exact h1.1 (by omega)
      · exact h2.1 (by omega)
    rw [hv0, zero_add]
    exact hA U hU hn
  have r1 := r0.include ⟨1, 0, 0⟩ (by simp [P.Ok]) (by rw [v1]; exact h1)
  rw [v1] at r1
  have r2 := r1.include ⟨0, 1, 0⟩ (by simp [P.Ok])
    (by rw [v2]; exact Finset.mem_erase.2 ⟨hne, h2⟩)
  rw [v2] at r2
  have hs : Nat.lor (Nat.lor 1 (trans ⟨1, 0, 0⟩ 1)) (trans ⟨0, 1, 0⟩ (Nat.lor 1 (trans ⟨1, 0, 0⟩ 1)))
      = s0 := by decide +kernel
  rw [hs] at r2
  have hok : ∀ p ∈ L0, p.Ok := by unfold P.Ok; decide +kernel
  have hcover : ∀ v : Fin 3 → ZMod 7, v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 →
      v = ![1, 0, 0] ∨ v = -![1, 0, 0] ∨ v = ![0, 1, 0] ∨ v = -![0, 1, 0] ∨
        ∃ p ∈ L0, v = p.vec ∨ v = -p.vec := by decide +kernel
  have hcov : Covered ((A.erase ![1, 0, 0]).erase ![0, 1, 0]) L0 := by
    intro v hv
    simp only [Finset.mem_erase] at hv
    rcases hcover v (Finset.mem_filter.1 (hS hv.2.2)).2 with h | h | h | h | h
    · exact absurd h hv.2.1
    · exact absurd (h ▸ hv.2.2) (r0.neg_not h1)
    · exact absurd h hv.1
    · exact absurd (h ▸ hv.2.2) (r0.neg_not h2)
    · exact h
  have := chk_sound L0 hok s0 12 _ r2 hcov search
  rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne, h2⟩), Finset.card_erase_of_mem h1] at this
  omega

theorem upper {A : Finset (Fin 3 → ZMod 7)} (hS : A ⊆ Sphere) (hA : ZeroSumFree A) :
    A.card ≤ 13 := by
  by_contra hc
  obtain ⟨a, ha, b, hb, hab⟩ := exists_orth hS hA (by omega)
  have haa := mem_sphere.1 (hS ha)
  have hbb := mem_sphere.1 (hS hb)
  set M := basisMatrix a b with hM
  have hMM : M * Mᵀ = 1 := basisMatrix_mul haa hbb hab
  have hMM' : Mᵀ * M = 1 := mul_eq_one_comm.1 hMM
  have hinj : Function.Injective M.mulVec := by
    intro v w h
    have := congrArg (Mᵀ).mulVec h
    simpa [Matrix.mulVec_mulVec, hMM'] using this
  have hba : b ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact hab
  have key := upper_aux (A := A.image M.mulVec) ?_ ?_ ?_ ?_
  · rw [Finset.card_image_of_injective _ hinj] at key
    omega
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    rw [mem_sphere, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec, hMM',
      Matrix.one_mulVec]
    exact mem_sphere.1 (hS hv)
  · intro B hB hBne h0
    obtain ⟨C, hC, rfl⟩ := Finset.subset_image_iff.1 hB
    refine hA C hC (Finset.image_nonempty.1 hBne) (hinj ?_)
    rw [Finset.sum_image fun x _ y _ h => hinj h] at h0
    rw [Matrix.mulVec_zero, ← h0]
    exact map_sum (Matrix.mulVecLin M) (fun v => v) C
  · refine Finset.mem_image.2 ⟨a, ha, ?_⟩
    simp only [dotProduct, Fin.sum_univ_three] at haa hbb hab hba
    ext i
    fin_cases i <;> simp [hM, basisMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · linear_combination haa
    · linear_combination hba
    · ring1
  · refine Finset.mem_image.2 ⟨b, hb, ?_⟩
    simp only [dotProduct, Fin.sum_univ_three] at haa hbb hab hba
    ext i
    fin_cases i <;> simp [hM, basisMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · linear_combination hab
    · linear_combination hbb
    · ring1

/-! ### A zero-sum-free set of 13 points -/

/-- The 13 points recorded at TheoremDB P2628. -/
def witness : List P := [⟨3, 5, 4⟩, ⟨2, 4, 4⟩, ⟨2, 5, 0⟩, ⟨4, 3, 5⟩, ⟨4, 5, 3⟩, ⟨2, 0, 5⟩, ⟨4, 2, 4⟩, ⟨5, 0, 5⟩, ⟨5, 3, 4⟩, ⟨0, 0, 1⟩, ⟨2, 3, 3⟩, ⟨0, 2, 5⟩, ⟨5, 5, 0⟩]

/-- Bit set of all subset sums (the empty sum included) of a list of vectors. -/
def sums : List P → Nat
  | [] => 1
  | p :: L => Nat.lor (sums L) (trans p (sums L))

def good : List P → Bool
  | [] => true
  | p :: L => good L && !(sums L).testBit (idx (-p.vec))

theorem sums_spec (L : List P) (hL : ∀ p ∈ L, p.Ok) :
    ∀ U : Finset (Fin 3 → ZMod 7), U ⊆ (L.map P.vec).toFinset →
      (sums L).testBit (idx (∑ u ∈ U, u)) = true := by
  induction L with
  | nil =>
    intro U hU
    have : U = ∅ := by simpa using hU
    simp [this, idx_zero, sums]
  | cons p L ih =>
    intro U hU
    have hp : p.Ok := hL p (by simp)
    have ih' := ih fun q hq => hL q (by simp [hq])
    have hor : sums (p :: L) = sums L ||| trans p (sums L) := rfl
    rw [hor, Nat.testBit_or, Bool.or_eq_true, trans_testBit p hp]
    by_cases hU' : p.vec ∈ U
    · right
      have h := ih' (U.erase p.vec) (by
        intro x hx
        have h1 := hU (Finset.mem_of_mem_erase hx)
        have h2 := Finset.ne_of_mem_erase hx
        simpa [h2] using h1)
      rwa [Finset.sum_erase_eq_sub hU'] at h
    · left
      refine ih' U fun x hx => ?_
      have h1 := hU hx
      have h2 : x ≠ p.vec := fun h => hU' (h ▸ hx)
      simpa [h2] using h1

theorem good_sound (L : List P) (hL : ∀ p ∈ L, p.Ok) (hg : good L = true) :
    ZeroSumFree (L.map P.vec).toFinset := by
  induction L with
  | nil =>
    intro B hB hne
    have : B = ∅ := by simpa using hB
    simp [this] at hne
  | cons p L ih =>
    have hL' : ∀ q ∈ L, q.Ok := fun q hq => hL q (by simp [hq])
    simp only [good, Bool.and_eq_true] at hg
    intro B hB hne h0
    by_cases hp : p.vec ∈ B
    · have h := sums_spec L hL' (B.erase p.vec) (by
        intro x hx
        have h1 := hB (Finset.mem_of_mem_erase hx)
        have h2 := Finset.ne_of_mem_erase hx
        simpa [h2] using h1)
      rw [Finset.sum_erase_eq_sub hp, h0, zero_sub] at h
      simp [h] at hg
    · refine ih hL' hg.1 B (fun x hx => ?_) hne h0
      have h1 := hB hx
      have h2 : x ≠ p.vec := fun h => hp (h ▸ hx)
      simpa [h2] using h1

theorem lower : ∃ A ⊆ Sphere, ZeroSumFree A ∧ A.card = 13 :=
  ⟨(witness.map P.vec).toFinset, by unfold Sphere; decide +kernel,
    good_sound witness (by unfold P.Ok; decide +kernel) (by decide +kernel), by decide +kernel⟩

/-- **Main theorem.** The largest zero-sum-free subset of the unit sphere over `F_7` has exactly
13 points. -/
theorem max_zeroSumFree_sphere :
    IsGreatest {n | ∃ A ⊆ Sphere, ZeroSumFree A ∧ A.card = n} 13 := by
  refine ⟨lower, ?_⟩
  rintro n ⟨A, hS, hA, rfl⟩
  exact upper hS hA

theorem card_sphere : Sphere.card = 42 := by unfold Sphere; decide +kernel

end Sphere7

#print axioms Sphere7.max_zeroSumFree_sphere
