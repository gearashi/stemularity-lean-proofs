module

public import Derangement875.Check
public import Derangement875.Group
public import Derangement875.Kernel1

@[expose] public section

/-! The matrices as group elements and the invariants of the group they generate. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace Derangement875

open Matrix

theorem toMat_one : toMat oneN = 1 := by
  have h : ∀ i j : Fin 24, bit (oneN.testBit (24 * (i : ℕ) + j)) = if i = j then 1 else 0 := by
    decide +kernel
  funext i j; rw [Matrix.one_apply]; exact h i j

def mkU (a b : ℕ) (h₁ : mul24 a b = oneN) (h₂ : mul24 b a = oneN) : Mat24ˣ where
  val := toMat a
  inv := toMat b
  val_inv := by rw [← toMat_mul24, h₁, toMat_one]
  inv_val := by rw [← toMat_mul24, h₂, toMat_one]

def sU : Mat24ˣ := mkU sN siN (by decide +kernel) (by decide +kernel)
def yU : Mat24ˣ := mkU yN yiN (by decide +kernel) (by decide +kernel)
def xU : Mat24ˣ := mkU xN xiN (by decide +kernel) (by decide +kernel)

theorem sU_val : sU.1 = toMat sN := rfl
theorem yU_val : yU.1 = toMat yN := rfl
theorem xU_val : xU.1 = toMat xN := rfl

/-- the group of the counterexample (the Steinberg triality group `³D₄(2)`) -/
def bigG : Subgroup Mat24ˣ := Subgroup.closure {sU, yU, xU}

theorem unit_ext {a b : Mat24ˣ} (h : a.1 = b.1) : a = b := Units.ext h

/-! ### Powers -/

theorem letters_s : ∀ k < 12, mul24 (letterN k) sN = letterN (k + 1) := by decide +kernel
theorem letter_zero : letterN 0 = oneN := by decide +kernel
theorem letter_last : mul24 (letterN 12) sN = oneN := by decide +kernel
theorem letter_y1 : letterN 13 = yN := by decide +kernel
theorem letter_y2 : letterN 14 = mul24 yN yN := by decide +kernel
theorem letter_y3 : letterN 15 = mul24 (letterN 14) yN := by decide +kernel
theorem letter_y4 : mul24 (letterN 15) yN = oneN := by decide +kernel

theorem letter_s : ∀ k ≤ 12, toMat (letterN k) = (sU ^ k).1 := by
  intro k
  induction k with
  | zero => intro _; rw [letter_zero, toMat_one]; rfl
  | succ k ih =>
    intro h
    rw [← letters_s k (by omega), toMat_mul24, ih (by omega), pow_succ]; rfl

theorem sU_pow : sU ^ 13 = 1 := by
  apply unit_ext
  rw [pow_succ, Units.val_mul, ← letter_s 12 le_rfl, sU_val, ← toMat_mul24, letter_last, toMat_one]
  rfl

theorem toMat_z : toMat zN = (yU ^ 2).1 := by
  rw [zN, letter_y2, toMat_mul24, pow_two]; rfl
theorem toMat_y3 : toMat (letterN 15) = (yU ^ 3).1 := by
  have h : toMat (letterN 14) = (yU ^ 2).1 := toMat_z
  rw [letter_y3, toMat_mul24, h, pow_succ]; rfl
theorem yU_pow : yU ^ 4 = 1 := by
  apply unit_ext
  rw [pow_succ, Units.val_mul, ← toMat_y3, yU_val, ← toMat_mul24, letter_y4, toMat_one]; rfl

theorem powY_val : ∀ j < 4, toMat (powY j) = (yU ^ j).1 := by
  intro j hj
  interval_cases j
  · show toMat oneN = _; rw [toMat_one]; rfl
  · show toMat (letterN 13) = _; rw [letter_y1, pow_one]; rfl
  · exact toMat_z
  · exact toMat_y3

theorem sy_check : mul24 sN yN = mul24 yN (letterN 8) := by decide +kernel
theorem sU_yU : sU * yU = yU * sU ^ 8 := by
  apply unit_ext
  rw [Units.val_mul, Units.val_mul, ← letter_s 8 (by norm_num), sU_val, yU_val, ← toMat_mul24,
    ← toMat_mul24, sy_check]

/-- two packed matrices with different rows give different matrices -/
theorem toMat_ne {a b : ℕ} (h : Nat.beq (row a 0) (row b 0) = false) : toMat a ≠ toMat b := by
  intro h2
  have h3 : row a 0 = row b 0 := by
    apply toVec_inj (row_lt _ _) (row_lt _ _)
    rw [toVec_row, toVec_row]
    exact congrFun h2 0
  rw [h3, Nat.beq_refl] at h; simp at h

theorem sU_ne : sU ≠ 1 := by
  intro h
  have h2 : toMat sN = toMat oneN := by rw [toMat_one, ← sU_val, h]; rfl
  exact toMat_ne (by decide +kernel) h2
theorem yU_sq_ne : yU ^ 2 ≠ 1 := by
  intro h
  have h2 : toMat zN = toMat oneN := by rw [toMat_one, toMat_z, h]; rfl
  exact toMat_ne (by decide +kernel) h2

theorem pow_mod_natCard_aux {g : Mat24ˣ} {n : ℕ} (h : g ^ n = 1) (i : ℕ) : g ^ i = g ^ (i % n) := by
  conv_lhs => rw [← Nat.div_add_mod i n, pow_add, pow_mul, h, one_pow, one_mul]

/-! ### Normal form in `⟨s, y⟩` -/

theorem mem_H {g : Mat24ˣ} (hg : g ∈ Subgroup.closure {sU, yU}) :
    ∃ i < 13, ∃ j < 4, g = sU ^ i * yU ^ j := by
  rw [← frob_eq_closure sU_pow sU_yU] at hg
  obtain ⟨i, j, rfl⟩ := hg
  refine ⟨i % 13, Nat.mod_lt _ (by norm_num), j % 4, Nat.mod_lt _ (by norm_num), ?_⟩
  rw [← pow_mod_natCard_aux sU_pow i, ← pow_mod_natCard_aux yU_pow j]

theorem x_check : ∀ i < 13, ∀ j < 4,
    Nat.beq (row xN 0) (row (mul24 (letterN i) (powY j)) 0) = false := by decide +kernel

theorem xU_notMem : xU ∉ Subgroup.closure {sU, yU} := by
  intro h
  obtain ⟨i, hi, j, hj, h⟩ := mem_H h
  apply toMat_ne (x_check i hi j hj)
  rw [toMat_mul24, letter_s i (by omega), powY_val j hj, ← xU_val, h]; rfl

/-! ### Invariants -/

theorem transpose_of {a b : ℕ}
    (h : ∀ i j : Fin 24, b.testBit (24 * (i : ℕ) + j) = a.testBit (24 * (j : ℕ) + i)) :
    toMat b = (toMat a).transpose := by
  funext i j; exact congrArg bit (h i j)

theorem sT_eq : toMat sT = (toMat sN).transpose := transpose_of (by decide +kernel)
theorem yT_eq : toMat yT = (toMat yN).transpose := transpose_of (by decide +kernel)
theorem xT_eq : toMat xT = (toMat xN).transpose := transpose_of (by decide +kernel)

def Inv (A : Mat24ˣ) : Prop :=
  A.1 * toMat wN = toMat wN * A.1 ∧ A.1 * toMat jN * A.1.transpose = toMat jN ∧
    ∀ k < nO, ∃ j < nO, vecMul (rowV Odata k) A.1 = rowV Odata j

theorem inv_of_check {g : Mat24ˣ} {a b t : ℕ} (hg : g.1 = toMat a)
    (h1 : mul24 a wN = mul24 wN a) (hT : toMat b = (toMat a).transpose)
    (h2 : mul24 (mul24 a jN) b = jN) (h3 : mapsO a t = true) : Inv g := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hg, ← toMat_mul24, ← toMat_mul24, h1]
  · rw [hg, ← hT, ← toMat_mul24, ← toMat_mul24, h2]
  · rw [hg]; exact mapsO_spec h3

/-- the group of all invertible matrices with the three invariants -/
def invGroup : Subgroup Mat24ˣ :=
  let S : Submonoid Mat24ˣ :=
    { carrier := {A | Inv A}
      one_mem' := ⟨by simp, by simp, fun k hk => ⟨k, hk, by simp⟩⟩
      mul_mem' := by
        rintro A B ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [Units.val_mul, mul_assoc, b1, ← mul_assoc, a1, mul_assoc]
        · rw [Units.val_mul, transpose_mul]
          calc A.1 * B.1 * toMat jN * (B.1.transpose * A.1.transpose)
              = A.1 * (B.1 * toMat jN * B.1.transpose) * A.1.transpose := by noncomm_ring
            _ = toMat jN := by rw [b2, a2]
        · intro k hk
          obtain ⟨j, hj, h⟩ := a3 k hk
          obtain ⟨l, hl, h'⟩ := b3 j hj
          exact ⟨l, hl, by rw [Units.val_mul, ← vecMul_vecMul, h, h']⟩ }
  { S with
    inv_mem' := by
      intro g hg
      have : g⁻¹ = g ^ (orderOf g - 1) := by
        rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel (orderOf_pos g),
          pow_orderOf_eq_one]
      show g⁻¹ ∈ S
      rw [this]; exact S.pow_mem hg _ }

theorem inv_of_mem {A : Mat24ˣ} (hA : A ∈ bigG) : Inv A := by
  have : bigG ≤ invGroup := by
    rw [bigG, Subgroup.closure_le]
    rintro g (rfl | rfl | rfl)
    · exact inv_of_check sU_val (by decide +kernel) sT_eq (by decide +kernel) maps_s
    · exact inv_of_check yU_val (by decide +kernel) yT_eq (by decide +kernel) maps_y
    · exact inv_of_check xU_val (by decide +kernel) xT_eq (by decide +kernel) maps_x
  exact this hA

/-! ### Letters and words as group elements -/

theorem letters_mem {S : Subgroup Mat24ˣ} (hs : sU ∈ S) (hy : yU ∈ S) :
    ∀ l < 16, ∃ g ∈ S, toMat (letterN l) = (g : Mat24ˣ).1 := by
  intro l hl
  by_cases h : l ≤ 12
  · exact ⟨sU ^ l, S.pow_mem hs _, letter_s l h⟩
  · have : l = 13 ∨ l = 14 ∨ l = 15 := by omega
    rcases this with rfl | rfl | rfl
    · exact ⟨yU, hy, by rw [letter_y1]; rfl⟩
    · exact ⟨yU ^ 2, S.pow_mem hy _, toMat_z⟩
    · exact ⟨yU ^ 3, S.pow_mem hy _, toMat_y3⟩

theorem wordN_mem {S : Subgroup Mat24ˣ} (hs : sU ∈ S) (hy : yU ∈ S) {E : ℕ} {e : Mat24ˣ}
    (hE : toMat E = e.1) (he : e ∈ S) (w : ℕ) : ∃ g ∈ S, toMat (wordN E w) = (g : Mat24ˣ).1 := by
  rw [wordN, force_eq]
  exact evalW_spec ⟨e, he, hE⟩ (fun l hl _ => letters_mem hs hy l hl) _ _ _
    ⟨1, S.one_mem, toMat_one⟩

/-! ### The coset `x H` -/

theorem coset_fact : ∀ h ∈ Subgroup.closure {sU, yU}, ∃ c ∈ Subgroup.closure {sU, yU, xU},
    c⁻¹ * (xU * h) * c ∈ Subgroup.closure {sU, yU} := by
  intro h hh
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_H hh
  have h1 := allBelow_spec (by norm_num) conj_ok (4 * i + j) (by omega)
  simp only [conjOK, force_eq] at h1
  have h2 := beq_eq h1
  have hi' : Nat.div (4 * i + j) 4 = i := by show (4 * i + j) / 4 = i; omega
  have hj' : Nat.mod (4 * i + j) 4 = j := by show (4 * i + j) % 4 = j; omega
  rw [hi', hj'] at h2
  have hsG : sU ∈ Subgroup.closure {sU, yU, xU} := Subgroup.subset_closure (by simp)
  have hyG : yU ∈ Subgroup.closure {sU, yU, xU} := Subgroup.subset_closure (by simp)
  have hxG : xU ∈ Subgroup.closure {sU, yU, xU} := Subgroup.subset_closure (by simp)
  have hsH : sU ∈ Subgroup.closure {sU, yU} := Subgroup.subset_closure (by simp)
  have hyH : yU ∈ Subgroup.closure {sU, yU} := Subgroup.subset_closure (by simp)
  obtain ⟨c, hc, hc'⟩ := wordN_mem hsG hyG (E := xN) (e := xU) rfl hxG
    (Nat.mod (conjEntry (4 * i + j)) (Nat.pow 2 96))
  obtain ⟨a, ha, ha'⟩ := letters_mem hsH hyH
    (Nat.mod (Nat.shiftRight (conjEntry (4 * i + j)) 96) 16) (Nat.mod_lt _ (by norm_num))
  have hb' := powY_val (Nat.mod (Nat.shiftRight (conjEntry (4 * i + j)) 100) 4)
    (Nat.mod_lt _ (by norm_num))
  refine ⟨c, hc, ?_⟩
  have h3 := congrArg toMat h2
  simp only [toMat_mul24] at h3
  rw [hc', ha', hb', letter_s i (by omega), powY_val j hj, ← xU_val] at h3
  have h4 : xU * (sU ^ i * yU ^ j) * c =
      c * (a * yU ^ (Nat.mod (Nat.shiftRight (conjEntry (4 * i + j)) 100) 4)) := unit_ext h3
  have h5 : c⁻¹ * (xU * (sU ^ i * yU ^ j)) * c =
      a * yU ^ (Nat.mod (Nat.shiftRight (conjEntry (4 * i + j)) 100) 4) := by
    rw [mul_assoc, h4]; group
  rw [h5]
  exact Subgroup.mul_mem _ ha (Subgroup.pow_mem _ hyH _)

end Derangement875
