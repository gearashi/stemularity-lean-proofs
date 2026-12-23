module

public import Derangement875.Facts
public import Derangement875.Kernel2
public import Derangement875.Kernel3
public import Derangement875.Kernel4

@[expose] public section

/-! The normaliser of `⟨s⟩`, the centraliser of `y ^ 2`, and the theorem. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace Derangement875

open Matrix

/-! ### Preparation -/

theorem toMat_w2 : toMat w2N = toMat wN * toMat wN := toMat_mul24 _ _

theorem comm_w2 {A : Mat24} (h : A * toMat wN = toMat wN * A) : A * toMat w2N = toMat w2N * A := by
  rw [toMat_w2, ← mul_assoc, h, mul_assoc, h, mul_assoc]

theorem comm_qMat {A : Mat24} (h : A * toMat wN = toMat wN * A) (hz : A * toMat zN = toMat zN * A)
    (i : ℕ) : A * toMat (qMat i) = toMat (qMat i) * A := by
  have h2 := comm_w2 h
  match i with
  | 0 => show A * toMat oneN = toMat oneN * A; rw [toMat_one, one_mul, mul_one]
  | 1 => exact h
  | 2 => exact h2
  | 3 => exact hz
  | 4 =>
    show A * toMat (mul24 zN wN) = toMat (mul24 zN wN) * A
    rw [toMat_mul24, ← mul_assoc, hz, mul_assoc, h, mul_assoc]
  | (n + 5) =>
    show A * toMat (mul24 zN w2N) = toMat (mul24 zN w2N) * A
    rw [toMat_mul24, ← mul_assoc, hz, mul_assoc, h2, mul_assoc]

theorem comm_qMat' {A : Mat24} (h : A * toMat wN = toMat wN * A) (i : ℕ) (hi : i < 3) :
    A * toMat (qMat i) = toMat (qMat i) * A := by
  have h2 := comm_w2 h
  match i, hi with
  | 0, _ => show A * toMat oneN = toMat oneN * A; rw [toMat_one, one_mul, mul_one]
  | 1, _ => exact h
  | 2, _ => exact h2

theorem toVec_row_vm (a M : ℕ) : toVec (row (vm a M) 0) = vecMul (toVec a) (toMat M) := by
  rw [toVec_row, rowV_zero, toVec_vm]

theorem toMat_zero : toMat 0 = 0 := by funext i j; simp [toMat]

/-- a vector of the orbit goes to a vector of the orbit -/
theorem orbit_step {A : Mat24ˣ} (hA : Inv A) {v k : ℕ} (hk : k < nO) (hv : row Odata k = v) :
    ∃ j < nO, vecMul (toVec v) A.1 = rowV Odata j := by
  obtain ⟨j, hj, h⟩ := hA.2.2 k hk
  exact ⟨j, hj, by rw [← hv, toVec_row, h]⟩

/-! ### The normaliser of `⟨s⟩` -/

theorem powS_comm {A : Mat24ˣ} {k : ℕ} (h : sU * A = A * sU ^ k) (m : ℕ) :
    sU ^ m * A = A * sU ^ (m * k) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, mul_assoc, h, ← mul_assoc, ih, mul_assoc, ← pow_add]; ring_nf

theorem sForm_val {m : ℕ} (hm : m < 13) (l : ℕ) :
    toMat (sForm m l) = (sU ^ m).1 * toMat (qMat l) * toMat jN := by
  rw [sForm, toMat_mul24, toMat_mul24, letter_s m (by omega)]

theorem sForms_spec {A : Mat24ˣ} (hA : Inv A) {k : ℕ} (h : sU * A = A * sU ^ k)
    (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, p.1 < 13 ∧ p.2 < 3) :
    ∀ p ∈ sForms k l, A.1 * toMat p.1 * A.1.transpose = toMat p.2 := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  obtain ⟨h1, h2⟩ := hl q hq
  show A.1 * toMat (sForm (Nat.mod (Nat.mul q.1 k) 13) q.2) * A.1.transpose =
    toMat (sForm q.1 q.2)
  have h3 : sU ^ (Nat.mod (Nat.mul q.1 k) 13) = sU ^ (q.1 * k) :=
    (pow_mod_natCard_aux sU_pow (q.1 * k)).symm
  rw [sForm_val (show Nat.mod (Nat.mul q.1 k) 13 < 13 from Nat.mod_lt _ (by norm_num)),
    sForm_val h1, h3]
  have h4 : A.1 * (sU ^ (q.1 * k)).1 = (sU ^ q.1).1 * A.1 :=
    (congrArg Units.val (powS_comm h q.1)).symm
  calc A.1 * ((sU ^ (q.1 * k)).1 * toMat (qMat q.2) * toMat jN) * A.1.transpose
      = (A.1 * (sU ^ (q.1 * k)).1) * toMat (qMat q.2) * toMat jN * A.1.transpose := by
        simp only [mul_assoc]
    _ = (sU ^ q.1).1 * (A.1 * toMat (qMat q.2)) * toMat jN * A.1.transpose := by
        rw [h4]; simp only [mul_assoc]
    _ = (sU ^ q.1).1 * toMat (qMat q.2) * (A.1 * toMat jN * A.1.transpose) := by
        rw [comm_qMat' hA.1 q.2 h2]; simp only [mul_assoc]
    _ = _ := by rw [hA.2.1]

theorem zero_form (J : Mat24) : toMat 0 = ((0 : Mat24) * J).transpose := by
  rw [toMat_zero, zero_mul, transpose_zero]

theorem base_v0 : ixV0 < nO ∧ row Odata ixV0 = v0 := by decide +kernel
theorem base_u0 : ixU0 < nO ∧ row Odata ixU0 =
    Nat.xor v0 (row (vm v0 (mul24 (letterN 10) w2N)) 0) := by decide +kernel

theorem ps_rows : ∀ i : Fin 24, row psN i =
    row (vm v0 (mul24 (letterN ((i : ℕ) / 3)) (qMat ((i : ℕ) % 3)))) 0 := by decide +kernel
theorem ps_inv : mul24 psInv psN = oneN := by decide +kernel

theorem val_eq {A B C D : Mat24ˣ} (h : A * B = C * D) : A.1 * B.1 = C.1 * D.1 := by
  rw [← Units.val_mul, ← Units.val_mul, h]

theorem sU_mem : sU ∈ bigG := Subgroup.subset_closure (by simp)
theorem yU_mem : yU ∈ bigG := Subgroup.subset_closure (by simp)
theorem xU_mem : xU ∈ bigG := Subgroup.subset_closure (by simp)

/-! Data for the centraliser of `y ^ 2`. -/

theorem base_v1 : ixV1 < nO ∧ row Odata ixV1 = v1 := by decide +kernel
theorem base_v2 : ixV2 < nO ∧ row Odata ixV2 = v2 := by decide +kernel
theorem base_v3 : ixV3 < nO ∧ row Odata ixV3 = v3 := by decide +kernel
theorem base_v4 : ixV4 < nO ∧ row Odata ixV4 = v4 := by decide +kernel
theorem base_u : ixU < nO ∧ row Odata ixU =
    Nat.xor (Nat.xor (row (vm v1 (qMat 0)) 0) (Nat.xor (row (vm v1 (qMat 1)) 0)
      (row (vm v1 (qMat 4)) 0))) (Nat.xor (row (vm v2 (qMat 2)) 0) (row (vm v2 (qMat 3)) 0)) := by
  decide +kernel

def baseV (i : ℕ) : ℕ := match i with | 0 => v1 | 1 => v2 | 2 => v3 | _ => v4

theorem p_rows : ∀ i : Fin 24, row pN i =
    row (vm (baseV ((i : ℕ) / 6)) (qMat ((i : ℕ) % 6))) 0 := by decide +kernel
theorem pd_rows : ∀ i : Fin 24, (i : ℕ) < 6 → row pdN i = row (vm vd (qMat i)) 0 := by
  decide +kernel
theorem p_inv : mul24 pInv pN = oneN := by decide +kernel
theorem f_eq : toMat fN = (toMat pN * toMat jN).transpose := by
  rw [← toMat_mul24]; exact transpose_of (by decide +kernel)
theorem fd_eq : toMat fdN = (toMat pdN * toMat jN).transpose := by
  rw [← toMat_mul24]; exact transpose_of (by decide +kernel)

theorem t2_word : wordN xN t2word = t2N := by decide +kernel
theorem t2_fix : row (vm v1 t2N) 0 = v1 := by decide +kernel
theorem t2_sq : mul24 t2N t2N = oneN := by decide +kernel
theorem t2_comm : mul24 t2N zN = mul24 zN t2N := by decide +kernel
theorem pc_words : pcWords.map (wordN xN) = pcN := by decide +kernel
theorem pc_comm : ∀ n ∈ pcN, mul24 n zN = mul24 zN n := by decide +kernel
theorem pc_length : pcN.length = 10 := by decide +kernel

theorem zForms_mem : ∀ p ∈ zForms, ∃ i, p = (mul24 (qMat i) jN, mul24 (qMat i) jN) := by
  intro p hp
  simp only [zForms, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩

-- the kernel has done its work; keep the definitions closed from here on
attribute [local irreducible] letterN row vm mul24 toMat Odata psN psInv v0 toVec qMat powY
  notInO w2N zN nO sU yU xU bigG pN pInv pdN fN fdN pcN pcWords t2N t2word genWords jN wN xN oneN
  zForms v1 v2 v3 v4 vd

/-- a matrix in the centraliser of `s` is known from the image of `v0` -/
theorem eq_powS {A : Mat24ˣ} (hA : Inv A) (h : sU * A = A * sU) {j : ℕ}
    (hv : vecMul (toVec v0) A.1 = vecMul (toVec v0) (sU ^ j).1) : A = sU ^ j := by
  have hs : Inv (sU ^ j) :=
    inv_of_mem (Subgroup.pow_mem _ sU_mem _)
  have hrow : toMat psN * A.1 = toMat psN * (sU ^ j).1 := by
    funext i
    rw [mul_apply_eq_vecMul, mul_apply_eq_vecMul]
    have h1 : toMat psN i = vecMul (toVec v0)
        ((sU ^ ((i : ℕ) / 3)).1 * toMat (qMat ((i : ℕ) % 3))) := by
      have h2 : toMat psN i = toVec (row psN i) := (toMat_row psN i).trans (toVec_row psN i).symm
      rw [h2, ps_rows i, toVec_row_vm, toMat_mul24, letter_s _ (by omega)]
    have hq1 := comm_qMat' hA.1 ((i : ℕ) % 3) (Nat.mod_lt _ (by norm_num))
    have hq2 := comm_qMat' hs.1 ((i : ℕ) % 3) (Nat.mod_lt _ (by norm_num))
    have hc1 : (sU ^ ((i : ℕ) / 3)).1 * A.1 = A.1 * (sU ^ ((i : ℕ) / 3)).1 := by
      have := powS_comm (A := A) (k := 1) (by rw [pow_one]; exact h) ((i : ℕ) / 3)
      rw [mul_one] at this
      exact val_eq this
    have hc2 : (sU ^ ((i : ℕ) / 3)).1 * (sU ^ j).1 = (sU ^ j).1 * (sU ^ ((i : ℕ) / 3)).1 := by
      have : sU ^ ((i : ℕ) / 3) * sU ^ j = sU ^ j * sU ^ ((i : ℕ) / 3) := by
        rw [← pow_add, ← pow_add, add_comm]
      exact val_eq this
    rw [h1, vecMul_vecMul, vecMul_vecMul, mul_assoc, mul_assoc, ← hq1, ← hq2, ← mul_assoc,
      ← mul_assoc, hc1, hc2, mul_assoc, mul_assoc, ← vecMul_vecMul, ← vecMul_vecMul _ (sU ^ j).1, hv]
  apply unit_ext
  have h3 := congrArg (fun M => toMat psInv * M) hrow
  simp only [← mul_assoc, ← toMat_mul24, ps_inv, toMat_one, one_mul] at h3
  exact h3

theorem allUp_of (p : ℕ → Bool) (d : ℕ) : ∀ s, (∀ k, p k = true) → allUp p d s = true := by
  induction d with
  | zero => intro s h; exact h s
  | succ d ih =>
    intro s h
    have : allUp p (d + 1) s =
      force s fun s => cond (allUp p d s) (allUp p d (s + 2 ^ d)) false := rfl
    rw [this, force_eq, ih s h, Bool.cond_true]; exact ih _ h

theorem isPowS_of {w : ℕ} (h : ∀ i < 13, w ≠ row (vm v0 (letterN i)) 0) : isPowS w = true := by
  refine allUp_of _ 4 0 fun k => ?_
  rw [force_eq]
  cases h1 : Nat.ble 13 k with
  | true => rfl
  | false =>
    have hk : k < 13 := by
      by_contra h2
      rw [Nat.ble_eq_true_of_le (not_lt.1 h2)] at h1; simp at h1
    rw [Bool.cond_false]
    cases h2 : Nat.beq w (row (vm v0 (letterN k)) 0) with
    | false => show (bif Nat.beq w (row (vm v0 (letterN k)) 0) then false else true) = true; rw [h2]; rfl
    | true => exact absurd (beq_eq h2) (h k hk)

theorem normaliser_fact {A : Mat24ˣ} (hA : A ∈ bigG) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 12)
    (h : sU * A = A * sU ^ k) : A ∈ Subgroup.closure {sU, yU} := by
  have hsH : sU ∈ Subgroup.closure {sU, yU} := Subgroup.subset_closure (by simp)
  have hyH : yU ∈ Subgroup.closure {sU, yU} := Subgroup.subset_closure (by simp)
  have hyG := yU_mem
  have hsy : ∀ i : ℕ, sU ^ i * yU = yU * sU ^ (8 * i) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, mul_assoc, sU_yU, ← mul_assoc, ih, mul_assoc, ← pow_add]; ring_nf
  have hsy2 : ∀ j i : ℕ, sU ^ i * yU ^ j = yU ^ j * sU ^ (8 ^ j * i) := by
    intro j
    induction j with
    | zero => intro i; simp
    | succ j ih =>
      intro i
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, hsy, ← mul_assoc]
      congr 2; ring
  -- after a power of `y` the exponent is 1, 2 or 4
  have hred : ∀ k ≤ 12, 1 ≤ k → ∃ j < 4, (8 ^ j * k) % 13 = 1 ∨ (8 ^ j * k) % 13 = 2 ∨
      (8 ^ j * k) % 13 = 4 := by decide
  obtain ⟨j, -, hj⟩ := hred k h2 h1
  set B := A * yU ^ j with hB
  have hBG : B ∈ bigG := Subgroup.mul_mem _ hA (Subgroup.pow_mem _ hyG _)
  have hBI := inv_of_mem hBG
  have hsB : sU * B = B * sU ^ ((8 ^ j * k) % 13) := by
    rw [hB, ← mul_assoc, h, mul_assoc, hsy2, ← mul_assoc,
      pow_mod_natCard_aux sU_pow (8 ^ j * k)]
  have hgoal : B ∈ Subgroup.closure {sU, yU} := by
    obtain ⟨n, hn, hvn⟩ := orbit_step hBI base_v0.1 base_v0.2
    rcases hj with hj | hj | hj
    · rw [hj] at hsB
      have h3 := search_spec searchS1 B.1 (toMat jN) 0 0 hBI.2.1 (zero_form _) (zero_form _)
        (fun i hi => absurd hi (by omega)) (sForms_spec hBI hsB _ (by decide)) hn hvn
      simp only [allowedS] at h3
      rw [pow_one] at hsB
      cases h4 : isPowS (row Odata n) with
      | true =>
        exfalso
        rw [h4, Bool.cond_true] at h3
        obtain ⟨m, hm, hvm⟩ := orbit_step hBI base_u0.1 base_u0.2
        apply notInO_spec h3 m hm
        rw [← hvm]
        have hx : ∀ a b : ℕ, Nat.xor a b = a ^^^ b := fun _ _ => rfl
        have h5 := powS_comm (A := B) (k := 1) (by rw [pow_one]; exact hsB) 10
        rw [mul_one] at h5
        have h6 : (sU ^ 10).1 * B.1 = B.1 * (sU ^ 10).1 := val_eq h5
        have h7 : toMat (mul24 (letterN 10) w2N) * B.1 = B.1 * toMat (mul24 (letterN 10) w2N) := by
          rw [toMat_mul24, letter_s 10 (by norm_num), mul_assoc, ← comm_w2 hBI.1, ← mul_assoc, h6,
            mul_assoc]
        rw [hx, hx, toVec_xor, toVec_xor, toVec_row_vm, toVec_row_vm, toVec_row, ← hvn, add_vecMul,
          vecMul_vecMul, vecMul_vecMul, h7]
      | false =>
        -- the image of `v0` is `v0 s ^ i`
        have h5 : ∃ i < 13, row Odata n = row (vm v0 (letterN i)) 0 := by
          by_contra hno
          have hno : ∀ i < 13, row Odata n ≠ row (vm v0 (letterN i)) 0 := by
            intro i hi heq; exact hno ⟨i, hi, heq⟩
          have : isPowS (row Odata n) = true := isPowS_of hno
          rw [h4] at this; simp at this
        obtain ⟨i, hi, h5⟩ := h5
        have h6 : B = sU ^ i := by
          apply eq_powS hBI hsB
          rw [hvn, ← toVec_row, h5, toVec_row_vm, letter_s i (by omega)]
        rw [h6]; exact Subgroup.pow_mem _ hsH _
    · rw [hj] at hsB
      have h3 := search_spec searchS2 B.1 (toMat jN) 0 0 hBI.2.1 (zero_form _) (zero_form _)
        (fun i hi => absurd hi (by omega)) (sForms_spec hBI hsB _ (by decide)) hn hvn
      simp at h3
    · rw [hj] at hsB
      have h3 := search_spec searchS4 B.1 (toMat jN) 0 0 hBI.2.1 (zero_form _) (zero_form _)
        (fun i hi => absurd hi (by omega)) (sForms_spec hBI hsB _ (by decide)) hn hvn
      simp at h3
  have h7 : A = B * (yU ^ j)⁻¹ := by rw [hB]; group
  rw [h7]
  exact Subgroup.mul_mem _ hgoal (Subgroup.inv_mem _ (Subgroup.pow_mem _ hyH _))

/-! ### The centraliser of `y ^ 2` -/

/-- the matrices of the group that commute with `y ^ 2` -/
def cent : Subgroup Mat24ˣ := bigG ⊓ Subgroup.centralizer {yU ^ 2}

theorem mem_cent {A : Mat24ˣ} : A ∈ cent ↔ A ∈ bigG ∧ yU ^ 2 * A = A * yU ^ 2 := by
  rw [cent, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]
  exact and_congr_right fun _ => eq_comm

theorem cent_comm {A : Mat24ˣ} (hA : A ∈ cent) : A.1 * toMat zN = toMat zN * A.1 := by
  rw [toMat_z]; exact (congrArg Units.val (mem_cent.1 hA).2).symm

theorem cent_inv {A : Mat24ˣ} (hA : A ∈ cent) : Inv A := inv_of_mem (mem_cent.1 hA).1

theorem zForms_spec {A : Mat24ˣ} (hA : A ∈ cent) :
    ∀ p ∈ zForms, A.1 * toMat p.1 * A.1.transpose = toMat p.2 := by
  intro p hp
  obtain ⟨i, rfl⟩ := zForms_mem p hp
  have h := comm_qMat (cent_inv hA).1 (cent_comm hA) i
  show A.1 * toMat (mul24 (qMat i) jN) * A.1.transpose = toMat (mul24 (qMat i) jN)
  rw [toMat_mul24, ← mul_assoc, h, mul_assoc, mul_assoc, ← mul_assoc A.1, (cent_inv hA).2.1]

theorem leaves2_false {A : Mat24ˣ} (hA : A ∈ cent) {a w : ℕ}
    (ha : vecMul (toVec v1) A.1 = toVec a) (hw : vecMul (toVec v2) A.1 = toVec w)
    (h : leaves2 a w = true) : False := by
  obtain ⟨j, hj, hu⟩ := orbit_step (cent_inv hA) base_u.1 base_u.2
  apply notInO_spec h j hj
  have hx : ∀ a b : ℕ, Nat.xor a b = a ^^^ b := fun _ _ => rfl
  have hc := comm_qMat (cent_inv hA).1 (cent_comm hA)
  have key : ∀ (v b i : ℕ), vecMul (toVec v) A.1 = toVec b →
      vecMul (toVec (row (vm v (qMat i)) 0)) A.1 = toVec (row (vm b (qMat i)) 0) := by
    intro v b i h
    rw [toVec_row_vm, toVec_row_vm, vecMul_vecMul, ← hc, ← vecMul_vecMul, h]
  rw [← hu]
  simp only [hx, toVec_xor, add_vecMul]
  rw [key _ _ _ ha, key _ _ _ ha, key _ _ _ ha, key _ _ _ hw, key _ _ _ hw]

theorem fixed_rows {A : Mat24ˣ} (hA : A ∈ cent) (n : ℕ)
    (h : ∀ i < n, vecMul (toVec (baseV i)) A.1 = toVec (baseV i)) :
    ∀ i : Fin 24, (i : ℕ) < 6 * n → vecMul (toMat pN i) A.1 = toMat pN i := by
  intro i hi
  have hr : toMat pN i = vecMul (toVec (baseV ((i : ℕ) / 6))) (toMat (qMat ((i : ℕ) % 6))) := by
    rw [toMat_row, ← toVec_row, p_rows i, toVec_row_vm]
  rw [hr, vecMul_vecMul, ← comm_qMat (cent_inv hA).1 (cent_comm hA), ← vecMul_vecMul,
    h _ (by omega)]

/-- an element of the centraliser that fixes `v1` and `v2` is the identity -/
theorem cent_eq_one {A : Mat24ˣ} (hA : A ∈ cent) (h1 : vecMul (toVec v1) A.1 = toVec v1)
    (h2 : vecMul (toVec v2) A.1 = toVec v2) : A = 1 := by
  have hI := cent_inv hA
  have f2 : ∀ i < 2, vecMul (toVec (baseV i)) A.1 = toVec (baseV i) := by
    intro i hi; interval_cases i
    · exact h1
    · exact h2
  have h3 : vecMul (toVec v3) A.1 = toVec v3 := by
    obtain ⟨n, hn, hv⟩ := orbit_step hI base_v3.1 base_v3.2
    have h := search_spec search3 A.1 (toMat jN) (toMat pN) (toMat pN) hI.2.1 f_eq f_eq
      (fixed_rows hA 2 f2) (zForms_spec hA) hn hv
    rw [hv, ← toVec_row, beq_eq h]
  have f3 : ∀ i < 3, vecMul (toVec (baseV i)) A.1 = toVec (baseV i) := by
    intro i hi; interval_cases i
    · exact h1
    · exact h2
    · exact h3
  have h4 : vecMul (toVec v4) A.1 = toVec v4 := by
    obtain ⟨n, hn, hv⟩ := orbit_step hI base_v4.1 base_v4.2
    have h := search_spec search4 A.1 (toMat jN) (toMat pN) (toMat pN) hI.2.1 f_eq f_eq
      (fixed_rows hA 3 f3) (zForms_spec hA) hn hv
    rw [hv, ← toVec_row, beq_eq h]
  have f4 : ∀ i < 4, vecMul (toVec (baseV i)) A.1 = toVec (baseV i) := by
    intro i hi; interval_cases i
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  have hrow : toMat pN * A.1 = toMat pN := by
    funext i
    rw [mul_apply_eq_vecMul]
    exact fixed_rows hA 4 f4 i (by omega)
  apply unit_ext
  have h5 := congrArg (fun M => toMat pInv * M) hrow
  simp only [← mul_assoc, ← toMat_mul24, p_inv, toMat_one, one_mul] at h5
  exact h5

/-- the centraliser elements stored in the data -/
theorem lift_list (l : List ℕ) (h : ∀ n ∈ l, ∃ g ∈ cent, toMat n = (g : Mat24ˣ).1) :
    ∃ gs : List Mat24ˣ, List.Forall₂ (fun n (g : Mat24ˣ) => toMat n = g.1) l gs ∧
      ∀ g ∈ gs, g ∈ cent := by
  induction l with
  | nil => exact ⟨[], List.Forall₂.nil, by simp⟩
  | cons n l ih =>
    obtain ⟨g, hg, hn⟩ := h n (by simp)
    obtain ⟨gs, h1, h2⟩ := ih fun m hm => h m (by simp [hm])
    exact ⟨g :: gs, List.Forall₂.cons hn h1, by
      intro k hk
      rcases List.mem_cons.1 hk with rfl | hk
      · exact hg
      · exact h2 k hk⟩

theorem word_cent {n w : ℕ} (hw : wordN xN w = n) (hc : mul24 n zN = mul24 zN n) :
    ∃ g ∈ cent, toMat n = (g : Mat24ˣ).1 := by
  obtain ⟨g, hg, h⟩ := wordN_mem sU_mem yU_mem xU_val.symm xU_mem w
  rw [hw] at h
  refine ⟨g, mem_cent.2 ⟨hg, ?_⟩, h⟩
  apply unit_ext
  have h2 := congrArg toMat hc
  rw [toMat_mul24, toMat_mul24, h, toMat_z] at h2
  exact h2.symm

theorem pc_lift : ∃ gs : List Mat24ˣ,
    List.Forall₂ (fun n (g : Mat24ˣ) => toMat n = g.1) pcN gs ∧ ∀ g ∈ gs, g ∈ cent := by
  apply lift_list
  intro n hn
  have h := hn
  rw [← pc_words] at h
  obtain ⟨w, -, hw⟩ := List.mem_map.1 h
  exact word_cent hw (pc_comm n hn)

theorem prodSel_mem {S : Subgroup Mat24ˣ} : ∀ (gs : List Mat24ˣ) (bs : List Bool),
    (∀ g ∈ gs, g ∈ S) → prodSel gs bs ∈ S
  | [], _, _ => S.one_mem
  | _ :: _, [], _ => S.one_mem
  | g :: gs, b :: bs, h => by
    refine S.mul_mem ?_ (prodSel_mem gs bs fun k hk => h k (by simp [hk]))
    cases b
    · exact S.one_mem
    · exact h g (by simp)

theorem prodSel_append (gs hs : List Mat24ˣ) : ∀ bs : List Bool, gs.length ≤ bs.length →
    prodSel (gs ++ hs) bs = prodSel gs (bs.take gs.length) * prodSel hs (bs.drop gs.length) := by
  induction gs with
  | nil => intro bs _; simp [prodSel]
  | cons g gs ih =>
    intro bs h
    match bs, h with
    | b :: bs, h =>
      have h' : gs.length ≤ bs.length := by simpa using h
      simp [prodSel, ih bs h', mul_assoc]

theorem centraliser_fact {A : Mat24ˣ} (hA : A ∈ bigG) (hz : yU ^ 2 * A = A * yU ^ 2) :
    A ∈ Subgroup.closure {sU, yU} ∨ xU ∈ Subgroup.closure {sU, yU, A} := by
  have hAc : A ∈ cent := mem_cent.2 ⟨hA, hz⟩
  have hI := cent_inv hAc
  have hyc : yU ∈ cent := mem_cent.2 ⟨yU_mem, by rw [← pow_succ, ← pow_succ']⟩
  obtain ⟨gs, hgs, hgc⟩ := pc_lift
  obtain ⟨t, htc, ht⟩ := word_cent t2_word t2_comm
  have hlen : gs.length = 10 := by rw [← hgs.length_eq, pc_length]
  -- the image of `v1`
  obtain ⟨k, hk, hv⟩ := orbit_step hI base_v1.1 base_v1.2
  have h1 := search_spec search1 A.1 (toMat jN) 0 0 hI.2.1 (zero_form _) (zero_form _)
    (fun i hi => absurd hi (by omega)) (zForms_spec hAc) hk hv
  have hk2 : k ≤ 8191 := Nat.le_of_ble_eq_true h1
  -- the element of the stored centraliser with the same image
  have hgs2 : List.Forall₂ (fun n (g : Mat24ˣ) => toMat n = g.1) (pcN ++ [zN, yN])
      (gs ++ [yU ^ 2, yU]) := by
    apply List.rel_append hgs
    exact List.Forall₂.cons toMat_z (List.Forall₂.cons yU_val.symm List.Forall₂.nil)
  have horb : ∀ e < 4096, ∃ bs : List Bool, bs.length = 12 ∧
      rowV Odata e = vecMul (toVec v1) (prodSel (gs ++ [yU ^ 2, yU]) bs).1 ∧
      rowV Odata (4096 + e) = vecMul (toVec vd) (prodSel (gs ++ [yU ^ 2, yU]) bs).1 := by
    intro e he
    obtain ⟨bs, hbs, hbe⟩ := index_surj 12 0 e (by omega) (by omega)
    obtain ⟨acc, hacc, hok⟩ := walk_spec orbOK _ _ hgs2 oneN 0 1 toMat_one orb_ok bs
      (by rw [hbs, List.length_append, pc_length]; rfl)
    rw [one_mul] at hacc
    rw [hbe] at hok
    have hok2 : Nat.beq (row Odata e) (row (vm v1 acc) 0) = true ∧
        Nat.beq (row Odata (4096 + e)) (row (vm vd acc) 0) = true := by
      have : orbOK acc e = (bif Nat.beq (row Odata e) (row (vm v1 acc) 0) then
        Nat.beq (row Odata (4096 + e)) (row (vm vd acc) 0) else false) := rfl
      rw [this] at hok
      cases h : Nat.beq (row Odata e) (row (vm v1 acc) 0) with
      | false => rw [h] at hok; simp at hok
      | true => rw [h] at hok; exact ⟨rfl, hok⟩
    refine ⟨bs, hbs, ?_, ?_⟩
    · rw [← toVec_row, beq_eq hok2.1, toVec_row_vm, hacc]
    · rw [← toVec_row, beq_eq hok2.2, toVec_row_vm, hacc]
  have hmemP : ∀ bs, prodSel (gs ++ [yU ^ 2, yU]) bs ∈ cent := by
    intro bs
    apply prodSel_mem
    intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact hgc g hg
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact cent.pow_mem hyc 2
      · exact hyc
  have hcancel : ∀ (P : Mat24ˣ) (v : Vec24), vecMul (vecMul v P.1) (P⁻¹).1 = v := by
    intro P v
    rw [vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, vecMul_one]
  -- `A = t ^ ε * P`
  have hform : ∃ bs : List Bool, bs.length = 12 ∧ (A = prodSel (gs ++ [yU ^ 2, yU]) bs ∨
      A = t * prodSel (gs ++ [yU ^ 2, yU]) bs) := by
    by_cases hk3 : k < 4096
    · obtain ⟨bs, hbs, h2, -⟩ := horb k hk3
      refine ⟨bs, hbs, ?_⟩
      set P := prodSel (gs ++ [yU ^ 2, yU]) bs
      have hBc : A * P⁻¹ ∈ cent := cent.mul_mem hAc (cent.inv_mem (hmemP bs))
      have hBI := cent_inv hBc
      have hB1 : vecMul (toVec v1) (A * P⁻¹).1 = toVec v1 := by
        rw [Units.val_mul, ← vecMul_vecMul, hv, h2, hcancel]
      have f1 : ∀ i < 1, vecMul (toVec (baseV i)) (A * P⁻¹).1 = toVec (baseV i) := by
        intro i hi; interval_cases i; exact hB1
      obtain ⟨n, hn, hvn⟩ := orbit_step hBI base_v2.1 base_v2.2
      have h3 := search_spec search2 (A * P⁻¹).1 (toMat jN) (toMat pN) (toMat pN) hBI.2.1
        f_eq f_eq (fixed_rows hBc 1 f1) (zForms_spec hBc) hn hvn
      have h3 : allowed2 (row Odata n) = true := h3
      rw [← toVec_row] at hvn
      rw [allowed2] at h3
      cases h4 : Nat.beq (row Odata n) v2 with
      | true =>
        left
        rw [beq_eq h4] at hvn
        exact mul_inv_eq_one.1 (cent_eq_one hBc hB1 hvn)
      | false =>
        rw [h4, Bool.cond_false] at h3
        cases h5 : Nat.beq (row Odata n) (row (vm v2 t2N) 0) with
        | true =>
          right
          rw [beq_eq h5, toVec_row_vm, ht] at hvn
          have ht1 : vecMul (toVec v1) t.1 = toVec v1 := by
            rw [← ht, ← toVec_row_vm, t2_fix]
          have hCc : A * P⁻¹ * t⁻¹ ∈ cent := cent.mul_mem hBc (cent.inv_mem htc)
          have h6 := cent_eq_one hCc
            (by rw [Units.val_mul, ← vecMul_vecMul, hB1]
                conv_lhs => rw [← ht1]
                exact hcancel t _)
            (by rw [Units.val_mul, ← vecMul_vecMul, hvn]; exact hcancel t _)
          rw [← mul_inv_eq_one.1 h6]; group
        | false =>
          rw [h5, Bool.cond_false] at h3
          exact (leaves2_false hBc hB1 hvn h3).elim
    · exfalso
      obtain ⟨bs, hbs, -, h2⟩ := horb (k - 4096) (by omega)
      rw [show 4096 + (k - 4096) = k by omega] at h2
      set P := prodSel (gs ++ [yU ^ 2, yU]) bs
      have hBc : A * P⁻¹ ∈ cent := cent.mul_mem hAc (cent.inv_mem (hmemP bs))
      have hBI := cent_inv hBc
      have hB1 : vecMul (toVec v1) (A * P⁻¹).1 = toVec vd := by
        rw [Units.val_mul, ← vecMul_vecMul, hv, h2, hcancel]
      obtain ⟨n, hn, hvn⟩ := orbit_step hBI base_v2.1 base_v2.2
      have hrows : ∀ i : Fin 24, (i : ℕ) < 6 →
          vecMul (toMat pN i) (A * P⁻¹).1 = toMat pdN i := by
        intro i hi
        have hr : toMat pN i = vecMul (toVec v1) (toMat (qMat i)) := by
          rw [toMat_row, ← toVec_row, p_rows i, toVec_row_vm, Nat.div_eq_of_lt hi,
            Nat.mod_eq_of_lt hi]
          rfl
        have hr2 : toMat pdN i = vecMul (toVec vd) (toMat (qMat i)) := by
          rw [toMat_row, ← toVec_row, pd_rows i hi, toVec_row_vm]
        rw [hr, hr2, vecMul_vecMul, ← comm_qMat hBI.1 (cent_comm hBc), ← vecMul_vecMul, hB1]
      have h3 := search_spec search2d (A * P⁻¹).1 (toMat jN) (toMat pN) (toMat pdN) hBI.2.1
        fd_eq f_eq hrows (zForms_spec hBc) hn hvn
      rw [← toVec_row] at hvn
      exact leaves2_false hBc hB1 hvn h3
  -- split off the power of `y`
  obtain ⟨bs, hbs, hform⟩ := hform
  have hsplit := prodSel_append gs [yU ^ 2, yU] bs (by omega)
  set Q := prodSel gs (bs.take gs.length)
  set R := prodSel [yU ^ 2, yU] (bs.drop gs.length)
  have hRy : ∀ S : Subgroup Mat24ˣ, yU ∈ S → R ∈ S := by
    intro S hS
    apply prodSel_mem
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact S.pow_mem hS 2
    · exact hS
  have hgs3 : List.Forall₂ (fun n (g : Mat24ˣ) => toMat n = g.1) (t2N :: pcN) (t :: gs) :=
    List.Forall₂.cons ht hgs
  obtain ⟨b, hb⟩ : ∃ b : Bool, A = prodSel (t :: gs) (b :: bs.take gs.length) * R := by
    rcases hform with h | h
    · exact ⟨false, by rw [h, hsplit]; simp [prodSel, Q]⟩
    · exact ⟨true, by rw [h, hsplit]; simp [prodSel, Q, mul_assoc]⟩
  set B := prodSel (t :: gs) (b :: bs.take gs.length)
  obtain ⟨acc, hacc, hok⟩ := walk_spec genOK _ _ hgs3 oneN 0 1 toMat_one gen_ok
    (b :: bs.take gs.length) (by simp [pc_length, hlen, hbs])
  rw [one_mul] at hacc
  have hsH : sU ∈ Subgroup.closure {sU, yU} := Subgroup.subset_closure (by simp)
  have hyH : yU ∈ Subgroup.closure {sU, yU} := Subgroup.subset_closure (by simp)
  have hBA : B = A * R⁻¹ := by rw [hb]; group
  have hcase : B ∈ Subgroup.closure {sU, yU} ∨ xU ∈ Subgroup.closure {sU, yU, B} := by
    rw [genOK] at hok
    cases c1 : Nat.beq acc oneN with
    | true =>
      left
      have : B = 1 := unit_ext (by rw [← hacc, beq_eq c1, toMat_one]; rfl)
      rw [this]; exact Subgroup.one_mem _
    | false =>
    rw [c1, Bool.cond_false] at hok
    cases c2 : Nat.beq acc yN with
    | true =>
      left
      have : B = yU := unit_ext (by rw [← hacc, beq_eq c2, yU_val])
      rw [this]; exact hyH
    | false =>
    rw [c2, Bool.cond_false] at hok
    cases c3 : Nat.beq acc zN with
    | true =>
      left
      have : B = yU ^ 2 := unit_ext (by rw [← hacc, beq_eq c3, toMat_z])
      rw [this]; exact Subgroup.pow_mem _ hyH _
    | false =>
    rw [c3, Bool.cond_false] at hok
    cases c4 : Nat.beq acc (letterN 15) with
    | true =>
      left
      have : B = yU ^ 3 := unit_ext (by rw [← hacc, beq_eq c4, toMat_y3])
      rw [this]; exact Subgroup.pow_mem _ hyH _
    | false =>
    rw [c4, Bool.cond_false] at hok
    right
    have hBm : B ∈ Subgroup.closure {sU, yU, B} := Subgroup.subset_closure (by simp)
    obtain ⟨g, hg, hgx⟩ := wordN_mem (S := Subgroup.closure {sU, yU, B})
      (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)) hacc
      hBm (centWord (index 0 (b :: bs.take gs.length)))
    rw [beq_eq hok] at hgx
    have : xU = g := unit_ext (by rw [xU_val, hgx])
    rw [this]; exact hg
  rcases hcase with h | h
  · left
    rw [hb]; exact Subgroup.mul_mem _ h (hRy _ hyH)
  · right
    have hle : Subgroup.closure {sU, yU, B} ≤ Subgroup.closure {sU, yU, A} := by
      rw [Subgroup.closure_le]
      have hyA : yU ∈ Subgroup.closure {sU, yU, A} := Subgroup.subset_closure (by simp)
      rintro g (rfl | rfl | rfl)
      · exact Subgroup.subset_closure (by simp)
      · exact hyA
      · show B ∈ Subgroup.closure {sU, yU, A}
        rw [hBA]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.inv_mem _ (hRy _ hyA))
    exact hle h

end Derangement875
