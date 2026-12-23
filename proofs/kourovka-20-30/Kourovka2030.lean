/-
Kourovka Notebook, Problem 20.30 (P. M. Neumann and M. R. Vaughan-Lee; posed by I. B. Gorshkov):

  "Let G be a perfect and centreless finite group, and let n be the maximum size of a conjugate
  class in G. Is it true that |G| ≤ n²?"

Answer: no. This file proves it with the group constructed by K. Muliarchyk, "Perfect centreless
groups with large centralizers", preprint, 2026, together with its Theorem 1.1 (the group of order
120·5^68 whose largest class has 30·5^32 elements) and its Theorem 6.1 (the family G_m, and no bound
|G| ≤ C·n^c). The Lean text and the argument for the class sizes were written for the STEMularity
project on 23 December 2026. It uses only Mathlib, and does not use the other public Lean proof
(facebookresearch/atlas-lean), which has a different counterexample.

Main results: `kourovka_20_30`, `muliarchyk_1_1`, `family`, `no_polynomial_bound`.
-/
module

public import Mathlib

@[expose] public section

namespace Kourovka2030

open Matrix
open scoped MatrixGroups commutatorElement

abbrev F := ZMod 5
abbrev H := SL(2, F)
abbrev V (m : ℕ) := Matrix (Fin 2) (Fin m) F
abbrev W (m : ℕ) := Sym2 (Fin m) → F

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

variable {m : ℕ}

/-- The alternating form on `U = F²`. -/
def om (x y : Fin 2 → F) : F := x 0 * y 1 - x 1 * y 0

/-- `β (ξ ⊗ a) (η ⊗ b) = ω(ξ, η) · ab`, in coordinates. -/
def beta (x y : V m) : W m := Sym2.lift ⟨fun i j =>
  if i = j then om (x.col i) (y.col i) else om (x.col i) (y.col j) + om (x.col j) (y.col i), by
    intro i j
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h, add_comm]⟩

/-- `γ (ξ ⊗ a) (bc) = ξ ⊗ T(a, b, c)`, in coordinates. -/
def gam (x : V m) (w : W m) : V m := Matrix.of fun r l =>
  ∑ i, if i = l then 0 else w s(i, l) * x r i + w s(i, i) * x r l

@[simp] lemma beta_diag (x y : V m) (i : Fin m) :
    beta x y s(i, i) = om (x.col i) (y.col i) := by simp [beta]

lemma beta_off (x y : V m) {i j : Fin m} (h : i ≠ j) :
    beta x y s(i, j) = om (x.col i) (y.col j) + om (x.col j) (y.col i) := by simp [beta, h]

lemma beta_add_left (x x' y : V m) : beta (x + x') y = beta x y + beta x' y := by
  ext s; induction s with | _ i j => 
  by_cases h : i = j
  · subst h; simp [om]; ring
  · simp [beta_off _ _ h, om]; ring

lemma beta_swap (x y : V m) : beta y x = - beta x y := by
  ext s; induction s with | _ i j => 
  by_cases h : i = j
  · subst h; simp [om]; ring
  · simp [beta_off _ _ h, om]; ring

lemma beta_add_right (x y y' : V m) : beta x (y + y') = beta x y + beta x y' := by
  rw [beta_swap, beta_add_left, beta_swap x y, beta_swap x y']; simp [add_comm]

lemma beta_self (x : V m) : beta x x = 0 := by
  ext s; induction s with | _ i j => 
  by_cases h : i = j
  · subst h; simp [om]; ring
  · simp [beta_off _ _ h, om]; ring

lemma gam_add_left (x x' : V m) (w : W m) : gam (x + x') w = gam x w + gam x' w := by
  ext r l
  simp only [gam, Matrix.of_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

lemma gam_add_right (x : V m) (w w' : W m) : gam x (w + w') = gam x w + gam x w' := by
  ext r l
  simp only [gam, Matrix.of_apply, Matrix.add_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

/-- The Jacobi identity in degree three. -/
lemma jacobi (x y z : V m) :
    gam x (beta y z) + gam y (beta z x) + gam z (beta x y) = 0 := by
  ext r l
  simp only [gam, Matrix.of_apply, Matrix.add_apply, ← Finset.sum_add_distrib, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  split_ifs with h
  · simp
  · simp only [beta_off _ _ h, beta_diag, om, Matrix.col_apply]
    fin_cases r <;> simp <;> ring

lemma gam_smul_left (c : F) (x : V m) (w : W m) : gam (c • x) w = c • gam x w := by
  ext r l
  simp only [gam, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

lemma gam_smul_right (c : F) (x : V m) (w : W m) : gam x (c • w) = c • gam x w := by
  ext r l
  simp only [gam, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

@[simp] lemma gam_zero_left (w : W m) : gam (0 : V m) w = 0 := by
  simpa using gam_smul_left 0 (0 : V m) w

@[simp] lemma gam_zero_right (x : V m) : gam x (0 : W m) = 0 := by
  simpa using gam_smul_right 0 x (0 : W m)

lemma gam_neg_left (x : V m) (w : W m) : gam (-x) w = - gam x w := by
  simpa using gam_smul_left (-1) x w

lemma gam_neg_right (x : V m) (w : W m) : gam x (-w) = - gam x w := by
  simpa using gam_smul_right (-1) x w

@[simp] lemma beta_zero_left (x : V m) : beta 0 x = 0 := by
  ext s; induction s with | _ i j =>
  by_cases h : i = j
  · subst h; simp [om]
  · simp [beta_off _ _ h, om]

@[simp] lemma beta_zero_right (x : V m) : beta x 0 = 0 := by
  rw [beta_swap]; simp

lemma beta_neg_left (x y : V m) : beta (-x) y = - beta x y := by
  have := beta_add_left x (-x) y
  rw [add_neg_cancel, beta_zero_left] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

lemma beta_neg_right (x y : V m) : beta x (-y) = - beta x y := by
  rw [beta_swap, beta_neg_left, beta_swap y x, neg_neg]

/-- The underlying space of Muliarchyk's Lie algebra: `V ⊕ W ⊕ Z` with `V = Z = U ⊗ E`,
`W = Sym² E`. -/
abbrev L (m : ℕ) := V m × W m × V m

/-- The Lie bracket. -/
def br (x y : L m) : L m := (0, beta x.1 y.1, gam x.1 y.2.1 - gam y.1 x.2.1)

/-- The Baker-Campbell-Hausdorff product in class three:
`x + y + ½[x,y] + (1/12)([x,[x,y]] + [y,[y,x]])`. -/
def bch (x y : L m) : L m :=
  x + y + (2⁻¹ : F) • br x y + (12⁻¹ : F) • (br x (br x y) + br y (br y x))

lemma inv_two : (2⁻¹ : F) = 3 := inv_eq_of_mul_eq_one_right (by decide)
lemma inv_twelve : (12⁻¹ : F) = 3 := inv_eq_of_mul_eq_one_right (by decide)

lemma bch_fst (x y : L m) : (bch x y).1 = x.1 + y.1 := by simp [bch, br]

lemma bch_mid (x y : L m) : (bch x y).2.1 = x.2.1 + y.2.1 + (3 : F) • beta x.1 y.1 := by
  simp [bch, br, inv_two]

lemma bch_last (x y : L m) : (bch x y).2.2 = x.2.2 + y.2.2 +
    (3 : F) • (gam x.1 y.2.1 - gam y.1 x.2.1) +
    (3 : F) • (gam x.1 (beta x.1 y.1) + gam y.1 (beta y.1 x.1)) := by
  simp [bch, br, inv_two, inv_twelve]

lemma bch_assoc (x y z : L m) : bch (bch x y) z = bch x (bch y z) := by
  obtain ⟨a, u, p⟩ := x
  obtain ⟨b, v, q⟩ := y
  obtain ⟨c, w, r⟩ := z
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [bch_fst, add_assoc]
  · simp only [bch_fst, bch_mid, beta_add_left, beta_add_right]
    module
  · have h9 : ∀ x : V m, (3 : F) • (3 : F) • x = (3 : F) • x + x := fun x => by
      rw [smul_smul, show (3 : F) * 3 = 3 + 1 by decide, add_smul, one_smul]
    have j := jacobi a b c
    rw [beta_swap a c] at j
    simp only [bch_fst, bch_mid, bch_last, beta_add_left, beta_add_right, gam_add_left,
      gam_add_right, gam_smul_right, beta_swap a b, beta_swap a c, beta_swap b c, gam_neg_right,
      smul_sub, smul_add, h9, smul_neg] at j ⊢
    have h5 : (5 : F) • gam b (beta a c) = 0 := by
      rw [show (5 : F) = 0 by decide, zero_smul]
    linear_combination (norm := module) (-1 : F) • j + h5

/-- Muliarchyk's group `N`: the Lie algebra `L` with the Baker-Campbell-Hausdorff product. -/
@[ext] structure N (m : ℕ) where
  toL : L m

instance : Mul (N m) := ⟨fun x y => ⟨bch x.toL y.toL⟩⟩
instance : One (N m) := ⟨⟨0⟩⟩
instance : Inv (N m) := ⟨fun x => ⟨-x.toL⟩⟩

lemma N.mul_toL (x y : N m) : (x * y).toL = bch x.toL y.toL := rfl
@[simp] lemma N.one_toL : (1 : N m).toL = 0 := rfl
lemma N.inv_toL (x : N m) : (x⁻¹).toL = -x.toL := rfl

instance : Group (N m) := Group.ofLeftAxioms
  (fun x y z => N.ext (bch_assoc _ _ _))
  (fun x => N.ext (by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [N.mul_toL, bch_fst, bch_mid, bch_last]))
  (fun x => N.ext (by
    simp [N.mul_toL, N.inv_toL, bch, br, beta_neg_left, beta_neg_right, gam_neg_left,
      gam_neg_right, beta_self]))

def N.equiv : N m ≃ L m := ⟨N.toL, N.mk, fun _ => rfl, fun _ => rfl⟩

instance : Finite (N m) := Finite.of_equiv _ N.equiv.symm

/-- `SL₂(F₅)` acts on `V` and `Z` through `U`, and trivially on `W`. -/
def actL (h : H) (x : L m) : L m := (h.val * x.1, x.2.1, h.val * x.2.2)

lemma om_mul (h : H) (x y : V m) (i j : Fin m) :
    om ((h.val * x).col i) ((h.val * y).col j) = om (x.col i) (y.col j) := by
  have hd : h.val 0 0 * h.val 1 1 - h.val 0 1 * h.val 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact h.property
  simp only [om, Matrix.col_apply, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (x 0 i * y 1 j - x 1 i * y 0 j) * hd

lemma beta_act (h : H) (x y : V m) : beta (h.val * x) (h.val * y) = beta x y := by
  ext s; induction s with | _ i j =>
  by_cases e : i = j
  · subst e; simp only [beta_diag, om_mul]
  · simp only [beta_off _ _ e, om_mul]

lemma gam_act (h : H) (x : V m) (w : W m) : gam (h.val * x) w = h.val * gam x w := by
  ext r l
  simp only [gam, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

lemma br_act (h : H) (x y : L m) : br (actL h x) (actL h y) = actL h (br x y) := by
  simp [br, actL, beta_act, gam_act, Matrix.mul_sub]

lemma actL_add (h : H) (x y : L m) : actL h (x + y) = actL h x + actL h y := by
  simp [actL, Matrix.mul_add]

lemma actL_smul (h : H) (c : F) (x : L m) : actL h (c • x) = c • actL h x := by
  simp [actL]

lemma bch_act (h : H) (x y : L m) : bch (actL h x) (actL h y) = actL h (bch x y) := by
  simp only [bch, br_act, actL_add, actL_smul]

lemma actL_mul (h k : H) (x : L m) : actL (h * k) x = actL h (actL k x) := by
  simp [actL, Matrix.mul_assoc]

@[simp] lemma actL_one (x : L m) : actL 1 x = x := by simp [actL]

/-- The action of `SL₂(F₅)` on `N` by automorphisms. -/
def act : H →* MulAut (N m) where
  toFun h :=
    { toFun := fun x => ⟨actL h x.toL⟩
      invFun := fun x => ⟨actL h⁻¹ x.toL⟩
      left_inv := fun x => N.ext (by simp [← actL_mul])
      right_inv := fun x => N.ext (by simp [← actL_mul])
      map_mul' := fun x y => N.ext (bch_act h _ _).symm }
  map_one' := MulEquiv.ext fun x => N.ext (actL_one x.toL)
  map_mul' h k := MulEquiv.ext fun x => N.ext (actL_mul h k x.toL)

/-- Muliarchyk's group `G_m = N ⋊ SL₂(F₅)`. -/
abbrev G (m : ℕ) := N m ⋊[act] H

instance : Finite (G m) := Finite.of_equiv _ SemidirectProduct.equivProd.symm

/-- The element of `G_m` with coordinates `v, w, z, h`. -/
def el (v : V m) (w : W m) (z : V m) (h : H) : G m := ⟨⟨(v, w, z)⟩, h⟩

lemma exists_el (x : G m) : ∃ v w z h, x = el v w z h := ⟨_, _, _, _, rfl⟩

lemma el_inj {v v' : V m} {w w' : W m} {z z' : V m} {h h' : H} :
    el v w z h = el v' w' z' h' ↔ v = v' ∧ w = w' ∧ z = z' ∧ h = h' := by
  constructor
  · intro e
    have e1 := congrArg (fun x : G m => x.left.toL) e
    have e2 := congrArg (fun x : G m => x.right) e
    simp only [el, Prod.mk.injEq] at e1 e2
    exact ⟨e1.1, e1.2.1, e1.2.2, e2⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

lemma el_one : (1 : G m) = el 0 0 0 1 := rfl

lemma el_mul (v v' : V m) (w w' : W m) (z z' : V m) (h h' : H) :
    el v w z h * el v' w' z' h' = el (v + h.val * v') (w + w' + (3 : F) • beta v (h.val * v'))
      (z + h.val * z' + (3 : F) • (gam v w' - gam (h.val * v') w) +
        (3 : F) • (gam v (beta v (h.val * v')) + gam (h.val * v') (beta (h.val * v') v)))
      (h * h') := by
  have : (el v w z h * el v' w' z' h').left.toL =
      bch (v, w, z) (h.val * v', w', h.val * z') := rfl
  refine SemidirectProduct.ext (N.ext ?_) rfl
  rw [this]
  exact Prod.ext (bch_fst _ _) (Prod.ext (bch_mid _ _) (bch_last _ _))

/-! ### `G_m` is perfect -/

lemma mem_derived {A : Type*} [Group A] {x y c : A} (h : x * y = c * (y * x)) :
    c ∈ commutator A := by
  have he : ⁅x, y⁆ = c := by simp [commutatorElement_def, h, mul_assoc]
  exact he ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)

lemma mem_h (h : H) : el 0 0 0 h ∈ commutator (G m) := by
  have hS : commutator H = ⊤ :=
    Matrix.SL2.commutator_eq_top (a := (2 : F)) (by decide) (by decide)
  have hle : (commutator H).map (SemidirectProduct.inr : H →* G m) ≤ commutator (G m) := by
    rw [map_commutator_eq, commutator_def]
    exact Subgroup.commutator_mono le_top le_top
  exact hle (Subgroup.mem_map_of_mem _ (hS ▸ Subgroup.mem_top h))

lemma five_smul (x : V m) : (5 : F) • x = 0 := by
  rw [show (5 : F) = 0 by decide, zero_smul]

lemma five_smul' (x : W m) : (5 : F) • x = 0 := by
  rw [show (5 : F) = 0 by decide, zero_smul]

lemma beta_smul_left (c : F) (x y : V m) : beta (c • x) y = c • beta x y := by
  ext s; induction s with | _ i j =>
  by_cases h : i = j
  · subst h; simp [om]; ring
  · simp [beta_off _ _ h, om]; ring

lemma mem_vz (v z : V m) : el v 0 z 1 ∈ commutator (G m) := by
  apply mem_derived (x := el ((3 : F) • v) 0 ((3 : F) • z) 1) (y := el 0 0 0 (-1))
  have hb : beta v v = 0 := beta_self v
  have hb' : beta v ((3 : F) • v) = 0 := by
    rw [beta_swap, beta_smul_left, hb]; simp
  simp only [el_mul, el_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp; linear_combination (norm := module) five_smul v
  · simp [beta_neg_right, hb']
  · simp [beta_neg_right, beta_neg_left, beta_smul_left, hb, hb']
    linear_combination (norm := module) five_smul z
  · simp

lemma mem_beta (v v' : V m) : el 0 (beta v v') 0 1 ∈ commutator (G m) := by
  obtain ⟨z, hz⟩ : ∃ z, el 0 (beta v v') z 1 ∈ commutator (G m) := by
    have key : ∃ z, el v 0 0 1 * el v' 0 0 1 = el 0 (beta v v') z 1 * (el v' 0 0 1 * el v 0 0 1) := by
      simp only [el_mul, el_inj, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul, mul_one,
        zero_add, add_zero, and_true, beta_zero_left, smul_zero, add_assoc]
      refine ⟨_, add_comm _ _, ?_, (sub_add_cancel _ _).symm⟩
      rw [beta_swap v v']
      linear_combination (norm := module) five_smul' (beta v v')
    obtain ⟨z, hz⟩ := key
    exact ⟨z, mem_derived hz⟩
  have h := (commutator (G m)).mul_mem hz (mem_vz 0 (-z))
  simpa [el_mul] using h

lemma single_eq_beta (i j : Fin m) (c : F) :
    (Pi.single s(i, j) c : W m) = beta (Matrix.single 0 i c) (Matrix.single 1 j 1) := by
  ext s; induction s with | _ k l =>
  by_cases h : k = l
  · subst h
    simp only [beta_diag, om, Matrix.col_apply, Pi.single_apply, Matrix.single_apply, Sym2.eq_iff]
    by_cases h1 : i = k <;> by_cases h2 : j = k <;> simp [h1, h2, eq_comm]
  · simp only [beta_off _ _ h, om, Matrix.col_apply, Pi.single_apply, Matrix.single_apply,
      Sym2.eq_iff]
    by_cases h1 : i = k <;> by_cases h2 : j = l <;> by_cases h3 : i = l <;>
      by_cases h4 : j = k <;> simp_all [eq_comm]

lemma mem_w (w : W m) : el 0 w 0 1 ∈ commutator (G m) := by
  let S : AddSubgroup (W m) :=
    { carrier := {w | el 0 w 0 1 ∈ commutator (G m)}
      zero_mem' := (commutator (G m)).one_mem
      add_mem' := by
        intro a b ha hb
        have h := (commutator (G m)).mul_mem ha hb
        simpa [el_mul] using h
      neg_mem' := by
        intro a ha
        have h : el 0 (-a) 0 1 = (el (0 : V m) a 0 1)⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          rw [el_one]
          simp [el_mul]
        simp only [Set.mem_ofPred_eq, h]
        exact (commutator (G m)).inv_mem ha }
  change w ∈ S
  rw [← Finset.univ_sum_single w]
  refine S.sum_mem fun s _ => ?_
  induction s with | _ i j =>
  rw [single_eq_beta]
  exact mem_beta _ _

theorem G_perfect : commutator (G m) = ⊤ := by
  refine top_unique fun x _ => ?_
  obtain ⟨v, w, z, h, rfl⟩ := exists_el x
  have e : el v w z h = el 0 w 0 1 * el v 0 (z + (3 : F) • gam v w) 1 * el 0 0 0 h := by
    simp [el_mul]
  rw [e]
  exact mul_mem (mul_mem (mem_w w) (mem_vz _ _)) (mem_h h)

/-! ### `G_m` has trivial centre when `m ≥ 1` and `m ≢ 1 (mod 5)` -/

lemma zero_of_eq_neg {n : Type*} {v : n → F} (h : v = -v) : v = 0 := by
  funext i
  exact (by decide : ∀ u : F, u = -u → u = 0) _ (congrFun h i)

lemma zero_of_eq_neg' {v : V m} (h : v = -v) : v = 0 := by
  ext i j
  exact (by decide : ∀ u : F, u = -u → u = 0) _ (congrFun (congrFun h i) j)

/-- `T(a, w) = 0` for all `a` forces `w = 0`, because `m ≢ 1 (mod 5)`. -/
lemma gam_nondeg (hm : (m : F) ≠ 1) (w : W m) (hw : ∀ v : V m, gam v w = 0) : w = 0 := by
  have hoff : ∀ k l : Fin m, k ≠ l → w s(k, l) = 0 := by
    intro k l hkl
    have h := congrFun (congrFun (hw (Matrix.single 0 k 1)) 0) l
    simp only [gam, Matrix.of_apply, Matrix.single_apply, Matrix.zero_apply, hkl, and_false,
      ite_false, mul_zero, add_zero, true_and] at h
    rw [Finset.sum_eq_single k] at h
    · simpa [hkl] using h
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  have hdiag : ∀ k : Fin m, w s(k, k) = ∑ i, w s(i, i) := by
    intro k
    have h := congrFun (congrFun (hw (Matrix.single 0 k 1)) 0) k
    simp only [gam, Matrix.of_apply, Matrix.single_apply, Matrix.zero_apply, true_and,
      ite_true, mul_one] at h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at h ⊢
    simp only [ite_true, zero_add] at h
    have h' : ∑ i ∈ Finset.univ.erase k, w s(i, i) = 0 := by
      rw [← h]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      simp [hik, Ne.symm hik]
    rw [h', add_zero]
  have hD : ∑ i : Fin m, w s(i, i) = 0 := by
    have h : ∑ i : Fin m, w s(i, i) = (m : F) * ∑ i : Fin m, w s(i, i) := by
      conv_lhs => rw [Finset.sum_congr rfl fun k _ => hdiag k]
      simp
    have h2 : ((m : F) - 1) * ∑ i : Fin m, w s(i, i) = 0 := by linear_combination -h
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hm)
  ext s; induction s with | _ k l =>
  by_cases h : k = l
  · subst h; rw [hdiag, hD]; rfl
  · exact hoff k l h

theorem G_center (h0 : 0 < m) (hm : (m : F) ≠ 1) : Subgroup.center (G m) = ⊥ := by
  refine le_bot_iff.mp fun x hx => ?_
  obtain ⟨v, w, z, h, rfl⟩ := exists_el x
  have hc := Subgroup.mem_center_iff.mp hx
  have h1 := hc (el 0 0 0 (-1))
  simp only [el_mul, el_inj] at h1
  obtain ⟨hv, -, hz, -⟩ := h1
  have hv : v = 0 := zero_of_eq_neg' (by simpa using hv.symm)
  subst hv
  have hz : z = 0 := zero_of_eq_neg' (by simpa using hz.symm)
  subst hz
  have h2 : ∀ v' : V m, h.val * v' = v' ∧ gam v' w = 0 := by
    intro v'
    have h3 := hc (el v' 0 0 1)
    simp only [el_mul, el_inj] at h3
    obtain ⟨e1, -, e3, -⟩ := h3
    have e1 : h.val * v' = v' := by simpa using e1.symm
    refine ⟨e1, zero_of_eq_neg' ?_⟩
    have e3 : (3 : F) • gam v' w = -((3 : F) • gam v' w) := by simpa [e1] using e3
    linear_combination (norm := module) (2 : F) • e3 - (2 : F) • five_smul (gam v' w)
  have hw : w = 0 := gam_nondeg hm w fun v' => (h2 v').2
  subst hw
  have hh : h = 1 := by
    ext i j
    have e := congrFun (congrFun (h2 (Matrix.single j ⟨0, h0⟩ 1)).1 i) ⟨0, h0⟩
    simpa [Matrix.single_apply, Matrix.one_apply, eq_comm] using e
  subst hh
  rfl

/-! ### Orders -/

lemma card_H : Nat.card H = 120 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

lemma card_V : Nat.card (V m) = 5 ^ (2 * m) := by
  simp [V, Matrix, ← pow_mul, mul_comm]

lemma card_W : Nat.card (W m) = 5 ^ (m * (m + 1) / 2) := by
  simp [W, Sym2.card, Nat.choose_two_right, mul_comm]

theorem card_G : Nat.card (G m) = 120 * 5 ^ (m * (m + 1) / 2 + 4 * m) := by
  rw [SemidirectProduct.card, Nat.card_congr N.equiv, Nat.card_prod, Nat.card_prod, card_V, card_W,
    card_H]
  ring

/-! ### Centralizers: every one has at least `4 · |W|` elements -/

lemma card_centralizer_mul (g : G m) :
    (conjugatesOf g).ncard * Nat.card (Subgroup.centralizer {g}) = Nat.card (G m) := by
  rw [← Subgroup.index_centralizer_eq_ncard g, mul_comm]
  exact Subgroup.card_mul_index _

lemma mem_cent {g x : G m} : x ∈ Subgroup.centralizer {g} ↔ x * g = g * x := by
  rw [Subgroup.mem_centralizer_singleton_iff]; rfl

/-- Elements `(w', z')` of `A = W ⊕ Z` commuting with `el v w z h`. -/
def cA (v : V m) (h : H) : AddSubgroup (W m × V m) :=
  { carrier := {p | p.2 - h.val * p.2 = gam v p.1}
    zero_mem' := by simp
    add_mem' := by
      intro a b ha hb
      simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Matrix.mul_add, gam_add_right] at *
      rw [← ha, ← hb]; abel
    neg_mem' := by
      intro a ha
      simp only [Set.mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg, Matrix.mul_neg, gam_neg_right] at *
      rw [← ha]; abel }

lemma card_cA (v : V m) (h : H) : Nat.card (W m) ≤ Nat.card (cA v h) := by
  let f : W m × V m →+ V m :=
    { toFun := fun p => p.2 - h.val * p.2 - gam v p.1
      map_zero' := by simp
      map_add' := by intro a b; simp [Matrix.mul_add, gam_add_right]; abel }
  have hk : f.ker = cA v h := by
    ext p
    exact sub_eq_zero
  have h1 : Nat.card f.ker * f.ker.index = Nat.card (W m × V m) := AddSubgroup.card_mul_index _
  rw [AddSubgroup.index_ker, hk, Nat.card_prod] at h1
  have h2 : Nat.card f.range ≤ Nat.card (V m) :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  have h3 : 0 < Nat.card (V m) := Nat.card_pos
  refine Nat.le_of_mul_le_mul_right ?_ h3
  rw [← h1]
  exact Nat.mul_le_mul_left _ h2

lemma cA_comm {v : V m} {h : H} (w : W m) (z : V m) {p : W m × V m} (hp : p ∈ cA v h) :
    el 0 p.1 p.2 1 * el v w z h = el v w z h * el 0 p.1 p.2 1 := by
  have hp : p.2 - h.val * p.2 = gam v p.1 := hp
  simp only [el_mul, el_inj]
  refine ⟨by simp, by simp [add_comm], ?_, by simp⟩
  simp
  linear_combination (norm := module) hp - five_smul (gam v p.1)

/-- If the powers `g^0, …, g^4` lie in different cosets of `A`, then `|C(g)| ≥ 5 |W|`. -/
lemma cent_five (v : V m) (w : W m) (z : V m) (h : H)
    (hd : ∀ i j : Fin 5, (el v w z h ^ (i : ℕ)).right = (el v w z h ^ (j : ℕ)).right →
      (el v w z h ^ (i : ℕ)).left.toL.1 = (el v w z h ^ (j : ℕ)).left.toL.1 → i = j) :
    5 * Nat.card (W m) ≤ Nat.card (Subgroup.centralizer {el v w z h}) := by
  set g := el v w z h with hg
  let f : Fin 5 × cA v h → Subgroup.centralizer {g} := fun q =>
    ⟨g ^ (q.1 : ℕ) * el 0 q.2.1.1 q.2.1.2 1, by
      rw [mem_cent, mul_assoc, hg, cA_comm w z q.2.2, ← mul_assoc, ← mul_assoc, pow_mul_comm']⟩
  have hf : Function.Injective f := by
    rintro ⟨i, p⟩ ⟨j, q⟩ e
    have e : g ^ (i : ℕ) * el 0 p.1.1 p.1.2 1 = g ^ (j : ℕ) * el 0 q.1.1 q.1.2 1 :=
      congrArg Subtype.val e
    have e1 := congrArg (fun x : G m => x.right) e
    have e2 := congrArg (fun x : G m => x.left.toL.1) e
    obtain ⟨a, b, c, k, hi⟩ := exists_el (g ^ (i : ℕ))
    obtain ⟨a', b', c', k', hj⟩ := exists_el (g ^ (j : ℕ))
    have hij : i = j := by
      apply hd
      · have r1 : ∀ p : W m × V m, (el 0 p.1 p.2 1).right = 1 := fun _ => rfl
        simpa only [SemidirectProduct.mul_right, r1, mul_one] using e1
      · rw [hi, hj, el_mul, el_mul] at e2
        rw [hi, hj]
        have e2 : a + k.val * (0 : V m) = a' + k'.val * (0 : V m) := e2
        change a = a'
        simpa using e2
    subst hij
    have e3 := mul_left_cancel e
    rw [el_inj] at e3
    exact Prod.ext rfl (Subtype.ext (Prod.ext e3.2.1 e3.2.2.1))
  have h1 := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, Nat.card_fin] at h1
  exact (Nat.mul_le_mul_left 5 (card_cA v h)).trans h1

lemma pow_right (g : G m) (n : ℕ) : (g ^ n).right = g.right ^ n :=
  map_pow (SemidirectProduct.rightHom : G m →* H) g n

lemma pow_el_one (v : V m) (w : W m) (z : V m) (n : ℕ) :
    (el v w z 1 ^ n).left.toL.1 = (n : F) • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, b, c, k, hi⟩ := exists_el (el v w z 1 ^ n)
    have hk : k = 1 := by
      have := pow_right (el v w z 1) n
      rw [hi] at this
      simpa [el] using this
    subst hk
    rw [hi] at ih
    have ih : a = (n : F) • v := ih
    rw [pow_succ, hi, el_mul]
    simp [el, ih, add_smul]

/-- Every element of `SL₂(F₅)` commutes with at least four elements. -/
lemma card_cent_H : ∀ h : H, 4 ≤ (Finset.univ.filter fun k : H => k * h = h * k).card := by
  decide +kernel

lemma unipotent_pow_five : ∀ h : H, h.val 0 0 + h.val 1 1 = 2 → h ^ 5 = 1 := by decide +kernel

lemma unipotent_pow (h : H) (ht : h.val 0 0 + h.val 1 1 = 2) (h1 : h ≠ 1) (i j : Fin 5)
    (e : h ^ (i : ℕ) = h ^ (j : ℕ)) : i = j := by
  have ho : orderOf h = 5 := orderOf_eq_prime (unipotent_pow_five h ht) h1
  have hi : (i : ℕ) ∈ Set.Iio (orderOf h) := by rw [ho]; exact i.isLt
  have hj : (j : ℕ) ∈ Set.Iio (orderOf h) := by rw [ho]; exact j.isLt
  exact Fin.ext (pow_injOn_Iio_orderOf hi hj e)

/-- `diag(2, 3)`. -/
def h₀ : H := ⟨!![2, 0; 0, 3], by decide⟩

lemma card_cent_h₀ : (Finset.univ.filter fun k : H => k * h₀ = h₀ * k).card = 4 := by
  decide +kernel

/-- If `h` has no eigenvalue `1`, then `h - 1` is invertible. -/
lemma solve (h : H) (ht : h.val 0 0 + h.val 1 1 ≠ 2) (t : V m) : ∃ u : V m, h.val * u - u = t := by
  have hd : h.val 0 0 * h.val 1 1 - h.val 0 1 * h.val 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact h.property
  have hu : IsUnit (h.val - 1).det := by
    rw [isUnit_iff_ne_zero, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), sub_zero]
    intro h2
    apply ht
    linear_combination hd - h2
  refine ⟨(h.val - 1)⁻¹ * t, ?_⟩
  have : h.val * ((h.val - 1)⁻¹ * t) - (h.val - 1)⁻¹ * t = (h.val - 1) * ((h.val - 1)⁻¹ * t) := by
    rw [Matrix.sub_mul, Matrix.one_mul]
  rw [this, Matrix.mul_nonsing_inv_cancel_left _ _ hu]

/-- If `h - 1` is invertible, `el v w z h` is conjugate to some `el 0 w' 0 h`. -/
lemma conj_reduce (v : V m) (w : W m) (z : V m) (h : H) (ht : h.val 0 0 + h.val 1 1 ≠ 2) :
    ∃ w', IsConj (el v w z h) (el 0 w' 0 h) := by
  obtain ⟨v1, hv1⟩ := solve h ht v
  obtain ⟨z1, hz1⟩ := solve h ht (z + (3 : F) • gam v1 w +
    (3 : F) • (gam v1 (beta v1 v) + gam v (beta v v1)) +
    (3 : F) • gam (h.val * v1) (w + (3 : F) • beta v1 v))
  refine ⟨w + (3 : F) • beta v1 v, isConj_iff.mpr ⟨el v1 0 z1 1, ?_⟩⟩
  rw [mul_inv_eq_iff_eq_mul]
  simp only [el_mul, el_inj]
  refine ⟨?_, by simp, ?_, by simp⟩
  · simp; rw [← hv1]; abel
  · simp
    linear_combination (norm := module) -hz1

/-- The elements `el 0 w' 0 k` with `k h = h k` commute with `el 0 w 0 h`. -/
lemma cent_diag_le (w : W m) (h : H) :
    Nat.card (W m) * (Finset.univ.filter fun k : H => k * h = h * k).card ≤
      Nat.card (Subgroup.centralizer {el (0 : V m) w 0 h}) := by
  let f : W m × (Finset.univ.filter fun k : H => k * h = h * k) →
      Subgroup.centralizer {el (0 : V m) w 0 h} := fun q =>
    ⟨el 0 q.1 0 q.2.1, by
      have hq := (Finset.mem_filter.mp q.2.2).2
      rw [mem_cent]; simp [el_mul, hq, add_comm]⟩
  have hf : Function.Injective f := by
    rintro ⟨a, b⟩ ⟨c, d⟩ e
    have e := el_inj.mp (congrArg Subtype.val e)
    exact Prod.ext e.2.1 (Subtype.ext e.2.2.2)
  have := Nat.card_le_card_of_injective f hf
  rwa [Nat.card_prod, Nat.card_eq_fintype_card (α := Finset.filter _ _), Fintype.card_coe] at this

lemma cent_diag_eq (w : W m) (h : H) (ht : h.val 0 0 + h.val 1 1 ≠ 2) :
    Nat.card (Subgroup.centralizer {el (0 : V m) w 0 h}) ≤
    Nat.card (W m) * (Finset.univ.filter fun k : H => k * h = h * k).card := by
  have key : ∀ u : V m, h.val * u = u → u = 0 := by
    intro u hu
    have hs : Function.Surjective (fun u : V m => h.val * u - u) := solve h ht
    have hi := Finite.injective_iff_surjective.mpr hs
    exact hi (by simp [hu])
  let f : Subgroup.centralizer {el (0 : V m) w 0 h} →
      W m × (Finset.univ.filter fun k : H => k * h = h * k) := fun x =>
    (x.1.left.toL.2.1, ⟨x.1.right, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      congrArg (fun y : G m => y.right) (mem_cent.mp x.2)⟩⟩)
  have hx : ∀ x ∈ Subgroup.centralizer {el (0 : V m) w 0 h}, x.left.toL.1 = 0 ∧ x.left.toL.2.2 = 0 := by
    intro x hx
    obtain ⟨v1, w1, z1, k, rfl⟩ := exists_el x
    have e := mem_cent.mp hx
    simp only [el_mul, el_inj] at e
    obtain ⟨e1, -, e3, -⟩ := e
    have hv : v1 = 0 := key v1 (by simpa using e1.symm)
    subst hv
    have hz : z1 = 0 := key z1 (by simpa using e3.symm)
    exact ⟨rfl, hz⟩
  have hf : Function.Injective f := by
    rintro ⟨x, hx1⟩ ⟨y, hy1⟩ e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Subtype.val (congrArg Prod.snd e)
    have a := hx x hx1
    have b := hx y hy1
    refine Subtype.ext (SemidirectProduct.ext (N.ext (Prod.ext ?_ (Prod.ext e1 ?_))) e2)
    · rw [a.1, b.1]
    · rw [a.2, b.2]
  have := Nat.card_le_card_of_injective f hf
  rwa [Nat.card_prod, Nat.card_eq_fintype_card (α := Finset.filter _ _), Fintype.card_coe] at this

/-- Every centralizer in `G_m` (`m ≥ 1`) has at least `4 |W|` elements. -/
theorem cent_lower (hm : 0 < m) (g : G m) :
    4 * Nat.card (W m) ≤ Nat.card (Subgroup.centralizer {g}) := by
  obtain ⟨v, w, z, h, rfl⟩ := exists_el g
  by_cases ht : h.val 0 0 + h.val 1 1 = 2
  · refine (Nat.mul_le_mul_right _ (by norm_num : 4 ≤ 5)).trans ?_
    by_cases h1 : h = 1
    · subst h1
      by_cases hv : v = 0
      · subst hv
        let f : W m × V m → Subgroup.centralizer {el (0 : V m) w z 1} := fun q =>
          ⟨el 0 q.1 q.2 1, by rw [mem_cent]; simp [el_mul, add_comm]⟩
        have hf : Function.Injective f := by
          rintro ⟨a, b⟩ ⟨c, d⟩ e
          have e := el_inj.mp (congrArg Subtype.val e)
          exact Prod.ext e.2.1 e.2.2.1
        have h2 := Nat.card_le_card_of_injective f hf
        rw [Nat.card_prod, mul_comm] at h2
        refine (Nat.mul_le_mul_right _ ?_).trans h2
        rw [card_V]
        calc 5 = 5 ^ 1 := by norm_num
          _ ≤ 5 ^ (2 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
      · refine cent_five v w z 1 fun i j _ e => ?_
        rw [pow_el_one, pow_el_one, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at e
        exact (by decide : ∀ i j : Fin 5, ((i : ℕ) : F) = ((j : ℕ) : F) → i = j) i j
          (sub_eq_zero.mp (e.resolve_right hv))
    · refine cent_five v w z h fun i j e _ => unipotent_pow h ht h1 i j ?_
      rwa [pow_right, pow_right] at e
  · obtain ⟨w', hc⟩ := conj_reduce v w z h ht
    have h1 := card_centralizer_mul (el v w z h)
    have h2 := card_centralizer_mul (el (0 : V m) w' 0 h)
    rw [hc.conjugatesOf_eq, ← h2] at h1
    have hp : 0 < (conjugatesOf (el (0 : V m) w' 0 h)).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, mem_conjugatesOf_self⟩
    rw [Nat.eq_of_mul_eq_mul_left hp h1, mul_comm]
    exact (Nat.mul_le_mul_left _ (card_cent_H h)).trans (cent_diag_le w' h)

/-- The largest conjugacy class of `G_m` has exactly `30 · 5^(4m)` elements. -/
theorem max_class (hm : 0 < m) :
    IsGreatest {k | ∃ x : G m, k = (conjugatesOf x).ncard} (30 * 5 ^ (4 * m)) := by
  have hG : Nat.card (G m) = 30 * 5 ^ (4 * m) * (4 * Nat.card (W m)) := by
    rw [card_G, card_W]; ring
  have hW : 0 < 4 * Nat.card (W m) := Nat.mul_pos (by norm_num) Nat.card_pos
  constructor
  · refine ⟨el 0 0 0 h₀, ?_⟩
    have hc : Nat.card (Subgroup.centralizer {el (0 : V m) 0 0 h₀}) = 4 * Nat.card (W m) := by
      refine le_antisymm ?_ (cent_lower hm _)
      have := cent_diag_eq (0 : W m) h₀ (by decide)
      rwa [card_cent_h₀, mul_comm] at this
    have h1 := card_centralizer_mul (el (0 : V m) 0 0 h₀)
    rw [hc, hG] at h1
    exact (Nat.eq_of_mul_eq_mul_right hW h1).symm
  · rintro k ⟨x, rfl⟩
    have h1 := card_centralizer_mul x
    rw [hG] at h1
    refine Nat.le_of_mul_le_mul_right ?_ hW
    rw [← h1]
    exact Nat.mul_le_mul_left _ (cent_lower hm x)

/-! ### The answers -/

/-- **Muliarchyk, Theorem 6.1, first part.** For `m ≥ 1`, `m ≢ 1 (mod 5)` (so `m ≥ 2`), `G_m` is a
finite perfect centreless group of order `120 · 5^(m(m+1)/2 + 4m)`, and the largest size of a
conjugacy class is `30 · 5^(4m)`. -/
theorem family (hm : 0 < m) (hm1 : ¬ m ≡ 1 [MOD 5]) :
    commutator (G m) = ⊤ ∧ Subgroup.center (G m) = ⊥ ∧
      Nat.card (G m) = 120 * 5 ^ (m * (m + 1) / 2 + 4 * m) ∧
      IsGreatest {k | ∃ x : G m, k = (conjugatesOf x).ncard} (30 * 5 ^ (4 * m)) := by
  refine ⟨G_perfect, G_center hm fun h => hm1 ?_, card_G, max_class hm⟩
  exact (ZMod.natCast_eq_natCast_iff m 1 5).mp (by simpa using h)

/-- **Muliarchyk, Theorem 1.1.** There is a perfect centreless finite group of order `120 · 5^68`
whose largest conjugacy class has `30 · 5^32` elements. -/
theorem muliarchyk_1_1 : ∃ (A : Type) (_ : Group A) (_ : Finite A),
    commutator A = ⊤ ∧ Subgroup.center A = ⊥ ∧ Nat.card A = 120 * 5 ^ 68 ∧
      IsGreatest {k | ∃ x : A, k = (conjugatesOf x).ncard} (30 * 5 ^ 32) :=
  ⟨G 8, inferInstance, inferInstance, family (m := 8) (by norm_num) (by decide)⟩

/-- **Kourovka Notebook 20.30** (P. M. Neumann and M. R. Vaughan-Lee; I. B. Gorshkov). "Let `G` be a
perfect and centreless finite group, and let `n` be the maximum size of a conjugate class in `G`.
Is it true that `|G| ≤ n²`?" The answer is no. -/
theorem kourovka_20_30 :
    ¬ ∀ (A : Type) [Group A] [Finite A], commutator A = ⊤ → Subgroup.center A = ⊥ →
      ∀ n : ℕ, IsGreatest {k | ∃ x : A, k = (conjugatesOf x).ncard} n → Nat.card A ≤ n ^ 2 := by
  intro H
  obtain ⟨h1, h2, h3, h4⟩ := family (m := 8) (by norm_num) (by decide)
  have h := H (G 8) h1 h2 _ h4
  rw [h3] at h
  norm_num at h

/-- **Muliarchyk, Theorem 6.1, second part.** No bound `|G| ≤ C · n^c` holds for all perfect
centreless finite groups. -/
theorem no_polynomial_bound (C c : ℕ) : ∃ (A : Type) (_ : Group A) (_ : Finite A),
    commutator A = ⊤ ∧ Subgroup.center A = ⊥ ∧
      ∀ n : ℕ, IsGreatest {k | ∃ x : A, k = (conjugatesOf x).ncard} n → C * n ^ c < Nat.card A := by
  obtain ⟨m, hmd⟩ : ∃ m, m = 5 * (C + 8 * c + 1) := ⟨_, rfl⟩
  have hm : 0 < m := by omega
  have hm1 : ¬ m ≡ 1 [MOD 5] := by
    intro h; have : m % 5 = 1 % 5 := h; omega
  obtain ⟨h1, h2, h3, h4⟩ := family hm hm1
  refine ⟨G m, inferInstance, inferInstance, h1, h2, fun n hn => ?_⟩
  rw [hn.unique h4, h3]
  have hC : C < 5 ^ C := Nat.lt_pow_self (by norm_num)
  have h30 : 30 * 5 ^ (4 * m) ≤ 5 ^ (4 * m + 3) := by rw [pow_add]; omega
  have he : C + (4 * m + 3) * c ≤ m * (m + 1) / 2 + 4 * m := by
    refine le_add_right ((Nat.le_div_iff_mul_le (by norm_num)).mpr ?_)
    have e : m * (m + 1) = 5 * (m * C) + 40 * (m * c) + 6 * m := by
      calc m * (m + 1) = m * (5 * (C + 8 * c + 1) + 1) := by rw [← hmd]
        _ = _ := by ring
    have e1 : 1 * C ≤ m * C := Nat.mul_le_mul_right _ hm
    have e2 : 1 * c ≤ m * c := Nat.mul_le_mul_right _ hm
    rw [e]
    linarith [Nat.zero_le (m * c), Nat.zero_le (m * C)]
  calc C * (30 * 5 ^ (4 * m)) ^ c ≤ 5 ^ C * (5 ^ (4 * m + 3)) ^ c :=
        Nat.mul_le_mul hC.le (Nat.pow_le_pow_left h30 c)
    _ = 5 ^ (C + (4 * m + 3) * c) := by rw [← pow_mul, ← pow_add]
    _ ≤ 5 ^ (m * (m + 1) / 2 + 4 * m) := Nat.pow_le_pow_right (by norm_num) he
    _ < 120 * 5 ^ (m * (m + 1) / 2 + 4 * m) := by
        have : 0 < 5 ^ (m * (m + 1) / 2 + 4 * m) := by positivity
        omega

end Kourovka2030
