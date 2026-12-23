module

public import Toeplitz20.Tree
public import Toeplitz20.Factor

@[expose] public section

/-!
# What a successful run proves

`run_spec`: if `run c = true`, then for every code `n = c * 2 ^ kk + m` with `m < 2 ^ kk` the matrix with first
row `t n` has `|det| < D`, or `n = m0` and `|det| = D`.
-/

namespace Toeplitz20

open Matrix

/-- `t_e` for the code `n`: `t_0 = 0`, and `t_e` is bit `e - 1` of `n`. -/
def tb (n : ℕ) : ℕ → Bool
  | 0 => false
  | i + 1 => n.testBit i

/-- The same as an integer. -/
def tv (n e : ℕ) : ℤ := bi (tb n e)

theorem tMask_spec (c e : ℕ) : IsMask (tMask c e) (fun m => tb (c * 2 ^ kk + m % 2 ^ kk) e) := by
  cases e with
  | zero => exact (pk_zero kk).symm
  | succ i => exact bitMask_spec c i

/-- The exterior algebra used for the proof. -/
abbrev E := ExteriorAlgebra ℤ (Fin 10 → ℤ)

/-- Its generators. -/
noncomputable def gens : List E := List.ofFn fun j : Fin 10 => ExteriorAlgebra.ι ℤ (Pi.single j (1 : ℤ))

theorem ac_map (l : List (Fin 10 → ℤ)) : AC (l.map (ExteriorAlgebra.ι ℤ)) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    refine ⟨ExteriorAlgebra.ι_sq_zero a, ?_, ih⟩
    intro e' he'
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 he'
    exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap b a)

theorem ac_gens : AC gens := by
  have : gens = (List.ofFn fun j : Fin 10 => (Pi.single j (1 : ℤ) : Fin 10 → ℤ)).map (ExteriorAlgebra.ι ℤ) := by
    rw [List.map_ofFn]; rfl
  rw [this]; exact ac_map _

/-- `a j • e_0 + a (j + 1) • e_1 + ...`. -/
def lsum {A : Type*} [Ring A] (a : ℕ → ℤ) : List A → ℕ → A
  | [], _ => 0
  | e :: es, j => a j • e + lsum a es (j + 1)

theorem mkRow_spec {A : Type*} [Ring A] (c i : ℕ) (es : List A) : ∀ j : ℕ, RowRep es (mkRow c i es.length j)
    (fun m => lsum (fun j => tv (c * 2 ^ kk + m % 2 ^ kk) (ad i j)) es j)
    (fun m => lsum (fun j => tv (c * 2 ^ kk + m % 2 ^ kk) (19 - i - j)) es j) := by
  induction es with
  | nil => intro j; exact RowRep.nil
  | cons e es ih =>
    intro j
    exact RowRep.cons e es _ _ _ _ _ _ _ (tMask_spec c (ad i j)) (tMask_spec c (19 - i - j)) (ih (j + 1))

theorem lsum_gens (a : ℕ → ℤ) : lsum a gens 0 = ExteriorAlgebra.ι ℤ (fun j : Fin 10 => a j) := by
  have h : (fun j : Fin 10 => a j) = ∑ j : Fin 10, a j • (Pi.single j (1 : ℤ) : Fin 10 → ℤ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h, map_sum]
  simp only [map_zsmul, Fin.sum_univ_succ, Fin.sum_univ_zero, gens, List.ofFn_succ, List.ofFn_zero, lsum]
  rfl

/-- Product of the last `i` rows of `B ± H`, in the exterior algebra. -/
noncomputable def pr (n : ℕ) (s : ℤ) : ℕ → E
  | 0 => 1
  | i + 1 => ExteriorAlgebra.ι ℤ (fun j : Fin 10 => tv n (ad (9 - i) j) + s * tv n (19 - (9 - i) - j)) * pr n s i

theorem gens_length : gens.length = 10 := by simp [gens]

theorem ev_spec (c : ℕ) (sh : Bool) (i : ℕ) (hi : i ≤ 10) :
    Rep (20 ^ i) gens (ev c sh i) (fun m => pr (c * 2 ^ kk + m % 2 ^ kk) (sg sh) i) := by
  induction i with
  | zero =>
    have := start_spec gens
    rw [gens_length] at this
    exact this
  | succ i ih =>
    have hB : 20 ^ i < 2 ^ w := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega : i ≤ 9)) (by norm_num)
    have hr := mkRow_spec c (9 - i) gens 0
    have h := mul_spec hB hr ac_gens true sh (ih (by omega))
    rw [gens_length] at h
    have h20 : 2 * 10 * 20 ^ i = 20 ^ (i + 1) := by ring
    rw [h20] at h
    refine Rep.congr h (fun m => ?_)
    show (sg true • lsum _ gens 0 + sg sh • lsum _ gens 0) * _ = ExteriorAlgebra.ι ℤ _ * _
    rw [lsum_gens, lsum_gens, ← map_zsmul, ← map_zsmul, ← map_add]
    congr 2
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp [sg]

theorem pr_ten (n : ℕ) (s : ℤ) : pr n s 10 = ExteriorAlgebra.ιMulti ℤ 10 (fun i j => fac (tv n) s i j) := by
  rw [ExteriorAlgebra.ιMulti_apply]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, pr]
  rfl

/-- The linear form on the exterior algebra that is the determinant in degree 10. -/
noncomputable def detForm : E →ₗ[ℤ] ℤ :=
  ExteriorAlgebra.liftAlternating (Pi.single 10 (Matrix.detRowAlternating (n := Fin 10) (R := ℤ)))

theorem lift_det (n : ℕ) (M : Fin n → Fin n → ℤ) :
    ExteriorAlgebra.liftAlternating (Pi.single n (Matrix.detRowAlternating (n := Fin n) (R := ℤ)))
      (ExteriorAlgebra.ιMulti ℤ n M) = Matrix.det (Matrix.of M) := by
  rw [ExteriorAlgebra.liftAlternating_apply_ιMulti, Pi.single_eq_same]
  rfl

theorem detForm_ιMulti (M : Matrix (Fin 10) (Fin 10) ℤ) :
    detForm (ExteriorAlgebra.ιMulti ℤ 10 (fun i j => M i j)) = M.det := by
  unfold detForm
  exact lift_det 10 (fun i j => M i j)

theorem gens_prod : gens.prod =
    ExteriorAlgebra.ιMulti ℤ 10 (fun i j => (1 : Matrix (Fin 10) (Fin 10) ℤ) i j) := by
  rw [ExteriorAlgebra.ιMulti_apply]
  unfold gens
  congr 2
  funext j
  congr 1
  ext k
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

/-- One factor: the packed top coefficient holds its determinants. -/
theorem fac_spec (c : ℕ) (sh : Bool) (h : ok (ev c sh 10) = true) : ∃ f g : ℕ → ℕ, (∀ m, f m < 2 ^ w) ∧
    (∀ m, g m < 2 ^ w) ∧ topP (ev c sh 10) = pk kk f ∧ topN (ev c sh 10) = pk kk g ∧
    ∀ m < 2 ^ kk, (fac (tv (c * 2 ^ kk + m)) (sg sh)).det = (f m : ℤ) - g m := by
  obtain ⟨f, g, hf, hg, h1, h2, h3⟩ := ok_spec (ev_spec c sh 10 le_rfl) h
  have hB : 20 ^ 10 < 2 ^ w := by norm_num
  refine ⟨f, g, fun m => (hf m).trans_lt hB, fun m => (hg m).trans_lt hB, h1, h2, fun m hm => ?_⟩
  have := congrArg detForm (h3 m)
  rw [Nat.mod_eq_of_lt hm, pr_ten, detForm_ιMulti, gens_prod, ← zsmul_one, mul_smul_comm, mul_one, map_zsmul,
    detForm_ιMulti, det_one, smul_eq_mul, mul_one] at this
  exact this

/-- The symmetric Toeplitz matrix with first row `t 0, t 1, ..., t 19`. -/
def toe (t : ℕ → ℤ) : Matrix (Fin 20) (Fin 20) ℤ := Matrix.of fun i j => t (ad i j)

theorem and3 : ∀ a b c : Bool, (Bool.rec false (Bool.rec false c b) a : Bool) = true → a = true ∧ b = true ∧ c = true := by
  decide

section

attribute [local irreducible] ev chk ok topP topN

theorem run_and (c : ℕ) (h : run c = true) : ok (ev c true 10) = true ∧ ok (ev c false 10) = true ∧
    chk kk (topP (ev c true 10)) (topN (ev c true 10)) (topP (ev c false 10)) (topN (ev c false 10))
      (c * 2 ^ kk) = true := by
  unfold run at h
  exact and3 _ _ _ h

theorem run_spec (c : ℕ) (h : run c = true) (m : ℕ) (hm : m < 2 ^ kk) :
    if c * 2 ^ kk + m = m0 then (toe (tv (c * 2 ^ kk + m))).det.natAbs = D
    else (toe (tv (c * 2 ^ kk + m))).det.natAbs < D := by
  obtain ⟨h1, h2, h'⟩ := run_and c h
  obtain ⟨f, g, hf, hg, e1, e2, e3⟩ := fac_spec c true h1
  obtain ⟨f', g', hf', hg', e1', e2', e3'⟩ := fac_spec c false h2
  rw [e1, e2, e1', e2'] at h'
  have key := chk_spec kk f g f' g' (c * 2 ^ kk) hf hg hf' hg' h' m hm
  have hd : (toe (tv (c * 2 ^ kk + m))).det.natAbs = dist (f m) (g m) * dist (f' m) (g' m) := by
    unfold toe
    rw [det_toeplitz, Int.natAbs_mul, dist_eq, dist_eq, ← e3 m hm, ← e3' m hm]
    rfl
  rw [hd]
  exact key

end

end Toeplitz20
