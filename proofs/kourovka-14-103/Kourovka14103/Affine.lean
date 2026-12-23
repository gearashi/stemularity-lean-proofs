module

public import Kourovka14103.General

@[expose] public section

/-!
# The counterexample for every odd prime `p`

`G = F² ⋊ GL(2, F)` with `F = ℤ/r`, `r ≡ 1 (mod pq)` prime, `H = GL(2, F)`,
`a = diag(t, t⁻¹)` with `t` of order `p`, `b = s·1` with `s` of order `q`.
-/

namespace Kourovka14103

open Subgroup Matrix

/-- The affine group `F² ⋊ GL(2, F)`: the pair `(w, A)` is the map `v ↦ A v + w`. -/
@[ext]
structure Aff (F : Type) [Field F] where
  w : Fin 2 → F
  A : GL (Fin 2) F

namespace Aff

variable {F : Type} [Field F]

instance : Mul (Aff F) := ⟨fun g h => ⟨g.w + (g.A : Matrix (Fin 2) (Fin 2) F) *ᵥ h.w, g.A * h.A⟩⟩
instance : One (Aff F) := ⟨⟨0, 1⟩⟩
instance : Inv (Aff F) :=
  ⟨fun g => ⟨-(((g.A⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ g.w), g.A⁻¹⟩⟩

@[simp] theorem mul_w (g h : Aff F) :
    (g * h).w = g.w + (g.A : Matrix (Fin 2) (Fin 2) F) *ᵥ h.w := rfl
@[simp] theorem mul_A (g h : Aff F) : (g * h).A = g.A * h.A := rfl
@[simp] theorem one_w : (1 : Aff F).w = 0 := rfl
@[simp] theorem one_A : (1 : Aff F).A = 1 := rfl
@[simp] theorem inv_w (g : Aff F) :
    (g⁻¹).w = -(((g.A⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ g.w) := rfl
@[simp] theorem inv_A (g : Aff F) : (g⁻¹).A = g.A⁻¹ := rfl

instance : Group (Aff F) :=
  Group.ofLeftAxioms
    (by
      intro g h k
      ext1
      · simp only [mul_w, mul_A, Units.val_mul, mulVec_add, mulVec_mulVec, add_assoc]
      · simp only [mul_A, mul_assoc])
    (by intro g; ext1 <;> simp)
    (by
      intro g
      ext1
      · simp only [mul_w, inv_w, inv_A, one_w, neg_add_cancel]
      · simp)

/-- The linear part. -/
def lin : Aff F →* GL (Fin 2) F where
  toFun := A
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The inclusion of the linear group. -/
def incl : GL (Fin 2) F →* Aff F where
  toFun M := ⟨0, M⟩
  map_one' := rfl
  map_mul' M N := by ext1 <;> simp

@[simp] theorem lin_apply (g : Aff F) : lin g = g.A := rfl
@[simp] theorem incl_w (M : GL (Fin 2) F) : (incl M).w = 0 := rfl
@[simp] theorem incl_A (M : GL (Fin 2) F) : (incl M).A = M := rfl

/-- Diagonal matrices. -/
def diag : Fˣ × Fˣ →* GL (Fin 2) F where
  toFun u := ⟨!![(u.1 : F), 0; 0, (u.2 : F)], !![((u.1⁻¹ : Fˣ) : F), 0; 0, ((u.2⁻¹ : Fˣ) : F)],
    by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' u v := by ext i j; fin_cases i <;> fin_cases j <;> simp

theorem diag_val (u : Fˣ × Fˣ) :
    ((diag u : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = !![(u.1 : F), 0; 0, (u.2 : F)] := rfl

/-- Upper unitriangular matrices. -/
def upper : Multiplicative F →* GL (Fin 2) F where
  toFun x := ⟨!![1, x.toAdd; 0, 1], !![1, -x.toAdd; 0, 1],
    by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' u v := by ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]

/-- Lower unitriangular matrices. -/
def lower : Multiplicative F →* GL (Fin 2) F where
  toFun x := ⟨!![1, 0; x.toAdd, 1], !![1, 0; -x.toAdd, 1],
    by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' u v := by ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]

theorem upper_val (x : Multiplicative F) :
    ((upper x : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = !![1, x.toAdd; 0, 1] := rfl

theorem lower_val (x : Multiplicative F) :
    ((lower x : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = !![1, 0; x.toAdd, 1] := rfl

/-- `a = diag(t, t⁻¹)`. -/
def elA (t : Fˣ) : Aff F := incl (diag (t, t⁻¹))

/-- `b = s · 1`. -/
def elB (s : Fˣ) : Aff F := incl (diag (s, s))

/-- `H`: the stabiliser of the origin. -/
def stab (F : Type) [Field F] : Subgroup (Aff F) := (incl (F := F)).range

theorem mem_stab {g : Aff F} : g ∈ stab F ↔ g.w = 0 := by
  constructor
  · rintro ⟨M, rfl⟩; rfl
  · intro h; exact ⟨g.A, by ext1 <;> simp [h]⟩

/-- The translations. -/
def transl (F : Type) [Field F] : Subgroup (Aff F) := (lin (F := F)).ker

theorem mem_transl {g : Aff F} : g ∈ transl F ↔ g.A = 1 := Iff.rfl

theorem diag_scalar_comm (s : Fˣ) (M : GL (Fin 2) F) : diag (s, s) * M = M * diag (s, s) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag_val, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

theorem elA_pow_eq_one {t : Fˣ} {n : ℕ} (h : t ^ n = 1) : elA t ^ n = 1 := by
  rw [elA, ← map_pow, ← map_pow, Prod.pow_mk, inv_pow, h, inv_one, ← Prod.one_eq_mk, map_one,
    map_one]

theorem elB_pow_eq_one {s : Fˣ} {n : ℕ} (h : s ^ n = 1) : elB s ^ n = 1 := by
  rw [elB, ← map_pow, ← map_pow, Prod.pow_mk, h, ← Prod.one_eq_mk, map_one, map_one]

theorem elA_ne_one {t : Fˣ} (h : t ≠ 1) : elA t ≠ 1 := by
  intro h1
  have := congrArg (fun g : Aff F => (g.A : Matrix (Fin 2) (Fin 2) F) 0 0) h1
  simp [elA, diag_val] at this
  exact h this

theorem elB_ne_one {s : Fˣ} (h : s ≠ 1) : elB s ≠ 1 := by
  intro h1
  have := congrArg (fun g : Aff F => (g.A : Matrix (Fin 2) (Fin 2) F) 0 0) h1
  simp [elB, diag_val] at this
  exact h this

/-- The hypothesis of the problem for `g ∉ H`. -/
theorem frobenius_of_not_mem [Finite F] {t s : Fˣ} {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ht : orderOf t = p) (hs : orderOf s = q) {g : Aff F} (hg : g ∉ stab F) :
    (closure {elA t, g⁻¹ * elB s * g} : Set (Aff F)).Finite ∧
      ∃ K C : Subgroup (Aff F),
        IsFrobenius (closure {elA t, g⁻¹ * elB s * g}) K C ∧ Nat.card C = p * q := by
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq
  have hFin : Finite (Aff F) :=
    Finite.of_injective (fun g : Aff F => (g.w, (g.A : Matrix (Fin 2) (Fin 2) F))) (by
      intro g h hgh
      have h1 := congrArg Prod.fst hgh
      have h2 := congrArg Prod.snd hgh
      ext1
      · exact h1
      · exact Units.ext h2)
  have ht1 : t ≠ 1 := by rintro rfl; rw [orderOf_one] at ht; exact hp.one_lt.ne ht
  have hs1 : s ≠ 1 := by rintro rfl; rw [orderOf_one] at hs; exact hq.one_lt.ne hs
  -- linear part of `b^g`
  have hbA : (g⁻¹ * elB s * g).A = diag (s, s) := by
    simp only [mul_A, inv_A, elB, incl_A]
    rw [mul_assoc, diag_scalar_comm, inv_mul_cancel_left]
  -- translation part of `b^g`
  set c : Fin 2 → F := ((g.A⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ g.w with hc
  have hc0 : c ≠ 0 := by
    intro h0
    apply hg
    rw [mem_stab]
    have : (g.A : Matrix (Fin 2) (Fin 2) F) *ᵥ c = g.w := by
      rw [hc, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
    rw [← this, h0, mulVec_zero]
  have hsc : ∀ v : Fin 2 → F, ((diag (s, s) : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ v
      = (s : F) • v := by
    intro v
    ext i
    fin_cases i <;> simp [diag_val, mulVec, dotProduct, Fin.sum_univ_two]
  have hbw : (g⁻¹ * elB s * g).w = ((s : F) - 1) • c := by
    simp only [mul_w, inv_w, mul_A, inv_A, elB, incl_A, incl_w, mulVec_zero, add_zero,
      Units.val_mul]
    rw [← mulVec_mulVec, hsc, mulVec_smul, ← hc, sub_smul, one_smul]
    abel
  have hbw0 : (g⁻¹ * elB s * g).w ≠ 0 := by
    rw [hbw]
    refine smul_ne_zero ?_ hc0
    rw [sub_ne_zero]
    exact fun h => hs1 (Units.ext h)
  have hdg : ∀ (u : Fˣ × Fˣ) (v : Fin 2 → F) (i : Fin 2),
      (((diag u : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ v) i
        = (if i = 0 then (u.1 : F) else (u.2 : F)) * v i := by
    intro u v i
    fin_cases i <;> simp [diag_val, mulVec, dotProduct, Fin.sum_univ_two]
  -- orders of the eigenvalues of `ab`
  have ho1 : orderOf (t * s) = p * q := by
    rw [(Commute.all t s).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ht, hs]; exact hcop),
      ht, hs]
  have ho2 : orderOf (t⁻¹ * s) = p * q := by
    rw [(Commute.all t⁻¹ s).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [orderOf_inv, ht, hs]; exact hcop), orderOf_inv, ht, hs]
  refine frobenius_pair (N := transl F) hcop hp.one_lt hq.one_lt
    (elA_pow_eq_one (by rw [← ht, pow_orderOf_eq_one])) ?_ ?_ ?_ ?_ ?_ ?_
  · have : g⁻¹ * elB s * g = g⁻¹ * elB s * g⁻¹⁻¹ := by rw [inv_inv]
    rw [this, conj_pow, elB_pow_eq_one (by rw [← hs, pow_orderOf_eq_one])]; group
  · intro k hk
    rw [mem_transl] at hk ⊢
    simp [hk]
  · intro k hk
    rw [mem_transl] at hk ⊢
    rw [mul_A, mul_A, hk, inv_A, mul_one, mul_inv_cancel]
  · rw [mem_transl]
    rw [mul_A, mul_A, mul_A, inv_A, inv_A, hbA, mul_assoc, ← diag_scalar_comm]
    group
  · intro h
    apply hbw0
    clear hbw hbA hbw0
    generalize g⁻¹ * elB s * g = β at h ⊢
    have h1 := congrArg w h
    rw [mul_w, mul_w] at h1
    simp only [elA, incl_w, incl_A, zero_add, mulVec_zero] at h1
    rw [add_zero] at h1
    have ht' : (t : F) ≠ 1 := fun h => ht1 (Units.ext h)
    have ht'' : ((t⁻¹ : Fˣ) : F) ≠ 1 := fun h => ht1 (inv_eq_one.1 (Units.ext h))
    ext i
    have h2 := congrFun h1 i
    rw [hdg] at h2
    have h3 : ((if i = 0 then (t : F) else ((t⁻¹ : Fˣ) : F)) - 1)
        * β.w i = 0 := by
      rw [sub_mul, one_mul, sub_eq_zero]; exact h2
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exfalso
      split_ifs at h4
      · exact ht' (sub_eq_zero.1 h4)
      · exact ht'' (sub_eq_zero.1 h4)
    · exact h4
  · intro n hn k hk hcom
    rw [mem_transl] at hk
    have hlin : ((elA t * (g⁻¹ * elB s * g)) ^ n).A = diag ((t * s) ^ n, (t⁻¹ * s) ^ n) := by
      rw [← lin_apply, map_zpow, lin_apply, mul_A, hbA, elA, incl_A, ← map_mul, ← map_zpow]
      rfl
    have h1 := congrArg w hcom
    rw [mul_w, mul_w, hlin, hk, Units.val_one, one_mulVec, add_comm k.w] at h1
    have h1 := add_left_cancel h1
    ext1
    · ext i
      have h2 := congrFun h1 i
      rw [hdg] at h2
      have h3 : ((if i = 0 then (((t * s) ^ n : Fˣ) : F) else (((t⁻¹ * s) ^ n : Fˣ) : F)) - 1)
          * k.w i = 0 := by
        rw [sub_mul, h2]; ring
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exfalso
        apply hn
        split_ifs at h4
        · rw [← ho1]
          exact orderOf_dvd_iff_zpow_eq_one.2 (Units.ext (sub_eq_zero.1 h4))
        · rw [← ho2]
          exact orderOf_dvd_iff_zpow_eq_one.2 (Units.ext (sub_eq_zero.1 h4))
      · exact h4
    · rw [hk]; rfl

theorem elA_zpow (t : Fˣ) (j : ℤ) : elA t ^ j = incl (diag (t ^ j, (t ^ j)⁻¹)) := by
  rw [elA, ← map_zpow, ← map_zpow, ← _root_.inv_zpow]
  rfl

theorem sq_ne_one {t : Fˣ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ht : orderOf t = p) {j : ℤ}
    (h : elA t ^ j ≠ 1) : ((t ^ j : Fˣ) : F) ≠ (((t ^ j)⁻¹ : Fˣ) : F) := by
  intro h1
  have h2 : t ^ j = (t ^ j)⁻¹ := Units.ext h1
  have h3 : t ^ (2 * j) = 1 := by
    rw [two_mul, _root_.zpow_add]; nth_rw 2 [h2]; rw [mul_inv_cancel]
  rw [← orderOf_dvd_iff_zpow_eq_one, ht] at h3
  have h4 : (p : ℤ) ∣ j := by
    rcases (Nat.prime_iff_prime_int.1 hp).dvd_or_dvd h3 with h5 | h5
    · exfalso
      have h6 : p ∣ 2 := by exact_mod_cast h5
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h6)
    · exact h5
  apply h
  rw [← ht, orderOf_dvd_iff_zpow_eq_one] at h4
  rw [elA_zpow, h4, inv_one, ← Prod.one_eq_mk, map_one, map_one]

/-- Both unipotent groups are kernels of Frobenius groups with complement `⟨a⟩`. -/
theorem upper_mem [Finite F] {t : Fˣ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ht : orderOf t = p)
    (x : F) : incl (upper (Multiplicative.ofAdd x)) ∈ kernelUnion (elA t) := by
  have ht1 : t ≠ 1 := by rintro rfl; rw [orderOf_one] at ht; exact hp.one_lt.ne ht
  let K : Subgroup (Aff F) := (incl.comp upper).range
  have : Finite (Multiplicative F) := ‹Finite F›
  have : Finite K := Set.finite_range (incl.comp upper)
  refine ⟨_, K, isFrobenius_of_free ?_ ?_ ?_ ?_, ⟨_, rfl⟩⟩
  · intro h
    have h1 : incl (upper (Multiplicative.ofAdd (1 : F))) ∈ K := ⟨_, rfl⟩
    rw [h, mem_bot] at h1
    have := congrArg (fun g : Aff F => (g.A : Matrix (Fin 2) (Fin 2) F) 0 1) h1
    simp [upper_val] at this
  · intro h
    exact elA_ne_one ht1 (zpowers_eq_bot.1 h)
  · rintro c hc k ⟨y, rfl⟩
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.1 hc
    refine ⟨Multiplicative.ofAdd (((t ^ j : Fˣ) : F) * ((t ^ j : Fˣ) : F) * y.toAdd), ?_⟩
    rw [elA_zpow]
    simp only [MonoidHom.comp_apply, ← map_mul, ← map_inv]
    congr 1
    generalize t ^ j = v
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [upper_val, diag_val, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · rintro c hc hc1 k ⟨y, rfl⟩ hck
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.1 hc
    have hne := sq_ne_one hp hp2 ht hc1
    rw [elA_zpow] at hck
    have h1 := congrArg (fun g : Aff F => (g.A : Matrix (Fin 2) (Fin 2) F) 0 1) hck
    simp only [MonoidHom.comp_apply, mul_A, incl_A, Units.val_mul, upper_val, diag_val,
      Matrix.mul_apply, Fin.sum_univ_two] at h1
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, add_zero, mul_zero, zero_add, mul_one] at h1
    have h2 : (((t ^ j : Fˣ) : F) - (((t ^ j)⁻¹ : Fˣ) : F)) * y.toAdd = 0 := by
      rw [sub_mul, h1]; ring
    have h3 : y.toAdd = 0 := (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hne)
    have h4 : y = 1 := h3
    rw [h4, map_one]

theorem lower_mem [Finite F] {t : Fˣ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ht : orderOf t = p)
    (x : F) : incl (lower (Multiplicative.ofAdd x)) ∈ kernelUnion (elA t) := by
  have ht1 : t ≠ 1 := by rintro rfl; rw [orderOf_one] at ht; exact hp.one_lt.ne ht
  let K : Subgroup (Aff F) := (incl.comp lower).range
  have : Finite (Multiplicative F) := ‹Finite F›
  have : Finite K := Set.finite_range (incl.comp lower)
  refine ⟨_, K, isFrobenius_of_free ?_ ?_ ?_ ?_, ⟨_, rfl⟩⟩
  · intro h
    have h1 : incl (lower (Multiplicative.ofAdd (1 : F))) ∈ K := ⟨_, rfl⟩
    rw [h, mem_bot] at h1
    have := congrArg (fun g : Aff F => (g.A : Matrix (Fin 2) (Fin 2) F) 1 0) h1
    simp [lower_val] at this
  · intro h
    exact elA_ne_one ht1 (zpowers_eq_bot.1 h)
  · rintro c hc k ⟨y, rfl⟩
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.1 hc
    refine ⟨Multiplicative.ofAdd ((((t ^ j)⁻¹ : Fˣ) : F) * (((t ^ j)⁻¹ : Fˣ) : F) * y.toAdd), ?_⟩
    rw [elA_zpow]
    simp only [MonoidHom.comp_apply, ← map_mul, ← map_inv]
    congr 1
    generalize t ^ j = v
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [lower_val, diag_val, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · rintro c hc hc1 k ⟨y, rfl⟩ hck
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.1 hc
    have hne := sq_ne_one hp hp2 ht hc1
    rw [elA_zpow] at hck
    have h1 := congrArg (fun g : Aff F => (g.A : Matrix (Fin 2) (Fin 2) F) 1 0) hck
    simp only [MonoidHom.comp_apply, mul_A, incl_A, Units.val_mul, lower_val, diag_val,
      Matrix.mul_apply, Fin.sum_univ_two] at h1
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, add_zero, mul_zero, zero_add, mul_one] at h1
    have h2 : (((t ^ j : Fˣ) : F) - (((t ^ j)⁻¹ : Fˣ) : F)) * y.toAdd = 0 := by
      rw [sub_mul, h1]; ring
    have h3 : y.toAdd = 0 := (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hne)
    have h4 : y = 1 := h3
    rw [h4, map_one]

/-- `a` lies in the subgroup generated by the two unipotent groups. -/
theorem elA_eq (t : Fˣ) : elA t =
    incl (upper (Multiplicative.ofAdd (t : F))) *
      incl (lower (Multiplicative.ofAdd (-((t⁻¹ : Fˣ) : F)))) *
      incl (upper (Multiplicative.ofAdd (t : F))) * incl (upper (Multiplicative.ofAdd (-1 : F))) *
      incl (lower (Multiplicative.ofAdd (1 : F))) * incl (upper (Multiplicative.ofAdd (-1 : F))) := by
  simp only [elA, ← map_mul incl]
  congr 1
  apply Units.ext
  have h : (t : F) * ((t⁻¹ : Fˣ) : F) = 1 := Units.mul_inv t
  simp only [Units.val_mul, upper_val, lower_val, diag_val, toAdd_ofAdd, Matrix.mul_fin_two]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem elA_mem_closure [Finite F] {t : Fˣ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ht : orderOf t = p) : elA t ∈ closure (kernelUnion (elA t)) := by
  have hu := fun x : F => subset_closure (upper_mem hp hp2 ht x)
  have hl := fun x : F => subset_closure (lower_mem hp hp2 ht x)
  have h := elA_eq t
  exact (congrArg (· ∈ closure (kernelUnion (elA t))) h).mpr
    (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (hu _) (hl _)) (hu _)) (hu _)) (hl _)) (hu _))

end Aff

/-- The hypotheses and the failure of the conclusion for `G = F² ⋊ GL(2, F)`, `F = ℤ/r`, as soon
as `F` has units `t`, `s` of orders `p`, `q`. -/
theorem counterexample_aff {p q r : ℕ} [Fact r.Prime] (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp2 : p ≠ 2) {t s : (ZMod r)ˣ} (ht : orderOf t = p) (hs : orderOf s = q) :
    Finite (Aff (ZMod r)) ∧ Hypotheses (Aff.stab (ZMod r)) (Aff.elA t) (Aff.elB s) p q ∧
      Aff.elA t ∈ closure (kernelUnion (Aff.elA t)) := by
  have ht1 : t ≠ 1 := by rintro rfl; rw [orderOf_one] at ht; exact hp.one_lt.ne ht
  have hs1 : s ≠ 1 := by rintro rfl; rw [orderOf_one] at hs; exact hq.one_lt.ne hs
  have hFin : Finite (Aff (ZMod r)) :=
    Finite.of_injective
      (fun g : Aff (ZMod r) => (g.w, (g.A : Matrix (Fin 2) (Fin 2) (ZMod r)))) (by
      intro g h hgh
      have h1 := congrArg Prod.fst hgh
      have h2 := congrArg Prod.snd hgh
      ext1
      · exact h1
      · exact Units.ext h2)
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  refine ⟨hFin, ⟨?_, ⟨_, rfl⟩, ⟨_, rfl⟩, hp, hq, hpq, ?_, ?_, ?_⟩, Aff.elA_mem_closure hp hp2 ht⟩
  · intro h
    have h1 : (⟨fun _ => 1, 1⟩ : Aff (ZMod r)) ∈ Aff.stab (ZMod r) := by rw [h]; trivial
    rw [Aff.mem_stab] at h1
    exact one_ne_zero (congrFun h1 0)
  · exact orderOf_eq_prime (Aff.elA_pow_eq_one (by rw [← ht, pow_orderOf_eq_one]))
      (Aff.elA_ne_one ht1)
  · exact orderOf_eq_prime (Aff.elB_pow_eq_one (by rw [← hs, pow_orderOf_eq_one]))
      (Aff.elB_ne_one hs1)
  · intro g hg
    exact Aff.frobenius_of_not_mem hp hq hpq ht hs hg

/-- **Counterexample for all primes `p ≠ q`, `p` odd.**  A finite group satisfying the hypotheses
of Problem 14.103 in which the kernels of the Frobenius subgroups with complement `⟨a⟩` generate a
subgroup containing `a`. -/
theorem counterexample_odd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hp2 : p ≠ 2) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (H : Subgroup G) (a b : G),
      Hypotheses H a b p q ∧ a ∈ closure (kernelUnion a) := by
  obtain ⟨r, hr, -, ⟨t, ht⟩, s, hs⟩ := exists_prime_units hp hq
  obtain ⟨h1, h2⟩ := counterexample_aff hp hq hpq hp2 ht hs
  exact ⟨_, _, h1, _, _, _, h2⟩

/-- The unit `2 ∈ (ℤ/7)ˣ`, of order `3`. -/
def unitTwo : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩

theorem orderOf_unitTwo : orderOf unitTwo = 3 := by
  have h1 : unitTwo ^ 3 = 1 := by decide
  have h2 : unitTwo ≠ 1 := by decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact orderOf_eq_prime h1 h2

theorem orderOf_neg_one_seven : orderOf (-1 : (ZMod 7)ˣ) = 2 := by
  have h1 : (-1 : (ZMod 7)ˣ) ^ 2 = 1 := by decide
  have h2 : (-1 : (ZMod 7)ˣ) ≠ 1 := by decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime h1 h2

/-- The member `p = 3`, `q = 2`, `r = 7` of the family: `G = 7² ⋊ GL(2, 7)`, `H = GL(2, 7)`,
`a = diag(2, 4)`, `b = -1`. -/
theorem counterexample_seven :
    Finite (Aff (ZMod 7)) ∧ Hypotheses (Aff.stab (ZMod 7)) (Aff.elA unitTwo) (Aff.elB (-1)) 3 2 ∧
      Aff.elA unitTwo ∈ closure (kernelUnion (Aff.elA unitTwo)) :=
  counterexample_aff Nat.prime_three Nat.prime_two (by norm_num) (by norm_num) orderOf_unitTwo
    orderOf_neg_one_seven

end Kourovka14103
