module

public import K1920.Frames

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Finset

namespace K1920

variable {V Z : Type} [AddCommGroup V] [Module F V] [AddCommGroup Z] [Module F Z]
variable (β : V →ₗ[F] V →ₗ[F] Z)
variable {k : ℕ}

/-- `C` carries squares and commutators of `w` to those of `a`. -/
def Mon (C : Z →ₗ[F] Z) (w a : Fin k → V) : Prop :=
  (∀ i, β (a i) (a i) = C (β (w i) (w i))) ∧
    ∀ i j, i < j → β (a i) (a j) + β (a j) (a i) = C (β (w i) (w j) + β (w j) (w i))

theorem mon_iff (C : Z →ₗ[F] Z) (w a : Fin k → V) :
    Mon β C w a ↔ ∀ M, IsSym M → theta β a M = C (theta β w M) := by
  constructor
  · rintro ⟨h1, h2⟩ M hM
    let P : AddSubgroup (Fin k → Fin k → F) :=
      (LinearMap.ker (theta β a + C.comp (theta β w))).toAddSubgroup
    have hP : M ∈ P := by
      refine sym_induction P (fun i j => ?_) M hM
      change (theta β a + C.comp (theta β w)) (symM i j) = 0
      rw [LinearMap.add_apply, LinearMap.comp_apply]
      rcases lt_trichotomy i j with h | h | h
      · rw [theta_symM_ne _ _ h.ne, theta_symM_ne _ _ h.ne, h2 i j h]; exact add_self' _
      · subst h
        rw [theta_symM_self, theta_symM_self, h1]; exact add_self' _
      · rw [theta_symM_ne _ _ h.ne', theta_symM_ne _ _ h.ne', add_comm (β (a i) (a j)),
          add_comm (β (w i) (w j)), h2 j i h]; exact add_self' _
    exact eq_of_add hP
  · intro h
    constructor
    · intro i
      have := h _ (symM_isSym i i)
      rwa [theta_symM_self, theta_symM_self] at this
    · intro i j hij
      have := h _ (symM_isSym i j)
      rwa [theta_symM_ne _ _ hij.ne, theta_symM_ne _ _ hij.ne] at this

theorem leK_iff (w a : Fin k → V) : LeK β w a ↔ ∃ C, Mon β C w a := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := (thS β w).rangeRestrict.exists_rightInverse_of_surjective
      (LinearMap.range_rangeRestrict _)
    obtain ⟨C, hC⟩ := LinearMap.exists_extend ((thS β a).comp s)
    refine ⟨C, (mon_iff β C w a).mpr fun M hM => ?_⟩
    let M' : symSub (Fin k) := ⟨M, hM⟩
    let y := (thS β w).rangeRestrict M'
    have h1 : C (theta β w M) = thS β a (s y) := LinearMap.congr_fun hC y
    have h2 : thS β w (s y) = thS β w M' := congrArg Subtype.val (LinearMap.congr_fun hs y)
    have h3 : thS β w (M' - s y) = 0 := by rw [map_sub, h2, sub_self]
    have h4 : thS β a (M' - s y) = 0 := h _ (M' - s y).2 h3
    rw [map_sub, sub_eq_zero] at h4
    rw [h1, ← h4]; rfl
  · rintro ⟨C, hC⟩ M hM h
    rw [(mon_iff β C w a).mp hC M hM, h, map_zero]

theorem sameK_iff (w a : Fin k → V) (C : Z →ₗ[F] Z) (hC : Mon β C w a) :
    SameK β w a ↔ ∀ z ∈ Th β w, C z = 0 → z = 0 := by
  have h1 := (mon_iff β C w a).mp hC
  constructor
  · intro h z hz h0
    obtain ⟨M, hM, rfl⟩ := (mem_Th β).mp hz
    rw [← h1 M hM] at h0
    exact (h M hM).mpr h0
  · intro h M hM
    rw [h1 M hM]
    constructor
    · intro h; rw [h, map_zero]
    · exact h _ ((mem_Th β).mpr ⟨M, hM, rfl⟩)

theorem SameK.leK {w a : Fin k → V} (h : SameK β w a) : LeK β w a := fun M hM => (h M hM).mp

variable [Fintype V] [Finite Z]

noncomputable def ann (w : Fin k → V) : ℕ := Nat.card {C : Z →ₗ[F] Z // ∀ z ∈ Th β w, C z = 0}

instance : Finite (Z →ₗ[F] Z) := Finite.of_injective (fun f => (f : Z → Z)) DFunLike.coe_injective

theorem card_mon (w a : Fin k → V) (h : LeK β w a) :
    Nat.card {C : Z →ₗ[F] Z // Mon β C w a} = ann β w := by
  obtain ⟨C0, h0⟩ := (leK_iff β w a).mp h
  rw [mon_iff] at h0
  apply Nat.card_congr
  exact
    { toFun := fun C => ⟨C.1 + C0, by
        intro z hz
        obtain ⟨M, hM, rfl⟩ := (mem_Th β).mp hz
        rw [LinearMap.add_apply, ← h0 M hM, ← (mon_iff β _ _ _).mp C.2 M hM]
        exact add_self' _⟩
      invFun := fun C => ⟨C.1 + C0, by
        rw [mon_iff]
        intro M hM
        rw [LinearMap.add_apply, C.2 _ ((mem_Th β).mpr ⟨M, hM, rfl⟩), zero_add, h0 M hM]⟩
      left_inv := by
        intro C; apply Subtype.ext
        change C.1 + C0 + C0 = C.1
        ext z
        simp only [LinearMap.add_apply]
        rw [add_assoc, add_self', add_zero]
      right_inv := by
        intro C; apply Subtype.ext
        change C.1 + C0 + C0 = C.1
        ext z
        simp only [LinearMap.add_apply]
        rw [add_assoc, add_self', add_zero] }

open Classical in
/-- Double count of pairs `(C, a)`. -/
theorem pairs (w : Fin k → V) (r : V) (Q : (Z →ₗ[F] Z) → Prop) (R : (Fin k → V) → Prop)
    [Fintype (Z →ₗ[F] Z)]
    (hR : ∀ a, R a → LeK β w a) (hQ : ∀ C a, Mon β C w a → (Q C ↔ R a)) :
    ∑ C with Q C, Nat.card {a // Mon β C w a ∧ Perp β r a} =
      ann β w * Nat.card {a // R a ∧ Perp β r a} := by
  have h1 : ∀ C : Z →ₗ[F] Z, Nat.card {a // Mon β C w a ∧ Perp β r a} =
      ∑ a : Fin k → V, if Mon β C w a ∧ Perp β r a then 1 else 0 := by
    intro C
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
  have h2 : ∀ a, R a → ∑ C : Z →ₗ[F] Z, (if Mon β C w a then 1 else 0) = ann β w := by
    intro a ha
    rw [← card_mon β w a (hR a ha), Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
  simp only [h1]
  rw [sum_filter, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, mul_sum]
  have h3 : ∀ C : Z →ₗ[F] Z, (if Q C then
      ∑ a : Fin k → V, (if Mon β C w a ∧ Perp β r a then 1 else 0) else 0) =
      ∑ a : Fin k → V, if (R a ∧ Perp β r a) ∧ Mon β C w a then 1 else 0 := by
    intro C
    by_cases hC : Q C
    · rw [if_pos hC]
      apply sum_congr rfl
      intro a _
      congr 1
      apply propext
      constructor
      · rintro ⟨h, h'⟩; exact ⟨⟨(hQ C a h).mp hC, h'⟩, h⟩
      · rintro ⟨⟨_, h'⟩, h⟩; exact ⟨h, h'⟩
    · rw [if_neg hC]
      symm
      apply sum_eq_zero
      intro a _
      rw [if_neg]
      rintro ⟨⟨h, _⟩, h'⟩
      exact hC ((hQ C a h').mpr h)
  rw [sum_congr rfl fun C _ => h3 C, sum_comm]
  apply sum_congr rfl
  intro a _
  by_cases ha : R a ∧ Perp β r a
  · rw [if_pos ha, mul_one, ← h2 a ha.1]
    apply sum_congr rfl
    intro C _
    simp [ha]
  · simp [ha]

open Classical in
theorem pairs_same (w : Fin k → V) (r : V) [Fintype (Z →ₗ[F] Z)] :
    ∑ C : Z →ₗ[F] Z with (∀ z ∈ Th β w, C z = 0 → z = 0),
      Nat.card {a // Mon β C w a ∧ Perp β r a} = ann β w * nSame β w r :=
  pairs β w r _ (SameK β w) (fun _ h => h.leK) fun C a h => (sameK_iff β w a C h).symm

open Classical in
theorem pairs_le (w : Fin k → V) (r : V) [Fintype (Z →ₗ[F] Z)] :
    ∑ C : Z →ₗ[F] Z, Nat.card {a // Mon β C w a ∧ Perp β r a} = ann β w * nLe β w r := by
  have := pairs β w r (fun _ => True) (LeK β w) (fun _ h => h)
    fun C a h => ⟨fun _ => (leK_iff β w a).mpr ⟨C, h⟩, fun _ => trivial⟩
  unfold nLe
  rw [← this]
  apply sum_congr _ fun _ _ => rfl
  ext C; simp

/-! ### Adding a direct factor of order two to the centre -/

/-- The same map with values in `Z × F₂`. -/
def lift2 : V →ₗ[F] V →ₗ[F] (Z × F) := β.compr₂ (LinearMap.inl F Z F)

theorem lift2_apply (v w : V) : lift2 β v w = (β v w, 0) := rfl

theorem theta_lift2 (a : Fin k → V) (M : Fin k → Fin k → F) :
    theta (lift2 β) a M = (theta β a M, 0) := by
  simp only [theta_apply, lift2_apply]
  have : ∀ z : Z, ((z, 0) : Z × F) = LinearMap.inl F Z F z := fun z => rfl
  simp only [this, ← map_smul, ← map_sum]

theorem lift2_sum_zero (u v : V) : lift2 β u v + lift2 β v u = 0 ↔ β u v + β v u = 0 := by
  simp [lift2_apply, Prod.ext_iff]

theorem sameK_lift2 (w a : Fin k → V) : SameK (lift2 β) w a ↔ SameK β w a := by
  simp [SameK, theta_lift2, Prod.ext_iff]

theorem leK_lift2 (w a : Fin k → V) : LeK (lift2 β) w a ↔ LeK β w a := by
  simp [LeK, theta_lift2, Prod.ext_iff]

theorem perp_lift2 (r : V) (a : Fin k → V) : Perp (lift2 β) r a ↔ Perp β r a := by
  simp only [Perp, lift2_sum_zero]

theorem noRad_lift2 (w : Fin k → V) : NoRad (lift2 β) w ↔ NoRad β w := by
  have h : ∀ u : V, lift2 β u u = 0 ↔ β u u = 0 := fun u => by simp [lift2_apply, Prod.ext_iff]
  simp only [NoRad, lift2_sum_zero, h]

theorem nSame_lift2 (w : Fin k → V) (r : V) : nSame (lift2 β) w r = nSame β w r := by
  simp only [nSame, sameK_lift2, perp_lift2]

theorem nLe_lift2 (w : Fin k → V) (r : V) : nLe (lift2 β) w r = nLe β w r := by
  simp only [nLe, leK_lift2, perp_lift2]

theorem finrank_lift2 (w : Fin k → V) :
    Module.finrank F (Th (lift2 β) w) = Module.finrank F (Th β w) := by
  have : Th (lift2 β) w = (Th β w).map (LinearMap.inl F Z F) := by
    ext z
    rw [mem_Th]
    constructor
    · rintro ⟨M, hM, rfl⟩
      exact ⟨_, (mem_Th β).mpr ⟨M, hM, rfl⟩, (theta_lift2 β w M).symm⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨M, hM, rfl⟩ := (mem_Th β).mp hz
      exact ⟨M, hM, theta_lift2 β w M⟩
  rw [this]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
    LinearMap.inl_injective (Th β w))).symm

end K1920
