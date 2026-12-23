module

public import Kourovka1994.Defs

@[expose] public section

/-!
# Ranks 0 and 1, and the easy direction in every rank
-/

namespace Kourovka1994

universe u

/-- Automorphic elements have the same distribution (every rank). -/
theorem sameDistribution_of_automorphic {n : ℕ} {w₁ w₂ : FreeMetabelianGroup n}
    (φ : FreeMetabelianGroup n ≃* FreeMetabelianGroup n) (h : φ w₁ = w₂) :
    SameDistribution.{u} w₁ w₂ := by
  intro G _ _ hG g
  let T : (FreeMetabelianGroup n ≃* FreeMetabelianGroup n) → (Fin n → G) → (Fin n → G) :=
    fun ψ a i => eval hG a (ψ (gen i))
  have hT : ∀ ψ a w, eval hG (T ψ a) w = eval hG a (ψ w) := by
    intro ψ a w
    have : eval hG (T ψ a) = (eval hG a).comp ψ.toMonoidHom := by
      apply hom_ext; intro i; simp [T]
    rw [this]; rfl
  have hTT : ∀ ψ a, T ψ.symm (T ψ a) = a := by
    intro ψ a
    funext i
    change eval hG (T ψ a) (ψ.symm (gen i)) = a i
    rw [hT]; simp
  let e : (Fin n → G) ≃ (Fin n → G) :=
    ⟨T φ, T φ.symm, hTT φ, fun a => by simpa using hTT φ.symm a⟩
  refine (Nat.card_congr (e.subtypeEquiv ?_)).symm
  intro a
  change eval hG a w₂ = g ↔ eval hG (T φ a) w₁ = g
  rw [hT, h]

theorem commGroup_isMetabelian (G : Type*) [CommGroup G] : IsMetabelian G := by
  rw [IsMetabelian, Subgroup.derivedSeries_succ, eq_bot_iff, Subgroup.commutator_le]
  intro x _ y _
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm, mul_comm]

/-- Every element of the free metabelian group of rank one is a power of the basis element. -/
theorem rank_one_zpow (w : FreeMetabelianGroup 1) : ∃ k : ℤ, w = gen 0 ^ k := by
  induction w using QuotientGroup.induction_on with
  | H w =>
    induction w using FreeGroup.induction_on with
    | one => exact ⟨0, by rw [zpow_zero]; rfl⟩
    | of i => exact ⟨1, by rw [zpow_one, Subsingleton.elim i 0]; rfl⟩
    | inv_of i _ => exact ⟨-1, by rw [zpow_neg_one, Subsingleton.elim i 0]; rfl⟩
    | mul x y hx hy =>
      obtain ⟨k, hk⟩ := hx
      obtain ⟨l, hl⟩ := hy
      exact ⟨k + l, by rw [QuotientGroup.mk_mul, hk, hl, zpow_add]⟩

/-- In rank one the exponents are detected, up to sign, by the finite cyclic groups. -/
theorem dvd_of_same {k l : ℤ}
    (h : SameDistribution.{u} (gen 0 ^ k : FreeMetabelianGroup 1) (gen 0 ^ l)) (N : ℕ)
    (hN : 0 < N) (hk : (N : ℤ) ∣ k) : (N : ℤ) ∣ l := by
  have : NeZero N := ⟨hN.ne'⟩
  let G := ULift.{u} (Multiplicative (ZMod N))
  have hG : IsMetabelian G := commGroup_isMetabelian G
  have key : ∀ (m : ℤ) (a : Fin 1 → G), eval hG a (gen 0 ^ m) = 1 ↔
      (m : ZMod N) * Multiplicative.toAdd (a 0).down = 0 := by
    intro m a
    rw [map_zpow, eval_gen, ← zsmul_eq_mul, ← toAdd_zpow]
    constructor
    · intro h1
      exact congrArg (fun x : G => Multiplicative.toAdd x.down) h1
    · intro h1
      apply ULift.ext
      exact Multiplicative.toAdd.injective h1
  have h1 := h G hG 1
  have hall : numSolutions hG (gen 0 ^ k : FreeMetabelianGroup 1) 1 = Nat.card (Fin 1 → G) := by
    refine Nat.card_congr (Equiv.subtypeUnivEquiv ?_)
    intro a
    rw [key, (ZMod.intCast_zmod_eq_zero_iff_dvd k N).2 hk, zero_mul]
  rw [hall] at h1
  have h2 : Function.Surjective
      (Subtype.val : {a : Fin 1 → G // eval hG a (gen 0 ^ l : FreeMetabelianGroup 1) = 1} → (Fin 1 → G)) :=
    ((Nat.bijective_iff_injective_and_card _).2 ⟨Subtype.val_injective, h1.symm⟩).2
  obtain ⟨⟨a, ha⟩, ha'⟩ := h2 (fun _ => ⟨Multiplicative.ofAdd 1⟩)
  subst ha'
  rw [key] at ha
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa using ha

theorem natAbs_eq_of_same {k l : ℤ}
    (h : SameDistribution.{u} (gen 0 ^ k : FreeMetabelianGroup 1) (gen 0 ^ l)) :
    k.natAbs = l.natAbs := by
  have h' : SameDistribution.{u} (gen 0 ^ l : FreeMetabelianGroup 1) (gen 0 ^ k) :=
    fun G _ _ hG g => (h G hG g).symm
  have aux : ∀ {k l : ℤ}, SameDistribution.{u} (gen 0 ^ k : FreeMetabelianGroup 1) (gen 0 ^ l) →
      k.natAbs ∣ l.natAbs := by
    intro k l h
    rcases Nat.eq_zero_or_pos k.natAbs with h0 | h0
    · have h1 := dvd_of_same h (l.natAbs + 1) (Nat.succ_pos _)
        (by rw [Int.natAbs_eq_zero.1 h0]; exact dvd_zero _)
      have h2 : l.natAbs + 1 ∣ l.natAbs := Int.natCast_dvd.1 h1
      have h3 := Nat.eq_zero_of_dvd_of_lt h2 (Nat.lt_succ_self _)
      rw [h3]; exact dvd_zero _
    · have h1 := dvd_of_same h k.natAbs h0 (Int.natAbs_dvd.2 dvd_rfl)
      exact Int.natCast_dvd.1 h1
  exact Nat.dvd_antisymm (aux h) (aux h')

theorem rank_one_comm (x y : FreeMetabelianGroup 1) : x * y = y * x := by
  obtain ⟨k, rfl⟩ := rank_one_zpow x
  obtain ⟨l, rfl⟩ := rank_one_zpow y
  rw [← zpow_add, ← zpow_add, add_comm]

theorem automorphic_of_same_rank_one {w₁ w₂ : FreeMetabelianGroup 1}
    (h : SameDistribution.{u} w₁ w₂) :
    ∃ φ : FreeMetabelianGroup 1 ≃* FreeMetabelianGroup 1, φ w₁ = w₂ := by
  obtain ⟨k, rfl⟩ := rank_one_zpow w₁
  obtain ⟨l, rfl⟩ := rank_one_zpow w₂
  rcases Int.natAbs_eq_natAbs_iff.1 (natAbs_eq_of_same h) with rfl | rfl
  · exact ⟨MulEquiv.refl _, rfl⟩
  · let _ : CommGroup (FreeMetabelianGroup 1) :=
      { (inferInstance : Group (FreeMetabelianGroup 1)) with mul_comm := rank_one_comm }
    exact ⟨MulEquiv.inv _, by simp⟩

theorem rank_zero_subsingleton : Subsingleton (FreeMetabelianGroup 0) :=
  ⟨fun x y => by
    have h : ∀ w : FreeMetabelianGroup 0, w = 1 := by
      intro w
      induction w using QuotientGroup.induction_on with
      | H w => rw [Subsingleton.elim w 1]; rfl
    rw [h x, h y]⟩

end Kourovka1994
