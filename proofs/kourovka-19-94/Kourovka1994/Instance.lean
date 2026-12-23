module

public import Kourovka1994.Action

@[expose] public section

/-!
# Every metabelian group carries the action data; equality of the two distributions
-/

namespace Kourovka1994

open scoped commutatorElement

universe u

section Data

variable {G : Type*} [Group G]

/-- The derived subgroup. -/
abbrev Der (G : Type*) [Group G] : Subgroup G := Subgroup.derivedSeries G 1

theorem der_comm (hG : IsMetabelian G) (a b : Der G) : a * b = b * a := by
  have h : ⁅(a : G), (b : G)⁆ ∈ Subgroup.derivedSeries G 2 := by
    rw [Subgroup.derivedSeries_succ]
    exact Subgroup.commutator_mem_commutator a.2 b.2
  rw [hG, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h
  exact Subtype.ext h

/-- The derived subgroup of a metabelian group, as a commutative group. -/
abbrev derCommGroup (hG : IsMetabelian G) : CommGroup (Der G) :=
  { (inferInstance : Group (Der G)) with mul_comm := der_comm hG }

theorem comm_mem_der (g h : G) : g⁻¹ * h⁻¹ * g * h ∈ Der G := by
  have h1 : ⁅g⁻¹, h⁻¹⁆ ∈ Subgroup.derivedSeries G 1 := by
    rw [Subgroup.derivedSeries_one]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  simpa [commutatorElement_def] using h1

/-- Conjugation `b ↦ g⁻¹ b g` on the derived subgroup. -/
def conjDer (g : G) : Der G →* Der G where
  toFun b := ⟨g⁻¹ * b * g, by
    have := (Subgroup.derivedSeries_normal G 1).conj_mem b b.2 g⁻¹
    simpa using this⟩
  map_one' := by ext; simp
  map_mul' a b := by
    apply Subtype.ext
    change g⁻¹ * ((a : G) * b) * g = g⁻¹ * a * g * (g⁻¹ * b * g)
    group

theorem conjDer_comm (hG : IsMetabelian G) (g h : G) (b : Der G) :
    conjDer g (conjDer h b) = conjDer h (conjDer g b) := by
  have h1 := congrArg Subtype.val (der_comm hG b ⟨_, comm_mem_der h⁻¹ g⁻¹⟩)
  simp only [Subgroup.coe_mul, inv_inv] at h1
  apply Subtype.ext
  change g⁻¹ * (h⁻¹ * b * h) * g = h⁻¹ * (g⁻¹ * b * g) * h
  have h2 : (b : G) * (h * g * h⁻¹ * g⁻¹) = h * g * h⁻¹ * g⁻¹ * b := h1
  calc g⁻¹ * (h⁻¹ * b * h) * g
      = g⁻¹ * h⁻¹ * (b * (h * g * h⁻¹ * g⁻¹)) * g * h := by group
    _ = h⁻¹ * (g⁻¹ * b * g) * h := by rw [h2]; group

end Data

/-- The two words have the same number of solutions, as a statement about two injective
substitutions of pairs. -/
theorem exists_pair_maps {G : Type*} [Group G] [Finite G] (hG : IsMetabelian G) :
    ∃ Φ Ψ : G × G → G × G, Function.Injective Φ ∧ Function.Injective Ψ ∧
      ∀ p, word 1 (Φ p).1 (Φ p).2 = word 2 (Ψ p).1 (Ψ p).2 := by
  let _ : CommGroup (Der G) := derCommGroup hG
  let E := AddMonoid.End (Additive (Der G))
  let r : G → E := fun g => MonoidHom.toAdditive (conjDer g)
  have hr : ∀ g b, r g (Additive.ofMul b) = Additive.ofMul (conjDer g b) := fun _ _ => rfl
  have hcomm : (Set.range r).Pairwise Commute := by
    rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩ -
    apply AddMonoidHom.ext
    intro b
    exact congrArg Additive.ofMul (conjDer_comm hG g h b.toMul)
  have := Subring.isMulCommutative_closure hcomm
  let S := Subring.closure (Set.range r)
  let _ : CommRing S := { (inferInstance : Ring S) with mul_comm := mul_comm' }
  let ρ : G →* S :=
    { toFun := fun g => ⟨r g, Subring.subset_closure ⟨g, rfl⟩⟩
      map_one' := by
        apply Subtype.ext
        apply AddMonoidHom.ext
        intro b
        change Additive.ofMul (conjDer 1 b.toMul) = b
        apply Additive.toMul.injective
        apply Subtype.ext
        change (1 : G)⁻¹ * (b.toMul : G) * 1 = (b.toMul : G)
        group
      map_mul' := by
        intro g h
        apply Subtype.ext
        apply AddMonoidHom.ext
        intro b
        change Additive.ofMul (conjDer (g * h) b.toMul)
          = Additive.ofMul (conjDer g (conjDer h b.toMul))
        rw [conjDer_comm hG]
        apply Additive.toMul.injective
        apply Subtype.ext
        change (g * h)⁻¹ * (b.toMul : G) * (g * h) = h⁻¹ * (g⁻¹ * (b.toMul : G) * g) * h
        group }
  let d : ActionData G S (Additive (Der G)) :=
    { ι := (Der G).subtype.comp (MulEquiv.toMonoidHom (MulEquiv.refl _))
      inj := Subtype.val_injective
      ρ := ρ
      conj := fun g b => rfl
      triv := by
        intro b
        apply Subtype.ext
        apply AddMonoidHom.ext
        intro c
        change Additive.ofMul (conjDer (b.toMul : G) c.toMul) = c
        apply Additive.toMul.injective
        have := congrArg Subtype.val (der_comm hG c.toMul b.toMul)
        simp only [Subgroup.coe_mul] at this
        apply Subtype.ext
        change (b.toMul : G)⁻¹ * (c.toMul : G) * (b.toMul : G) = (c.toMul : G)
        rw [mul_assoc, this, inv_mul_cancel_left]
      κ := fun g h => Additive.ofMul ⟨_, comm_mem_der g h⟩
      comm := fun g h => rfl }
  have he : ((Nat.card G : ℕ) : S) = 0 := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro b
    change Nat.card G • b = 0
    apply Additive.toMul.injective
    apply Subtype.ext
    change ((b.toMul ^ Nat.card G : Der G) : G) = 1
    rw [Subgroup.coe_pow, pow_card_eq_one']
  exact d.exists_substitutions (Nat.card G) Nat.card_pos (fun g => pow_card_eq_one') he

/-- `g₁` and `g₂` have the same distribution on every finite metabelian group. -/
theorem sameDistribution_words {n : ℕ} {i₀ i₁ : Fin n} (h01 : i₀ ≠ i₁) :
    SameDistribution.{u} (word 1 (gen i₀) (gen i₁) : FreeMetabelianGroup n)
      (word 2 (gen i₀) (gen i₁)) := by
  intro G _ _ hG g
  obtain ⟨Φ, Ψ, hΦ, hΨ, h⟩ := exists_pair_maps hG
  let ext : (G × G → G × G) → (Fin n → G) → (Fin n → G) := fun T a i =>
    if i = i₀ then (T (a i₀, a i₁)).1 else if i = i₁ then (T (a i₀, a i₁)).2 else a i
  have e0 : ∀ T a, ext T a i₀ = (T (a i₀, a i₁)).1 := fun T a => by simp [ext]
  have e1 : ∀ T a, ext T a i₁ = (T (a i₀, a i₁)).2 := fun T a => by simp [ext, h01.symm]
  have hinj : ∀ T, Function.Injective T → Function.Bijective (ext T) := by
    intro T hT
    apply Finite.injective_iff_bijective.1
    intro a b hab
    have h0 := congrFun hab i₀
    have h1 := congrFun hab i₁
    rw [e0, e0] at h0
    rw [e1, e1] at h1
    have h2 := hT (Prod.ext h0 h1)
    simp only [Prod.mk.injEq] at h2
    funext i
    by_cases hi0 : i = i₀
    · rw [hi0, h2.1]
    by_cases hi1 : i = i₁
    · rw [hi1, h2.2]
    have := congrFun hab i
    simpa [ext, hi0, hi1] using this
  have count : ∀ (k : ℕ) (T : G × G → G × G), Function.Injective T →
      numSolutions hG (word k (gen i₀) (gen i₁) : FreeMetabelianGroup n) g =
        Nat.card {a : Fin n → G // word k (T (a i₀, a i₁)).1 (T (a i₀, a i₁)).2 = g} := by
    intro k T hT
    refine (Nat.card_congr ((Equiv.ofBijective _ (hinj T hT)).subtypeEquiv ?_)).symm
    intro a
    rw [map_word, eval_gen, eval_gen, Equiv.ofBijective_apply, e0, e1]
  rw [count 1 Φ hΦ, count 2 Ψ hΨ]
  simp only [h]

end Kourovka1994
