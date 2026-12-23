module

public import Mathlib

@[expose] public section

/-!
Modules over the integral group ring of a finitely generated commutative group: simple quotients
are finite fields on which the group acts by a character, and increasing chains stabilize.
-/

namespace Kourovka1485

theorem isJacobsonRing_int : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_sInf_maximal]
  intro I hI
  by_cases h0 : I = ⊥
  · refine ⟨{J | J.IsMaximal}, fun J hJ => Or.inl hJ, ?_⟩
    rw [h0, eq_comm, eq_bot_iff]
    intro x hx
    by_contra hx0
    have hx0 : x ≠ 0 := hx0
    obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
    have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp).irreducible
    have hmem : x ∈ Ideal.span {(p : ℤ)} := (Submodule.mem_sInf.1 hx) _ hmax
    have hdvd : p ∣ x.natAbs := Int.natCast_dvd.1 (Ideal.mem_span_singleton.1 hmem)
    have := Nat.le_of_dvd (Int.natAbs_pos.2 hx0) hdvd
    omega
  · exact ⟨{I}, fun J hJ => Or.inl (by rw [hJ]; exact hI.isMaximal h0), by simp⟩

/-- A field that is finitely generated as a ring is finite. -/
theorem finite_of_surjective {R : Type*} [CommRing R] [Algebra ℤ R] [Algebra.FiniteType ℤ R]
    {k : Type*} [Field k] (f : R →+* k) (hf : Function.Surjective f) : Finite k := by
  have := isJacobsonRing_int
  have : Algebra.FiniteType ℤ k := Algebra.FiniteType.of_surjective
    ({ f with commutes' := fun n => by simp } : R →ₐ[ℤ] k) hf
  have : Module.Finite ℤ k := finite_of_finite_type_of_isJacobsonRing ℤ k
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with h | h
  · have : Fact p.Prime := ⟨h⟩
    let _ : Algebra (ZMod p) k := ZMod.algebra k p
    have : Module.Finite (ZMod p) k := Module.Finite.of_restrictScalars_finite ℤ (ZMod p) k
    exact Module.finite_of_finite (ZMod p)
  · subst h
    have : CharZero k := CharP.charP_to_charZero k
    have hinj : Function.Injective (algebraMap ℤ k) := by
      simpa using (Int.cast_injective (α := k))
    exact absurd (isField_of_isIntegral_of_isField hinj (Field.toIsField k)) Int.not_isField

section GroupModule

variable {A : Type} [CommGroup A] {V : Type} [AddCommGroup V]

/-- The module over the group ring given by a commutative group acting on an abelian group. -/
@[reducible] noncomputable def groupRingModule (ρ : A →* Module.End ℤ V) :
    Module (MonoidAlgebra ℤ A) V :=
  Module.compHom V (MonoidAlgebra.lift ℤ (Module.End ℤ V) A ρ).toRingHom

theorem of_smul (ρ : A →* Module.End ℤ V) (a : A) (v : V) :
    letI := groupRingModule ρ
    MonoidAlgebra.of ℤ A a • v = ρ a v := by
  let _ := groupRingModule ρ
  change (MonoidAlgebra.lift ℤ (Module.End ℤ V) A ρ) (MonoidAlgebra.of ℤ A a) v = ρ a v
  rw [MonoidAlgebra.lift_of]

/-- An additive subgroup stable under the group is a submodule over the group ring. -/
def stableSubmodule (ρ : A →* Module.End ℤ V) (N : AddSubgroup V)
    (hN : ∀ a, ∀ v ∈ N, ρ a v ∈ N) :
    letI := groupRingModule ρ
    Submodule (MonoidAlgebra ℤ A) V :=
  letI := groupRingModule ρ
  { N with
    smul_mem' := by
      intro r v hv
      change r • v ∈ N
      induction r using MonoidAlgebra.induction_on with
      | of a => rw [of_smul]; exact hN a v hv
      | add x y hx hy => rw [add_smul]; exact N.add_mem hx hy
      | smul n x hx => rw [smul_assoc]; exact N.zsmul_mem hx n }

theorem finite_groupRingModule (ρ : A →* Module.End ℤ V) (S : Set V) (hS : S.Finite)
    (hgen : ∀ N : AddSubgroup V, (∀ a, ∀ v ∈ N, ρ a v ∈ N) → S ⊆ N → N = ⊤) :
    letI := groupRingModule ρ
    Module.Finite (MonoidAlgebra ℤ A) V := by
  let _ := groupRingModule ρ
  refine ⟨⟨hS.toFinset, ?_⟩⟩
  rw [Set.Finite.coe_toFinset]
  have := hgen (Submodule.span (MonoidAlgebra ℤ A) S).toAddSubgroup
    (fun a v hv => by
      have := (Submodule.span (MonoidAlgebra ℤ A) S).smul_mem (MonoidAlgebra.of ℤ A a) hv
      rwa [of_smul] at this) Submodule.subset_span
  exact (Submodule.toAddSubgroup_injective (this.trans Submodule.top_toAddSubgroup.symm))

/-- Increasing chains of stable subgroups stabilize. -/
theorem stable_chain [Group.FG A] (ρ : A →* Module.End ℤ V) (S : Set V) (hS : S.Finite)
    (hgen : ∀ N : AddSubgroup V, (∀ a, ∀ v ∈ N, ρ a v ∈ N) → S ⊆ N → N = ⊤)
    (K : ℕ →o AddSubgroup V) (hK : ∀ n a, ∀ v ∈ K n, ρ a v ∈ K n) :
    ∃ n, K n = K (n + 1) := by
  let _ := groupRingModule ρ
  have := finite_groupRingModule ρ S hS hgen
  have : Algebra.FiniteType ℤ (MonoidAlgebra ℤ A) := inferInstance
  have : IsNoetherianRing (MonoidAlgebra ℤ A) := Algebra.FiniteType.isNoetherianRing ℤ _
  have : IsNoetherian (MonoidAlgebra ℤ A) V := inferInstance
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.2 this
    ⟨fun n => stableSubmodule ρ (K n) (hK n), fun m n h => K.monotone h⟩
  exact ⟨n, congrArg Submodule.toAddSubgroup (hn (n + 1) (Nat.le_succ n))⟩

/-- A proper stable subgroup is killed by a nonzero equivariant map to a finite field on which the
group acts by a character. -/
theorem exists_character [Group.FG A] (ρ : A →* Module.End ℤ V) (S : Set V) (hS : S.Finite)
    (hgen : ∀ N : AddSubgroup V, (∀ a, ∀ v ∈ N, ρ a v ∈ N) → S ⊆ N → N = ⊤)
    (N : AddSubgroup V) (hN : ∀ a, ∀ v ∈ N, ρ a v ∈ N) (hNt : N ≠ ⊤) :
    ∃ (k : Type) (_ : Field k) (_ : Finite k) (χ : A →* kˣ) (l : V →+ k),
      AddSubgroup.closure (Set.range fun a => ((χ a : kˣ) : k)) = ⊤ ∧
      (∀ a v, l (ρ a v) = χ a * l v) ∧ (∀ v ∈ N, l v = 0) ∧ ∃ v, l v ≠ 0 := by
  let _ := groupRingModule ρ
  have := finite_groupRingModule ρ S hS hgen
  let N' : Submodule (MonoidAlgebra ℤ A) V := stableSubmodule ρ N hN
  have hN' : N' ≠ ⊤ := fun h => hNt (congrArg Submodule.toAddSubgroup h)
  obtain ⟨W, hW, hNW⟩ := (eq_top_or_exists_le_coatom N').resolve_left hN'
  have : IsSimpleModule (MonoidAlgebra ℤ A) (V ⧸ W) := isSimpleModule_iff_isCoatom.2 hW
  obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 this
  let _ : Field (MonoidAlgebra ℤ A ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType ℤ (MonoidAlgebra ℤ A) := inferInstance
  have := finite_of_surjective (Ideal.Quotient.mk m) Ideal.Quotient.mk_surjective
  let χ : A →* (MonoidAlgebra ℤ A ⧸ m)ˣ :=
    ((Ideal.Quotient.mk m : _ →* _).comp (MonoidAlgebra.of ℤ A)).toHomUnits
  have hχ : ∀ a, ((χ a : _ˣ) : MonoidAlgebra ℤ A ⧸ m) =
      Ideal.Quotient.mk m (MonoidAlgebra.of ℤ A a) := fun a => rfl
  let l : V →ₗ[MonoidAlgebra ℤ A] (MonoidAlgebra ℤ A ⧸ m) := e.toLinearMap.comp W.mkQ
  refine ⟨MonoidAlgebra ℤ A ⧸ m, inferInstance, inferInstance, χ, l.toAddMonoidHom, ?_, ?_, ?_, ?_⟩
  · rw [eq_top_iff]
    rintro x -
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction r using MonoidAlgebra.induction_on with
    | of a => exact AddSubgroup.subset_closure ⟨a, hχ a⟩
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | smul n x hx => rw [map_zsmul]; exact zsmul_mem hx n
  · intro a v
    have := l.map_smul (MonoidAlgebra.of ℤ A a) v
    rw [of_smul] at this
    change l (ρ a v) = _ * l v
    rw [this, hχ]
    rfl
  · intro v hv
    change e (W.mkQ v) = 0
    have h0 : W.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero W).2 (hNW hv)
    rw [h0, map_zero]
  · by_contra h
    push Not at h
    refine hW.1 (eq_top_iff.2 fun v _ => ?_)
    have h1 : e (W.mkQ v) = 0 := h v
    exact (Submodule.Quotient.mk_eq_zero W).1 (e.map_eq_zero_iff.1 h1)

end GroupModule

end Kourovka1485
