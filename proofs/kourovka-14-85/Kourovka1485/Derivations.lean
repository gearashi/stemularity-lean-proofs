module

public import Mathlib

@[expose] public section

/-!
Free metabelian groups, their universal property, and derivations with values in a field.
A derivation for a character `χ` is the second coordinate of a homomorphism to the affine group.
-/

namespace Kourovka1485

open Function

/-- The free metabelian group on `ι`: the free group modulo its second derived subgroup. -/
abbrev FreeMetabelian (ι : Type) : Type :=
  FreeGroup ι ⧸ Subgroup.derivedSeries (FreeGroup ι) 2

/-- The canonical generator `x_i` of the free metabelian group. -/
def gen {ι : Type} (i : ι) : FreeMetabelian ι := QuotientGroup.mk (FreeGroup.of i)

/-- The projection from the free group onto the free metabelian group. -/
abbrev proj (ι : Type) : FreeGroup ι →* FreeMetabelian ι :=
  QuotientGroup.mk' (Subgroup.derivedSeries (FreeGroup ι) 2)

theorem proj_surjective (ι : Type) : Surjective (proj ι) := QuotientGroup.mk'_surjective _

theorem derivedSeries_two_eq_bot (ι : Type) :
    Subgroup.derivedSeries (FreeMetabelian ι) 2 = ⊥ := by
  rw [← Subgroup.map_derivedSeries_eq (proj_surjective ι) 2, Subgroup.map_eq_bot_iff,
    QuotientGroup.ker_mk']

section UniversalProperty

variable {ι : Type} {G : Type*} [Group G]

/-- Universal property: a map from the generators to a metabelian group extends. -/
def lift (hG : Subgroup.derivedSeries G 2 = ⊥) (g : ι → G) : FreeMetabelian ι →* G :=
  QuotientGroup.lift _ (FreeGroup.lift g) (by
    intro x hx
    have h := Subgroup.map_derivedSeries_le_derivedSeries (FreeGroup.lift g) 2
      (Subgroup.mem_map_of_mem _ hx)
    rwa [hG, Subgroup.mem_bot] at h)

@[simp] theorem lift_gen (hG : Subgroup.derivedSeries G 2 = ⊥) (g : ι → G) (i : ι) :
    lift hG g (gen i) = g i := by
  change FreeGroup.lift g (FreeGroup.of i) = g i
  simp

theorem hom_ext {f g : FreeMetabelian ι →* G} (h : ∀ i, f (gen i) = g (gen i)) : f = g := by
  apply QuotientGroup.monoidHom_ext
  apply FreeGroup.ext_hom
  exact h

end UniversalProperty

/-! ### The affine group and derivations -/

/-- The affine group of a field: pairs `(a, b)` acting as `z ↦ a z + b`. -/
@[ext] structure Aff (k : Type*) [Field k] where
  a : kˣ
  b : k

namespace Aff

variable {k : Type*} [Field k]

instance : Mul (Aff k) := ⟨fun x y => ⟨x.a * y.a, x.b + x.a * y.b⟩⟩
instance : One (Aff k) := ⟨⟨1, 0⟩⟩
instance : Inv (Aff k) := ⟨fun x => ⟨x.a⁻¹, -((x.a⁻¹ : kˣ) : k) * x.b⟩⟩

@[simp] theorem mul_a (x y : Aff k) : (x * y).a = x.a * y.a := rfl
@[simp] theorem mul_b (x y : Aff k) : (x * y).b = x.b + x.a * y.b := rfl
@[simp] theorem one_a : (1 : Aff k).a = 1 := rfl
@[simp] theorem one_b : (1 : Aff k).b = 0 := rfl
@[simp] theorem inv_a (x : Aff k) : (x⁻¹).a = x.a⁻¹ := rfl
@[simp] theorem inv_b (x : Aff k) : (x⁻¹).b = -((x.a⁻¹ : kˣ) : k) * x.b := rfl

instance : Group (Aff k) :=
  Group.ofLeftAxioms
    (fun x y z => by ext <;> simp [mul_assoc]; ring)
    (fun x => by ext <;> simp)
    (fun x => by ext <;> simp)

/-- The linear part. -/
def linear (k : Type*) [Field k] : Aff k →* kˣ where
  toFun := Aff.a
  map_one' := rfl
  map_mul' _ _ := rfl

theorem derivedSeries_two_eq_bot : Subgroup.derivedSeries (Aff k) 2 = ⊥ := by
  have h1 : Subgroup.derivedSeries (Aff k) 1 ≤ (linear k).ker := by
    rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_zero, Subgroup.commutator_le]
    intro x _ y _
    simp [MonoidHom.mem_ker, commutatorElement_def]
  rw [Subgroup.derivedSeries_succ, eq_bot_iff, Subgroup.commutator_le]
  intro x hx y hy
  have hx' : x.a = 1 := h1 hx
  have hy' : y.a = 1 := h1 hy
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
  ext <;> simp [hx', hy', add_comm]

end Aff

/-- `f` is a derivation (crossed homomorphism) for the character `χ`. -/
def IsDer {G : Type*} [Group G] {k : Type*} [Field k] (χ : G →* kˣ) (f : G → k) : Prop :=
  ∀ u v, f (u * v) = f u + (χ u : k) * f v

namespace IsDer

variable {G H : Type*} [Group G] [Group H] {k : Type*} [Field k] {χ : G →* kˣ} {f g : G → k}

theorem map_one (h : IsDer χ f) : f 1 = 0 := by
  have := h 1 1
  simpa using this

theorem map_inv (h : IsDer χ f) (u : G) : f u⁻¹ = -(((χ u)⁻¹ : kˣ) : k) * f u := by
  have := h u⁻¹ u
  rw [inv_mul_cancel, h.map_one] at this
  rw [_root_.map_inv] at this
  linear_combination -this

theorem map_conj (h : IsDer χ f) (w v : G) (hv : χ v = 1) : f (w * v * w⁻¹) = χ w * f v := by
  rw [h, h, h.map_inv]
  simp [hv]

theorem comp (h : IsDer χ f) (φ : H →* G) : IsDer (χ.comp φ) (f ∘ φ) := by
  intro u v
  simp [h (φ u) (φ v)]

theorem sum {ι : Type*} (s : Finset ι) (c : ι → k) (F : ι → G → k) (h : ∀ i, IsDer χ (F i)) :
    IsDer χ (fun w => ∑ i ∈ s, c i * F i w) := by
  intro u v
  simp only [h _ u v, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem sub_mul (hf : IsDer χ f) (hg : IsDer χ g) (c : k) : IsDer χ (fun w => f w - c * g w) := by
  intro u v
  simp only [hf u v, hg u v]
  ring

theorem character_sub_one (χ : G →* kˣ) : IsDer χ (fun w => (χ w : k) - 1) := by
  intro u v
  simp only [map_mul, Units.val_mul]
  ring

/-- Two derivations of a free group that agree on the generators are equal. -/
theorem ext_freeGroup {ι : Type*} {χ : FreeGroup ι →* kˣ} {f g : FreeGroup ι → k}
    (hf : IsDer χ f) (hg : IsDer χ g) (h : ∀ i, f (FreeGroup.of i) = g (FreeGroup.of i)) :
    f = g := by
  funext w
  induction w using FreeGroup.induction_on with
  | one => rw [hf.map_one, hg.map_one]
  | of i => exact h i
  | inv_of i _ => rw [hf.map_inv, hg.map_inv, h i]
  | mul x y hx hy => rw [hf, hg, hx, hy]

theorem ext_freeMetabelian {ι : Type} {χ : FreeMetabelian ι →* kˣ} {f g : FreeMetabelian ι → k}
    (hf : IsDer χ f) (hg : IsDer χ g) (h : ∀ i, f (gen i) = g (gen i)) : f = g := by
  have key : f ∘ proj ι = g ∘ proj ι :=
    ext_freeGroup (hf.comp (proj ι)) (hg.comp (proj ι)) h
  funext w
  obtain ⟨w, rfl⟩ := proj_surjective ι w
  exact congrFun key w

/-- On the free metabelian group a derivation can be prescribed on the generators. -/
theorem exists_freeMetabelian {ι : Type} (χ : FreeMetabelian ι →* kˣ) (a : ι → k) :
    ∃ f : FreeMetabelian ι → k, IsDer χ f ∧ ∀ i, f (gen i) = a i := by
  let F : FreeMetabelian ι →* Aff k := lift Aff.derivedSeries_two_eq_bot fun i => ⟨χ (gen i), a i⟩
  have hF : (Aff.linear k).comp F = χ := hom_ext fun i => by simp [F, Aff.linear]
  refine ⟨fun w => (F w).b, fun u v => ?_, fun i => by simp [F]⟩
  have : (F u).a = χ u := DFunLike.congr_fun hF u
  simp [this]

end IsDer

end Kourovka1485
