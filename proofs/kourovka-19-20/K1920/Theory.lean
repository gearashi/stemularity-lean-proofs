module

public import Mathlib

@[expose] public section

/-!
# Groups of class two and exponent four from an `F₂`-bilinear map

`E β` is the set `V × Z` with product `(v, z) (w, y) = (v + w, z + y + β v w)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset

namespace K1920

/-- Partial isomorphisms of a group: isomorphisms between subgroups. -/
abbrev PIso (G : Type) [Group G] : Type := Σ H : Subgroup G, Σ K : Subgroup G, (H ≃* K)

/-- For a fixed domain `H`, partial isomorphisms are the injective homomorphisms `H → G`. -/
noncomputable def pisoFiber (G : Type) [Group G] (H : Subgroup G) :
    (Σ K : Subgroup G, (H ≃* K)) ≃ {f : H →* G // Function.Injective f} := by
  refine Equiv.ofBijective
    (fun p => ⟨p.1.subtype.comp p.2.toMonoidHom,
      p.1.subtype_injective.comp p.2.injective⟩) ⟨?_, ?_⟩
  · rintro ⟨K, e⟩ ⟨K', e'⟩ h
    have h' : ∀ x, (e x : G) = e' x := fun x => DFunLike.congr_fun (congrArg Subtype.val h) x
    have hK : K = K' := by
      ext g
      constructor
      · intro hg
        obtain ⟨x, hx⟩ := e.surjective ⟨g, hg⟩
        have := h' x
        rw [hx] at this
        rw [show g = (e' x : G) from this]
        exact (e' x).2
      · intro hg
        obtain ⟨x, hx⟩ := e'.surjective ⟨g, hg⟩
        have := h' x
        rw [hx] at this
        rw [show g = (e x : G) from this.symm]
        exact (e x).2
    subst hK
    congr 1
    ext x
    exact h' x
  · rintro ⟨f, hf⟩
    refine ⟨⟨f.range, MonoidHom.ofInjective hf⟩, ?_⟩
    apply Subtype.ext
    ext x
    rfl

theorem card_piso (G : Type) [Group G] [Finite G] [Fintype (Subgroup G)] :
    Nat.card (PIso G) = ∑ H : Subgroup G, Nat.card {f : H →* G // Function.Injective f} := by
  classical
  have : ∀ H : Subgroup G, Finite (H →* G) := fun H =>
    Finite.of_injective (fun f => (f : H → G)) DFunLike.coe_injective
  have : ∀ H : Subgroup G, Finite (Σ K : Subgroup G, (H ≃* K)) := fun H =>
    Finite.of_equiv _ (pisoFiber G H).symm
  rw [Nat.card_sigma]
  exact Finset.sum_congr rfl fun H _ => Nat.card_congr (pisoFiber G H)

/-! ### The group -/

abbrev F := ZMod 2

variable {V Z : Type} [AddCommGroup V] [Module F V] [AddCommGroup Z] [Module F Z]

@[ext] structure E (β : V →ₗ[F] V →ₗ[F] Z) where
  v : V
  z : Z

namespace E
variable {β : V →ₗ[F] V →ₗ[F] Z}

instance : Mul (E β) := ⟨fun a b => ⟨a.v + b.v, a.z + b.z + β a.v b.v⟩⟩
instance : One (E β) := ⟨⟨0, 0⟩⟩
instance : Inv (E β) := ⟨fun a => ⟨a.v, a.z + β a.v a.v⟩⟩

@[simp] theorem mul_v (a b : E β) : (a * b).v = a.v + b.v := rfl
@[simp] theorem mul_z (a b : E β) : (a * b).z = a.z + b.z + β a.v b.v := rfl
@[simp] theorem one_v : (1 : E β).v = 0 := rfl
@[simp] theorem one_z : (1 : E β).z = 0 := rfl
@[simp] theorem inv_v (a : E β) : (a⁻¹).v = a.v := rfl
@[simp] theorem inv_z (a : E β) : (a⁻¹).z = a.z + β a.v a.v := rfl

instance : Group (E β) := Group.ofLeftAxioms
  (by
    intro a b c
    ext
    · simp [add_assoc]
    · simp only [mul_z, mul_v, map_add, LinearMap.add_apply]
      abel)
  (by intro a; ext <;> simp)
  (by
    intro a
    ext
    · simp [ZModModule.add_self]
    · simp only [mul_z, inv_z, inv_v, one_z]
      rw [show a.z + β a.v a.v + a.z + β a.v a.v = (a.z + a.z) + (β a.v a.v + β a.v a.v) by abel,
        ZModModule.add_self, ZModModule.add_self, add_zero])

def equivProd (β : V →ₗ[F] V →ₗ[F] Z) : E β ≃ V × Z where
  toFun a := (a.v, a.z)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite V] [Finite Z] : Finite (E β) := Finite.of_equiv _ (equivProd β).symm

theorem eq_one_iff (a : E β) : a = 1 ↔ a.v = 0 ∧ a.z = 0 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩; ext <;> assumption
end E

/-! ### The relation map and the universal group -/

variable {ι : Type} [Fintype ι]

/-- `θ β a M = ∑ M i j • β (a i) (a j)`. -/
def theta (β : V →ₗ[F] V →ₗ[F] Z) (a : ι → V) : (ι → ι → F) →ₗ[F] Z where
  toFun M := ∑ i, ∑ j, M i j • β (a i) (a j)
  map_add' M N := by simp [add_smul, sum_add_distrib]
  map_smul' c M := by simp [smul_sum, smul_smul]

theorem theta_apply (β : V →ₗ[F] V →ₗ[F] Z) (a : ι → V) (M : ι → ι → F) :
    theta β a M = ∑ i, ∑ j, M i j • β (a i) (a j) := rfl

variable (ι) in
/-- The outer product as a bilinear map. -/
def outer : (ι → F) →ₗ[F] (ι → F) →ₗ[F] (ι → ι → F) :=
  LinearMap.mk₂ F (fun N N' i j => N i * N' j)
    (by intros; ext i j; simp [add_mul]) (by intros; ext i j; simp [mul_assoc])
    (by intros; ext i j; simp [mul_add]) (by intros; ext i j; simp [mul_left_comm])

@[simp] theorem outer_apply (N N' : ι → F) (i j : ι) : outer ι N N' i j = N i * N' j := rfl

theorem theta_outer (β : V →ₗ[F] V →ₗ[F] Z) (a : ι → V) (N N' : ι → F) :
    theta β a (outer ι N N') = β (∑ i, N i • a i) (∑ i, N' i • a i) := by
  simp only [theta_apply, outer_apply, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, smul_sum, smul_smul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm]

/-- Evaluation of the universal group at a tuple. -/
def ev {β : V →ₗ[F] V →ₗ[F] Z} (Y : ι → E β) : E (outer ι) →* E β where
  toFun n := ⟨∑ i, n.v i • (Y i).v, ∑ i, n.v i • (Y i).z + theta β (fun i => (Y i).v) n.z⟩
  map_one' := by ext <;> simp
  map_mul' m n := by
    ext
    · simp [add_smul, sum_add_distrib]
    · simp only [E.mul_v, E.mul_z, map_add, theta_outer, Pi.add_apply, add_smul, sum_add_distrib]
      abel

theorem ev_v {β : V →ₗ[F] V →ₗ[F] Z} (Y : ι → E β) (n : E (outer ι)) :
    (ev Y n).v = ∑ i, n.v i • (Y i).v := rfl
theorem ev_z {β : V →ₗ[F] V →ₗ[F] Z} (Y : ι → E β) (n : E (outer ι)) :
    (ev Y n).z = ∑ i, n.v i • (Y i).z + theta β (fun i => (Y i).v) n.z := rfl

variable [DecidableEq ι]

/-- The universal generators. -/
def gen (i : ι) : E (outer ι) := ⟨Pi.single i 1, 0⟩

theorem ev_gen {β : V →ₗ[F] V →ₗ[F] Z} (Y : ι → E β) (i : ι) : ev Y (gen i) = Y i := by
  ext
  · simp [ev_v, gen, Pi.single_apply]
  · simp [ev_z, gen, Pi.single_apply]

def IsSym (M : ι → ι → F) : Prop := ∀ i j, M i j = M j i

def unitM (i j : ι) : ι → ι → F := fun a b => if a = i ∧ b = j then 1 else 0

theorem f2 (x : F) : x = 0 ∨ x = 1 := by revert x; decide

def symM (i j : ι) : ι → ι → F := fun a b => if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then 1 else 0

omit [Fintype ι] in
theorem symM_isSym (i j : ι) : IsSym (symM i j) := by
  intro a b
  unfold symM
  congr 1
  apply propext
  tauto

omit [Fintype ι] in
theorem symM_self (i : ι) : symM i i = unitM i i := by
  ext a b; simp [symM, unitM]

omit [Fintype ι] in
theorem symM_ne {i j : ι} (h : i ≠ j) : symM i j = unitM i j + unitM j i := by
  ext a b
  simp only [symM, unitM, Pi.add_apply]
  by_cases h1 : a = i ∧ b = j
  · obtain ⟨rfl, rfl⟩ := h1
    simp [h]
  · by_cases h2 : a = j ∧ b = i
    · obtain ⟨rfl, rfl⟩ := h2
      simp [h]
    · simp [h1, h2]

/-- Symmetric matrices are spanned by `E_ii` and `E_ij + E_ji`. -/
theorem sym_induction (P : AddSubgroup (ι → ι → F)) (h : ∀ i j, symM i j ∈ P)
    (M : ι → ι → F) (hM : IsSym M) : M ∈ P := by
  induction hn : #{p : ι × ι | M p.1 p.2 ≠ 0} using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    by_cases h0 : M = 0
    · rw [h0]; exact P.zero_mem
    · obtain ⟨i, j, hij⟩ : ∃ i j, M i j ≠ 0 := by
        by_contra hc
        push Not at hc
        exact h0 (by ext i j; exact hc i j)
      have h1 : M i j = 1 := (f2 _).resolve_left hij
      have hM' : IsSym (M + symM i j) := fun a b => by
        simp only [Pi.add_apply]; rw [hM a b, symM_isSym i j a b]
      have hsub : ({p : ι × ι | (M + symM i j) p.1 p.2 ≠ 0} : Finset _) ⊂
          ({p : ι × ι | M p.1 p.2 ≠ 0} : Finset _) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨(i, j), by simp [hij], ?_⟩
          simp only [mem_filter, mem_univ, true_and, not_not, Pi.add_apply]
          rw [h1]
          simp [symM, CharTwo.add_self_eq_zero]
        · rintro ⟨a, b⟩ hab
          simp only [mem_filter, mem_univ, true_and, Pi.add_apply] at hab ⊢
          intro h2
          apply hab
          have : ¬ ((a = i ∧ b = j) ∨ (a = j ∧ b = i)) := by
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact hij h2
            · exact hij (by rw [hM]; exact h2)
          simp [symM, this, h2]
      have := ih _ (hn ▸ card_lt_card hsub) (M + symM i j) hM' rfl
      have h3 : M = (M + symM i j) + symM i j := by
        ext a b
        simp only [Pi.add_apply, add_assoc]
        rw [CharTwo.add_self_eq_zero, add_zero]
      rw [h3]
      exact P.add_mem this (h i j)

theorem theta_symM_self (β : V →ₗ[F] V →ₗ[F] Z) (a : ι → V) (i : ι) :
    theta β a (symM i i) = β (a i) (a i) := by
  rw [symM_self, theta_apply, sum_eq_single i, sum_eq_single i]
  · simp [unitM]
  · intro j _ hj; simp [unitM, hj]
  · simp
  · intro j _ hj; apply sum_eq_zero; intro k _; simp [unitM, hj]
  · simp

theorem theta_symM_ne (β : V →ₗ[F] V →ₗ[F] Z) (a : ι → V) {i j : ι} (h : i ≠ j) :
    theta β a (symM i j) = β (a i) (a j) + β (a j) (a i) := by
  have aux : ∀ i j : ι, theta β a (unitM i j) = β (a i) (a j) := by
    intro i j
    rw [theta_apply, sum_eq_single i, sum_eq_single j]
    · simp [unitM]
    · intro k _ hk; simp [unitM, hk]
    · simp
    · intro k _ hk; apply sum_eq_zero; intro l _; simp [unitM, hk]
    · simp
  rw [symM_ne h, map_add, aux, aux]

/-! ### The subgroup generated by the universal generators -/

variable (ι) in
/-- Pairs `(N, M)` with `M i j + M j i = N i * N j` off the diagonal. -/
def S : Subgroup (E (outer ι)) where
  carrier := {n | ∀ i j, i ≠ j → n.z i j + n.z j i = n.v i * n.v j}
  one_mem' := by intro i j _; simp
  mul_mem' := by
    intro m n hm hn i j h
    have h1 := hm i j h
    have h2 := hn i j h
    simp only [E.mul_z, E.mul_v, Pi.add_apply, outer_apply]
    linear_combination h1 + h2
  inv_mem' := by
    intro m hm i j h
    have h1 := hm i j h
    have h2 : m.v i * m.v j + m.v i * m.v j = 0 := CharTwo.add_self_eq_zero _
    simp only [E.inv_z, E.inv_v, Pi.add_apply, outer_apply]
    linear_combination h1 + h2

omit [Fintype ι] in
theorem mem_S {n : E (outer ι)} :
    n ∈ S ι ↔ ∀ i j, i ≠ j → n.z i j + n.z j i = n.v i * n.v j := Iff.rfl

theorem gen_mem (i : ι) : gen i ∈ S ι := by
  intro a b h
  by_cases h1 : a = i
  · subst h1; simp [gen, Pi.single_apply, h.symm]
  · simp [gen, Pi.single_apply, h1]

theorem sym_of_mem {n : E (outer ι)} (hn : n ∈ S ι) (h0 : n.v = 0) : IsSym n.z := by
  intro i j
  by_cases h : i = j
  · rw [h]
  · have := hn i j h
    rw [h0] at this
    simp only [Pi.zero_apply, mul_zero] at this
    exact CharTwo.add_eq_zero.mp this

theorem mem_of_sym {M : ι → ι → F} (hM : IsSym M) : (⟨0, M⟩ : E (outer ι)) ∈ S ι := by
  intro i j _
  simp only [Pi.zero_apply, mul_zero]
  rw [hM i j]; exact CharTwo.add_self_eq_zero _

theorem S_eq : S ι = Subgroup.closure (Set.range (gen (ι := ι))) := by
  set C := Subgroup.closure (Set.range (gen (ι := ι))) with hC
  have hg : ∀ i, gen i ∈ C := fun i => Subgroup.subset_closure ⟨i, rfl⟩
  have hsq : ∀ i, (⟨0, symM i i⟩ : E (outer ι)) ∈ C := by
    intro i
    have : (⟨0, symM i i⟩ : E (outer ι)) = gen i * gen i := by
      ext a b
      · simp [gen, CharTwo.add_self_eq_zero]
      · simp only [symM, gen, E.mul_z, Pi.add_apply, outer_apply, Pi.single_apply]
        by_cases h1 : a = i <;> by_cases h2 : b = i <;> simp [h1, h2]
    rw [this]; exact C.mul_mem (hg i) (hg i)
  have hcm : ∀ i j, i ≠ j → (⟨0, symM i j⟩ : E (outer ι)) ∈ C := by
    intro i j hij
    have : (⟨0, symM i j⟩ : E (outer ι)) = gen i * gen j * (gen j * gen i)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq]
      ext a b
      · simp [gen, add_comm]
      · rw [symM_ne hij]
        simp only [unitM, gen, E.mul_z, E.mul_v, Pi.add_apply, outer_apply, Pi.single_apply,
          Pi.zero_apply]
        by_cases h1 : a = i <;> by_cases h2 : b = i <;> by_cases h3 : a = j <;>
          by_cases h4 : b = j <;> simp_all [CharTwo.add_self_eq_zero]
    rw [this]
    exact C.mul_mem (C.mul_mem (hg i) (hg j)) (C.inv_mem (C.mul_mem (hg j) (hg i)))
  have hsym : ∀ M : ι → ι → F, IsSym M → (⟨0, M⟩ : E (outer ι)) ∈ C := by
    let P : AddSubgroup (ι → ι → F) :=
      { carrier := {M | (⟨0, M⟩ : E (outer ι)) ∈ C}
        zero_mem' := C.one_mem
        add_mem' := by
          intro M N hM hN
          have : (⟨0, M + N⟩ : E (outer ι)) = ⟨0, M⟩ * ⟨0, N⟩ := by ext <;> simp
          change (⟨0, M + N⟩ : E (outer ι)) ∈ C
          rw [this]; exact C.mul_mem hM hN
        neg_mem' := by
          intro M hM
          change (⟨0, -M⟩ : E (outer ι)) ∈ C
          rwa [show -M = M by ext; simp [ZModModule.neg_eq_self]] }
    intro M hM
    exact sym_induction P (fun i j => by
      by_cases h : i = j
      · subst h; exact hsq i
      · exact hcm i j h) M hM
  apply le_antisymm
  · intro n hn
    let Q : AddSubgroup (ι → F) :=
      { carrier := {N | ∃ M, (⟨N, M⟩ : E (outer ι)) ∈ C}
        zero_mem' := ⟨0, C.one_mem⟩
        add_mem' := by
          rintro N N' ⟨M, hM⟩ ⟨M', hM'⟩
          exact ⟨_, C.mul_mem hM hM'⟩
        neg_mem' := by
          rintro N ⟨M, hM⟩
          exact ⟨M, by rwa [show -N = N by ext; simp [ZModModule.neg_eq_self]]⟩ }
    have hQ : n.v ∈ Q := by
      rw [show n.v = ∑ i, (if n.v i = 1 then Pi.single i 1 else 0 : ι → F) by
        ext a
        rw [Finset.sum_apply, sum_eq_single a]
        · rcases f2 (n.v a) with h | h <;> simp [h]
        · intro b _ hb; split_ifs <;> simp [Pi.single_apply, hb.symm]
        · simp]
      refine Q.sum_mem fun i _ => ?_
      split_ifs
      · exact ⟨0, hg i⟩
      · exact Q.zero_mem
    obtain ⟨M, hM⟩ := hQ
    have hle : C ≤ S ι := by
      rw [hC, Subgroup.closure_le]; rintro _ ⟨i, rfl⟩; exact gen_mem i
    have h1 : n * (⟨n.v, M⟩ : E (outer ι))⁻¹ ∈ S ι := (S ι).mul_mem hn ((S ι).inv_mem (hle hM))
    have h2 : (n * (⟨n.v, M⟩ : E (outer ι))⁻¹).v = 0 := by simp [ZModModule.add_self]
    have h3 := hsym _ (sym_of_mem h1 h2)
    have h4 : (⟨0, (n * (⟨n.v, M⟩ : E (outer ι))⁻¹).z⟩ : E (outer ι)) =
      n * (⟨n.v, M⟩ : E (outer ι))⁻¹ := by ext1; exacts [h2.symm, rfl]
    rw [h4] at h3
    have := C.mul_mem h3 hM
    rwa [inv_mul_cancel_right] at this
  · rw [hC, Subgroup.closure_le]; rintro _ ⟨i, rfl⟩; exact gen_mem i

/-! ### Homomorphisms from a subgroup given by generators -/

variable {β : V →ₗ[F] V →ₗ[F] Z}

theorem ev_mem_closure (X : ι → E β) {n : E (outer ι)} (hn : n ∈ S ι) :
    ev X n ∈ Subgroup.closure (Set.range X) := by
  rw [S_eq] at hn
  have : Subgroup.map (ev X) (Subgroup.closure (Set.range gen)) = Subgroup.closure (Set.range X) := by
    rw [MonoidHom.map_closure]
    congr 1
    ext g
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, (ev_gen X i).symm⟩
    · rintro ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, ev_gen X i⟩
  rw [← this]
  exact Subgroup.mem_map_of_mem _ hn

theorem exists_ev (X : ι → E β) {g : E β} (hg : g ∈ Subgroup.closure (Set.range X)) :
    ∃ n ∈ S ι, ev X n = g := by
  have : Subgroup.closure (Set.range X) ≤ Subgroup.map (ev X) (S ι) := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨gen i, gen_mem i, ev_gen X i⟩
  obtain ⟨n, hn, h⟩ := this hg
  exact ⟨n, hn, h⟩

/-- The evaluation map onto the subgroup generated by `X`. -/
def evS (X : ι → E β) : S ι →* Subgroup.closure (Set.range X) :=
  ((ev X).comp (S ι).subtype).codRestrict _ fun n => ev_mem_closure X n.2

theorem evS_surj (X : ι → E β) : Function.Surjective (evS X) := by
  rintro ⟨g, hg⟩
  obtain ⟨n, hn, h⟩ := exists_ev X hg
  exact ⟨⟨n, hn⟩, Subtype.ext h⟩

theorem hom_ev (X : ι → E β) (f : Subgroup.closure (Set.range X) →* E β) (n : S ι) :
    f (evS X n) = ev (fun i => f ⟨X i, Subgroup.subset_closure ⟨i, rfl⟩⟩) n := by
  obtain ⟨n, hn⟩ := n
  have hn' := hn
  rw [S_eq] at hn'
  induction hn' using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [ev_gen]
    congr 1
    exact Subtype.ext (ev_gen X i)
  | one =>
    have h1 : evS X ⟨1, hn⟩ = 1 := map_one (evS X)
    rw [map_one (ev _)]
    exact (congrArg f h1).trans (map_one f)
  | mul x y hx hy ihx ihy =>
    rw [← S_eq] at hx hy
    rw [map_mul, ← ihx hx, ← ihy hy, ← map_mul, ← map_mul]
    rfl
  | inv x hx ihx =>
    rw [← S_eq] at hx
    rw [map_inv, ← ihx hx, ← map_inv, ← map_inv]
    rfl

/-- Homomorphisms from `⟨X⟩` correspond to tuples satisfying all relations of `X`. -/
theorem card_hom (X : ι → E β) :
    Nat.card (Subgroup.closure (Set.range X) →* E β) =
      Nat.card {Y : ι → E β // ∀ n ∈ S ι, ev X n = 1 → ev Y n = 1} := by
  apply Nat.card_congr
  refine Equiv.ofBijective (fun f => ⟨fun i => f ⟨X i, Subgroup.subset_closure ⟨i, rfl⟩⟩, ?_⟩)
    ⟨?_, ?_⟩
  · intro n hn h
    have := hom_ev X f ⟨n, hn⟩
    rw [show evS X ⟨n, hn⟩ = 1 from Subtype.ext h, map_one] at this
    exact this.symm
  · intro f f' h
    have h' := congrArg Subtype.val h
    ext1 g
    obtain ⟨n, rfl⟩ := evS_surj X g
    rw [hom_ev, hom_ev]
    exact congrArg (fun Y => ev Y n.1) h'
  · rintro ⟨Y, hY⟩
    have hker : (evS X).ker ≤ ((ev Y).comp (S ι).subtype).ker := by
      intro n hn
      exact hY n.1 n.2 (congrArg Subtype.val (MonoidHom.mem_ker.mp hn))
    refine ⟨(evS X).liftOfSurjective (evS_surj X) ⟨_, hker⟩, ?_⟩
    apply Subtype.ext
    ext1 i
    have := (evS X).liftOfRightInverse_comp_apply _
      (Function.rightInverse_surjInv (evS_surj X)) ⟨_, hker⟩ ⟨gen i, gen_mem i⟩
    have h1 : evS X ⟨gen i, gen_mem i⟩ = ⟨X i, Subgroup.subset_closure ⟨i, rfl⟩⟩ :=
      Subtype.ext (ev_gen X i)
    rw [h1] at this
    exact this.trans (ev_gen Y i)

/-- Injective homomorphisms from `⟨X⟩` correspond to tuples with the same relations as `X`. -/
theorem card_inj (X : ι → E β) :
    Nat.card {f : Subgroup.closure (Set.range X) →* E β // Function.Injective f} =
      Nat.card {Y : ι → E β // ∀ n ∈ S ι, ev X n = 1 ↔ ev Y n = 1} := by
  apply Nat.card_congr
  have key : ∀ f : Subgroup.closure (Set.range X) →* E β, Function.Injective f ↔
      ∀ n ∈ S ι, ev X n = 1 ↔ ev (fun i => f ⟨X i, Subgroup.subset_closure ⟨i, rfl⟩⟩) n = 1 := by
    intro f
    constructor
    · intro hf n hn
      rw [← hom_ev X f ⟨n, hn⟩, map_eq_one_iff f hf]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    · intro h
      rw [injective_iff_map_eq_one]
      intro g hg
      obtain ⟨n, rfl⟩ := evS_surj X g
      rw [hom_ev] at hg
      exact Subtype.ext ((h n.1 n.2).mpr hg)
  refine Equiv.ofBijective (fun f => ⟨fun i => f.1 ⟨X i, Subgroup.subset_closure ⟨i, rfl⟩⟩,
    (key f.1).mp f.2⟩) ⟨?_, ?_⟩
  · rintro ⟨f, hf⟩ ⟨f', hf'⟩ h
    have h' := congrArg Subtype.val h
    apply Subtype.ext
    ext1 g
    obtain ⟨n, rfl⟩ := evS_surj X g
    change f _ = f' _
    rw [hom_ev, hom_ev]
    exact congrArg (fun Y => ev Y n.1) h'
  · rintro ⟨Y, hY⟩
    have hker : (evS X).ker ≤ ((ev Y).comp (S ι).subtype).ker := by
      intro n hn
      exact (hY n.1 n.2).mp (congrArg Subtype.val (MonoidHom.mem_ker.mp hn))
    let f := (evS X).liftOfSurjective (evS_surj X) ⟨_, hker⟩
    have hf : (fun i => f ⟨X i, Subgroup.subset_closure ⟨i, rfl⟩⟩) = Y := by
      ext1 i
      have := (evS X).liftOfRightInverse_comp_apply _
        (Function.rightInverse_surjInv (evS_surj X)) ⟨_, hker⟩ ⟨gen i, gen_mem i⟩
      have h1 : evS X ⟨gen i, gen_mem i⟩ = ⟨X i, Subgroup.subset_closure ⟨i, rfl⟩⟩ :=
        Subtype.ext (ev_gen X i)
      rw [h1] at this
      exact this.trans (ev_gen Y i)
    refine ⟨⟨f, (key f).mpr (by rw [hf]; exact hY)⟩, Subtype.ext hf⟩

end K1920
