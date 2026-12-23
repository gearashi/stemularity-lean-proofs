module

public import Mathlib

@[expose] public section

/-!
# Powers modulo commutators in characteristic `p`

For an algebra `A` over a field `k` of characteristic `p` let `T A` be the span of all commutators.
Then `(x + y) ^ p ≡ x ^ p + y ^ p` modulo `T A`, and `T A` is closed under `p`-th powers (Brauer).
-/

namespace BrauerBound

open Finset

/-- A sum of an invariant function over a finite set with an action of a `p`-group, in a group of
exponent `p`, is the sum over the fixed points. -/
theorem sum_eq_sum_fixedPoints {P X M : Type*} [Group P] [MulAction P X] [Fintype X]
    [AddCommMonoid M] {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P) (hM : ∀ m : M, p • m = 0)
    (F : X → M) (hF : ∀ (g : P) x, F (g • x) = F x) [Fintype (MulAction.fixedPoints P X)] :
    ∑ x, F x = ∑ x : MulAction.fixedPoints P X, F x := by
  classical
  have hmod : ∀ (v : M) {a b : ℕ}, a ≡ b [MOD p] → a • v = b • v := by
    intro v a b h
    have hred : ∀ c : ℕ, c • v = (c % p) • v := by
      intro c
      conv_lhs => rw [← Nat.div_add_mod c p, add_nsmul, mul_nsmul, hM, nsmul_zero, zero_add]
    rw [hred a, hred b, h]
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image F) (g := F)
      (fun x _ => mem_image_of_mem _ (mem_univ x)),
    ← sum_fiberwise_of_maps_to (s := (univ : Finset (MulAction.fixedPoints P X)))
      (t := univ.image F) (g := fun x => F x) (fun x _ => mem_image_of_mem _ (mem_univ _))]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_congr rfl (g := fun _ => v) (fun x hx => (mem_filter.mp hx).2),
    sum_congr rfl (s₁ := univ.filter fun x : MulAction.fixedPoints P X => F x = v)
      (g := fun _ => v) (fun x hx => (mem_filter.mp hx).2), sum_const, sum_const]
  apply hmod
  let S : SubMulAction P X := ⟨{x | F x = v}, fun g x hx => (hF g x).trans hx⟩
  have h := hP.card_modEq_card_fixedPoints S
  have e1 : Nat.card S = (univ.filter fun x => F x = v).card := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x =>
      ⟨fun h => mem_filter.mpr ⟨mem_univ _, h⟩, fun h => (mem_filter.mp h).2⟩)
  have e2 : Nat.card (MulAction.fixedPoints P S) =
      (univ.filter fun x : MulAction.fixedPoints P X => F x = v).card := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr ⟨fun x => ⟨⟨x.1.1, fun g => congrArg Subtype.val (x.2 g)⟩, ?_⟩,
      fun x => ⟨⟨x.1.1, (mem_filter.mp x.2).2⟩, fun g => Subtype.ext (x.1.2 g)⟩, ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_univ _, x.1.2⟩
    · intro x; rfl
    · intro x; rfl
  rwa [e1, e2] at h

variable (k : Type*) [Field k] (A : Type*) [Ring A] [Algebra k A]

/-- The span of the commutators. -/
def T : Submodule k A := Submodule.span k {z | ∃ x y : A, z = x * y - y * x}

variable {A}

theorem comm_mem (x y : A) : x * y - y * x ∈ T k A := Submodule.subset_span ⟨x, y, rfl⟩

/-- The product of a word in two letters. -/
def wd (z : Bool → A) {n : ℕ} (f : Fin n → Bool) : A := (List.ofFn fun i => z (f i)).prod

theorem pow_eq_sum_wd (z : Bool → A) (n : ℕ) : (z true + z false) ^ n = ∑ f : Fin n → Bool, wd z f := by
  induction n with
  | zero => simp [wd]
  | succ n ih =>
    rw [pow_succ', ih, ← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool, add_mul, mul_sum, mul_sum]
    congr 1 <;> refine sum_congr rfl fun f _ => ?_ <;>
      simp [wd, Fin.consEquiv, List.ofFn_succ]

theorem wd_rotate (z : Bool → A) {n : ℕ} (f : Fin (n + 1) → Bool) :
    wd z (fun i => f (i + 1)) - wd z f ∈ T k A := by
  have h1 : wd z f = z (f 0) * (List.ofFn fun i : Fin n => z (f i.succ)).prod := by
    simp [wd, List.ofFn_succ]
  have h2 : wd z (fun i => f (i + 1)) = (List.ofFn fun i : Fin n => z (f i.succ)).prod * z (f 0) := by
    unfold wd
    rw [List.ofFn_succ_last, List.prod_append]
    simp
  rw [h1, h2]
  exact comm_mem k _ _

variable {k} {p : ℕ} [Fact p.Prime] [CharP k p]

omit [Fact p.Prime] in
include k in
theorem p_nsmul (x : A) : p • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero, zero_smul]

open scoped Fin.CommRing in
theorem add_pow_mem (x y : A) : (x + y) ^ p - (x ^ p + y ^ p) ∈ T k A := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.sub_add_cancel (Fact.out : p.Prime).one_le).symm⟩
  let z : Bool → A := fun b => cond b x y
  let σ : Equiv.Perm (Fin (m + 1) → Bool) := (finRotate (m + 1)).arrowCongr (Equiv.refl Bool) |>.symm
  have hσ : ∀ f i, σ f i = f (i + 1) := by
    intro f i; simp [σ, Equiv.arrowCongr]
  have hσk : ∀ (n : ℕ) f i, (σ ^ n) f i = f (i + (n : Fin (m + 1))) := by
    intro n
    induction n with
    | zero => intro f i; simp
    | succ n ih =>
      intro f i
      rw [pow_succ', Equiv.Perm.mul_apply, hσ, ih]
      congr 1
      push_cast
      ring
  have hσp : σ ^ p = 1 := by
    ext f i
    rw [hσk, hm]
    simp
  have hP : IsPGroup p (Subgroup.zpowers σ) := by
    rintro ⟨g, n, rfl⟩
    refine ⟨1, Subtype.ext ?_⟩
    simp only [pow_one, SubmonoidClass.coe_pow, OneMemClass.coe_one]
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hσp, one_zpow]
  let F : (Fin (m + 1) → Bool) → A ⧸ T k A := fun f => Submodule.Quotient.mk (wd z f)
  have hF1 : ∀ f, F (σ f) = F f := by
    intro f
    refine (Submodule.Quotient.eq _).mpr ?_
    have : σ f = fun i => f (i + 1) := funext (hσ f)
    rw [this]
    exact wd_rotate k z f
  have hF : ∀ (g : Subgroup.zpowers σ) f, F (g • f) = F f := by
    rintro ⟨g, n, rfl⟩ f
    change F ((σ ^ n) f) = F f
    induction n generalizing f with
    | zero => simp
    | succ n ih => rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hF1]
    | pred n ih =>
      have := hF1 ((σ ^ (-(n : ℤ) - 1)) f)
      rw [← this, ← Equiv.Perm.mul_apply, ← zpow_one_add]
      rw [show (1 : ℤ) + (-(n : ℤ) - 1) = -n by ring]
      exact ih f
  have hM : ∀ q : A ⧸ T k A, p • q = 0 := by
    intro q
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← Submodule.Quotient.mk_smul, p_nsmul (k := k), Submodule.Quotient.mk_zero]
  have : Fintype (MulAction.fixedPoints (Subgroup.zpowers σ) (Fin (m + 1) → Bool)) := Fintype.ofFinite _
  have key := sum_eq_sum_fixedPoints hP hM F hF
  have hfix : ∀ f : Fin (m + 1) → Bool, f ∈ MulAction.fixedPoints (Subgroup.zpowers σ) _ ↔
      f = (fun _ => true) ∨ f = fun _ => false := by
    intro f
    constructor
    · intro hf
      have h1 : σ f = f := hf ⟨σ, Subgroup.mem_zpowers σ⟩
      have h2 : ∀ i, f i = f 0 := by
        intro i
        have : ∀ n : ℕ, (σ ^ n) f = f := by
          intro n
          induction n with
          | zero => rfl
          | succ n ih => rw [pow_succ, Equiv.Perm.mul_apply, h1, ih]
        have h3 := congrFun (this i) 0
        rw [hσk] at h3
        simpa using h3
      cases h0 : f 0 with
      | true => exact Or.inl (funext fun i => (h2 i).trans h0)
      | false => exact Or.inr (funext fun i => (h2 i).trans h0)
    · intro hf g
      obtain ⟨g, n, rfl⟩ := g
      change (σ ^ n) f = f
      have h1 : σ f = f := by
        rcases hf with rfl | rfl <;> exact funext fun i => hσ _ i
      exact Function.IsFixedPt.perm_zpow h1 n
  have hsum : ∑ f : MulAction.fixedPoints (Subgroup.zpowers σ) (Fin (m + 1) → Bool), F f =
      F (fun _ => true) + F (fun _ => false) := by
    have hne : (fun _ : Fin (m + 1) => true) ≠ fun _ => false := fun h => by
      simpa using congrFun h 0
    rw [← Finset.sum_pair hne]
    refine Finset.sum_subtype _ (fun f => ?_) F |>.symm
    rw [Finset.mem_insert, Finset.mem_singleton, hfix]
  have hw : ∀ b, wd z (fun _ : Fin (m + 1) => b) = z b ^ (m + 1) := by
    intro b; simp [wd, pow_succ']
  refine (Submodule.Quotient.eq _).mp ?_
  have e := pow_eq_sum_wd z (m + 1)
  change (x + y) ^ (m + 1) = _ at e
  have h1 : (Submodule.Quotient.mk ((x + y) ^ p) : A ⧸ T k A) = ∑ f, F f := by
    rw [hm, e]
    exact map_sum (T k A).mkQ _ _
  rw [h1, key, hsum, Submodule.Quotient.mk_add]
  simp only [F, hw, ← hm]
  rfl

theorem pow_mem_T {s : A} (hs : s ∈ T k A) : s ^ p ∈ T k A := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  induction hs using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, y, rfl⟩ := hz
    have h1 := add_pow_mem (k := k) (p := p) (x * y - y * x) (y * x)
    rw [sub_add_cancel] at h1
    have h2 : (x * y) ^ p - (y * x) ^ p ∈ T k A := by
      obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.sub_add_cancel hp).symm⟩
      have h3 : (y * x) ^ p = (y * (x * y) ^ m) * x := by
        rw [hm, pow_succ]
        have : ∀ n : ℕ, (y * x) ^ n * y = y * (x * y) ^ n := by
          intro n
          induction n with
          | zero => simp
          | succ n ih => rw [pow_succ, mul_assoc, mul_assoc, ← mul_assoc _ y, ih, pow_succ, mul_assoc]
        rw [← mul_assoc, this]
      have h4 : (x * y) ^ p = x * (y * (x * y) ^ m) := by rw [hm, pow_succ', mul_assoc]
      rw [h3, h4]; exact comm_mem k _ _
    have : (x * y - y * x) ^ p = ((x * y) ^ p - (y * x) ^ p) -
        ((x * y) ^ p - ((x * y - y * x) ^ p + (y * x) ^ p)) := by abel
    rw [this]
    exact (T k A).sub_mem h2 h1
  | zero => rw [zero_pow hp.ne']; exact zero_mem _
  | add x y _ _ hx hy =>
    have := (T k A).add_mem (add_pow_mem (k := k) (p := p) x y) ((T k A).add_mem hx hy)
    simpa using this
  | smul c x _ hx => rw [smul_pow]; exact (T k A).smul_mem _ hx

variable (k p A) in
/-- The additive map `x ↦ x ^ p` modulo commutators. -/
noncomputable def Fr : A ⧸ T k A →+ A ⧸ T k A :=
  QuotientAddGroup.lift (T k A).toAddSubgroup
    { toFun := fun x => Submodule.Quotient.mk (x ^ p)
      map_zero' := by rw [zero_pow (Fact.out : p.Prime).ne_zero]; rfl
      map_add' := fun x y => (Submodule.Quotient.eq _).mpr (add_pow_mem x y) }
    (fun x hx => (Submodule.Quotient.mk_eq_zero _).mpr (pow_mem_T hx))

theorem Fr_mk (x : A) : Fr k A p (Submodule.Quotient.mk x) = Submodule.Quotient.mk (x ^ p) := rfl

theorem Fr_iterate (n : ℕ) (x : A) :
    (Fr k A p)^[n] (Submodule.Quotient.mk x) = Submodule.Quotient.mk (x ^ p ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, Fr_mk, ← pow_mul, pow_succ]

end BrauerBound

/-!
# Irreducible Brauer characters: at least as many as classes of `p`-regular elements

`brauerChar τ ρ g` is the sum of the lifts `τ lam` of the eigenvalues `lam` of `ρ g`, for a
`p`-regular element `g`.  We show (Brauer) that a finite group with `m` pairwise non-conjugate
`p`-regular elements has at least `m` irreducible `p`-Brauer characters.
-/

namespace BrauerBound

open Finset Matrix

section Wedderburn

variable {k : Type*} [Field k]

theorem matrix_mem_T {n : ℕ} (M : Matrix (Fin n) (Fin n) k) (h : M.trace = 0) :
    M ∈ T k (Matrix (Fin n) (Fin n) k) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : M = 0 := Subsingleton.elim _ _
    rw [this]; exact zero_mem _
  let o : Fin n := ⟨0, hn⟩
  have hoff : ∀ i j, i ≠ j → ∀ c : k, single i j c ∈ T k (Matrix (Fin n) (Fin n) k) := by
    intro i j hij c
    have := comm_mem k (single i i (1 : k)) (single i j c)
    rwa [single_mul_single_same, single_mul_single_of_ne _ _ _ _ hij.symm, sub_zero, one_mul] at this
  have hdiag : ∀ i, ∀ c : k, single i i c - single o o c ∈ T k (Matrix (Fin n) (Fin n) k) := by
    intro i c
    have := comm_mem k (single i o c) (single o i (1 : k))
    rwa [single_mul_single_same, single_mul_single_same, mul_one, one_mul] at this
  have e : M = ∑ i, ∑ j, (single i j (M i j) - if i = j then single o o (M i i) else 0) := by
    simp only [sum_sub_distrib]
    rw [← matrix_eq_sum_single M]
    have : ∑ i, ∑ j, (if i = j then single o o (M i i) else (0 : Matrix (Fin n) (Fin n) k)) = 0 := by
      simp only [sum_ite_eq, mem_univ, ite_true]
      have h1 := map_sum (singleAddMonoidHom (α := k) o o) (fun i => M i i) univ
      refine h1.symm.trans ?_
      change single o o (M.trace) = 0
      rw [h, single_zero]
    rw [this, sub_zero]
  rw [e]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl]; exact hdiag _ _
  · rw [ite_eq_right hij, sub_zero]; exact hoff _ _ hij _

/-- An element of a finite-dimensional algebra whose trace vanishes in every full matrix quotient
is a sum of commutators plus an element of the radical. -/
theorem exists_sub_mem_jacobson [IsAlgClosed k] {A : Type*} [Ring A] [Algebra k A]
    [FiniteDimensional k A] (a : A)
    (h : ∀ (n : ℕ) (π : A →ₐ[k] Matrix (Fin n) (Fin n) k), 0 < n → Function.Surjective π →
      (π a).trace = 0) : ∃ s ∈ T k A, a - s ∈ Ring.jacobson A := by
  classical
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  have : IsSemisimpleRing (A ⧸ Ring.jacobson A) := IsSemiprimaryRing.isSemisimpleRing
  have : FiniteDimensional k (A ⧸ Ring.jacobson A) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ k (Ring.jacobson A)).toLinearMap
      (Ideal.Quotient.mkₐ_surjective k _)
  obtain ⟨n, d, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k (A ⧸ Ring.jacobson A)
  let ψ : A →ₐ[k] (Π i, Matrix (Fin (d i)) (Fin (d i)) k) :=
    e.toAlgHom.comp (Ideal.Quotient.mkₐ k (Ring.jacobson A))
  have hψ : Function.Surjective ψ := e.surjective.comp (Ideal.Quotient.mkₐ_surjective k _)
  have hker : ∀ x, ψ x = 0 → x ∈ Ring.jacobson A := by
    intro x hx
    have : Ideal.Quotient.mkₐ k (Ring.jacobson A) x = 0 := e.injective (by rw [map_zero]; exact hx)
    exact Ideal.Quotient.eq_zero_iff_mem.mp this
  -- commutators of the product lift
  have hT : ∀ i (M : Matrix (Fin (d i)) (Fin (d i)) k), M ∈ T k (Matrix (Fin (d i)) (Fin (d i)) k) →
      ∃ s ∈ T k A, ψ s = Pi.single i M := by
    intro i M hM
    induction hM using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, y, rfl⟩ := hz
      obtain ⟨x', hx'⟩ := hψ (Pi.single i x)
      obtain ⟨y', hy'⟩ := hψ (Pi.single i y)
      refine ⟨_, comm_mem k x' y', ?_⟩
      rw [map_sub, map_mul, map_mul, hx', hy', ← Pi.single_mul, ← Pi.single_mul, ← Pi.single_sub]
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨s, hs, hs'⟩ := hx
      obtain ⟨t, ht, ht'⟩ := hy
      exact ⟨s + t, add_mem hs ht, by rw [map_add, hs', ht', Pi.single_add]⟩
    | smul c x _ hx =>
      obtain ⟨s, hs, hs'⟩ := hx
      exact ⟨c • s, (T k A).smul_mem c hs, by rw [map_smul, hs', Pi.single_smul]⟩
  have hi : ∀ i, ∃ s ∈ T k A, ψ s = Pi.single i (ψ a i) := by
    intro i
    refine hT i _ (matrix_mem_T _ ?_)
    exact h (d i) ((Pi.evalAlgHom k _ i).comp ψ) (Nat.pos_of_ne_zero (hd i).out)
      ((Function.surjective_eval i).comp hψ)
  choose s hs hs' using hi
  refine ⟨∑ i, s i, sum_mem fun i _ => hs i, hker _ ?_⟩
  rw [map_sub, map_sum, sum_congr rfl fun i _ => hs' i, Finset.univ_sum_single, sub_self]

end Wedderburn

section Group

open scoped MonoidAlgebra

variable {k : Type*} [Field k] {G : Type*} [Group G]

/-- The representation given by a full matrix quotient of the group algebra. -/
noncomputable def repOf {n : ℕ} (π : k[G] →ₐ[k] Matrix (Fin n) (Fin n) k) :
    Representation k G (Fin n → k) :=
  ((Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) k ≃ₐ[k] _).toAlgHom.comp π).toMonoidHom.comp
    (MonoidAlgebra.of k G)

theorem repOf_apply {n : ℕ} (π : k[G] →ₐ[k] Matrix (Fin n) (Fin n) k) (g : G) :
    repOf π g = Matrix.toLin' (π (MonoidAlgebra.of k G g)) := rfl

theorem repOf_irreducible {n : ℕ} (hn : 0 < n) (π : k[G] →ₐ[k] Matrix (Fin n) (Fin n) k)
    (hπ : Function.Surjective π) : (repOf π).IsIrreducible := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hinv : ∀ (σ : Subrepresentation (repOf π)) (x : k[G]) (v : Fin n → k), v ∈ σ.toSubmodule →
      (π x).mulVec v ∈ σ.toSubmodule := by
    intro σ x v hv
    induction x using MonoidAlgebra.induction_on with
    | of g => exact σ.apply_mem_toSubmodule g hv
    | add x y hx hy => rw [map_add, add_mulVec]; exact add_mem hx hy
    | smul c x hx => rw [map_smul, smul_mulVec]; exact σ.toSubmodule.smul_mem c hx
  refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := ?_ }
  · intro h
    have h1 := congrArg Subrepresentation.toSubmodule h
    have h2 : (⊥ : Submodule k (Fin n → k)) = ⊤ := h1
    exact bot_ne_top h2
  · intro σ
    by_cases hσ : σ.toSubmodule = ⊥
    · left; exact Subrepresentation.toSubmodule_injective hσ
    · right
      apply Subrepresentation.toSubmodule_injective
      change σ.toSubmodule = ⊤
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hσ
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hv0
      rw [eq_top_iff]
      intro w _
      obtain ⟨x, hx⟩ := hπ (Matrix.vecMulVec w (Pi.single j (v j)⁻¹))
      have := hinv σ x v hv
      rw [hx, Matrix.vecMulVec_mulVec] at this
      have hone : (Pi.single j (v j)⁻¹ : Fin n → k) ⬝ᵥ v = 1 := by
        rw [single_dotProduct]; exact inv_mul_cancel₀ hj
      rw [hone] at this
      simpa using this

theorem trace_repOf {n : ℕ} (π : k[G] →ₐ[k] Matrix (Fin n) (Fin n) k) {ι : Type*} (s : Finset ι)
    (c : ι → k) (g : ι → G) :
    (π (∑ i ∈ s, c i • MonoidAlgebra.of k G (g i))).trace =
      ∑ i ∈ s, c i * LinearMap.trace k _ (repOf π (g i)) := by
  rw [map_sum, trace_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, trace_smul, repOf_apply, Matrix.trace_toLin'_eq, smul_eq_mul]

open Classical in
/-- Sum of the coefficients over the conjugacy class of `g`. -/
noncomputable def clsSum (k : Type*) [Field k] (g : G) : k[G] →ₗ[k] k :=
  (Finsupp.linearCombination k (fun x : G => if IsConj g x then (1 : k) else 0)).comp
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

theorem clsSum_of (g x : G) [Decidable (IsConj g x)] :
    clsSum k g (MonoidAlgebra.of k G x) = if IsConj g x then 1 else 0 := by
  classical
  unfold clsSum
  rw [MonoidAlgebra.of_apply]
  change Finsupp.linearCombination k _ (Finsupp.single x (1 : k)) = _
  rw [Finsupp.linearCombination_single, one_smul]
  congr

theorem isConj_mul_comm (x y : G) : IsConj (x * y) (y * x) :=
  isConj_iff.mpr ⟨y, by group⟩

theorem clsSum_comm (g : G) (x y : k[G]) : clsSum k g (x * y) = clsSum k g (y * x) := by
  classical
  induction x using MonoidAlgebra.induction_on with
  | of a =>
    induction y using MonoidAlgebra.induction_on with
    | of b =>
      rw [← map_mul, ← map_mul, clsSum_of, clsSum_of]
      have : IsConj g (a * b) ↔ IsConj g (b * a) :=
        ⟨fun h => h.trans (isConj_mul_comm a b), fun h => h.trans (isConj_mul_comm b a)⟩
      simp only [this]
    | add x y hx hy => rw [mul_add, add_mul, map_add, map_add, hx, hy]
    | smul c x hx => rw [mul_smul_comm, smul_mul_assoc, map_smul, map_smul, hx]
  | add x y' hx hy => rw [mul_add, add_mul, map_add, map_add, hx, hy]
  | smul c x hx => rw [mul_smul_comm, smul_mul_assoc, map_smul, map_smul, hx]

theorem clsSum_T (g : G) {s : k[G]} (hs : s ∈ T k k[G]) : clsSum k g s = 0 := by
  have : T k k[G] ≤ LinearMap.ker (clsSum k g) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, y, rfl⟩
    change clsSum k g (x * y - y * x) = 0
    rw [map_sub, clsSum_comm, sub_self]
  exact this hs

/-- Traces of the irreducible representations separate `p`-regular classes. -/
theorem coeff_eq_zero [IsAlgClosed k] [Finite G] {p : ℕ} [Fact p.Prime] [CharP k p] {m : ℕ}
    (g : Fin m → G) (hg : ∀ i, (orderOf (g i)).Coprime p) (hc : ∀ i j, i ≠ j → ¬ IsConj (g i) (g j))
    (c : Fin m → k)
    (h : ∀ (n : ℕ) (ρ : Representation k G (Fin n → k)), ρ.IsIrreducible →
      ∑ i, c i * LinearMap.trace k _ (ρ (g i)) = 0) : c = 0 := by
  classical
  set a : k[G] := ∑ i, c i • MonoidAlgebra.of k G (g i) with ha
  have : FiniteDimensional k k[G] :=
    Module.Finite.equiv (MonoidAlgebra.coeffLinearEquiv (M := G) (S := k) k).symm
  obtain ⟨s, hs, hj⟩ := exists_sub_mem_jacobson (k := k) a (fun n π hn hπ => by
    rw [ha, trace_repOf]; exact h n _ (repOf_irreducible hn π hπ))
  have : IsArtinianRing k[G] := IsArtinianRing.of_finite k k[G]
  obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson k[G]
  -- a large power of `p` that fixes all the `g i`
  let e : ℕ := ∏ i, orderOf (g i)
  have he0 : 0 < e := Finset.prod_pos fun i _ => orderOf_pos (g i)
  have hecop : p.Coprime e := Nat.Coprime.prod_right fun i _ => (hg i).symm
  let t : ℕ := Nat.totient e * (N + 1)
  have ht : p ^ t ≡ 1 [MOD e] := by
    have := (Nat.ModEq.pow_totient hecop).pow (N + 1)
    rwa [one_pow, ← pow_mul] at this
  have hfix : ∀ i, g i ^ p ^ t = g i := by
    intro i
    have h1 : p ^ t ≡ 1 [MOD orderOf (g i)] := ht.of_dvd (Finset.dvd_prod_of_mem (fun i => orderOf (g i)) (mem_univ i))
    have := pow_eq_pow_iff_modEq.mpr h1
    rwa [pow_one] at this
  have hNt : N ≤ p ^ t := by
    have h1 : N < p ^ N := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
    have h2 : N ≤ t := (Nat.le_succ N).trans (Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr he0))
    exact h1.le.trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos h2)
  have hj0 : (a - s) ^ p ^ t = 0 := by
    have h1 : (a - s) ^ N ∈ (Ring.jacobson k[G]) ^ N := Ideal.pow_mem_pow hj N
    rw [hN] at h1
    have h2 : (a - s) ^ N = 0 := by simpa using h1
    exact pow_eq_zero_of_le hNt h2
  have key : (Submodule.Quotient.mk (a ^ p ^ t) : k[G] ⧸ T k k[G]) = 0 := by
    rw [← Fr_iterate (k := k) (p := p)]
    have h1 : (Submodule.Quotient.mk a : k[G] ⧸ T k k[G]) = Submodule.Quotient.mk (a - s) := by
      refine (Submodule.Quotient.eq _).mpr ?_
      rwa [sub_sub_cancel]
    rw [h1, Fr_iterate, hj0]; rfl
  have key2 : (Submodule.Quotient.mk (a ^ p ^ t) : k[G] ⧸ T k k[G]) =
      Submodule.Quotient.mk (∑ i, c i ^ p ^ t • MonoidAlgebra.of k G (g i)) := by
    rw [← Fr_iterate (k := k) (p := p), ha]
    have h1 : ∀ x : Fin m → k[G], (Submodule.Quotient.mk (∑ i, x i) : k[G] ⧸ T k k[G]) =
        ∑ i, Submodule.Quotient.mk (x i) := fun x => map_sum (T k k[G]).mkQ _ _
    have h2 : ∀ (n : ℕ) (y : Fin m → k[G] ⧸ T k k[G]),
        (Fr k k[G] p)^[n] (∑ i, y i) = ∑ i, (Fr k k[G] p)^[n] (y i) := by
      intro n y
      induction n with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sum]
    rw [h1, h1, h2]
    refine sum_congr rfl fun i _ => ?_
    rw [Fr_iterate, smul_pow, ← map_pow, hfix]
  rw [key2] at key
  have hT := (Submodule.Quotient.mk_eq_zero _).mp key
  funext i
  have h1 := clsSum_T (g i) hT
  rw [map_sum, Finset.sum_eq_single i] at h1
  · rw [map_smul, clsSum_of, ite_eq_left (IsConj.refl _), smul_eq_mul, mul_one] at h1
    exact pow_eq_zero_iff (pow_pos (Fact.out : p.Prime).pos t).ne' |>.mp h1
  · intro j _ hji
    rw [map_smul, clsSum_of, ite_eq_right (hc i j hji.symm), smul_zero]
  · intro h; exact absurd (mem_univ i) h

/-- The `p`-Brauer character of a representation over a field `k` of characteristic `p`: its value at
a `p`-regular element is the sum of the lifts (by `τ`) of the eigenvalues, with multiplicity. -/
noncomputable def brauerChar (p : ℕ) {R : Type*} [CommRing R] (τ : k → R) {W : Type*}
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G W) : {g : G // (orderOf g).Coprime p} → R :=
  fun g => ((ρ g.1).charpoly.roots.map τ).sum

variable (G) in
/-- The set of irreducible `p`-Brauer characters, for a lift `τ : k → R` of the eigenvalues. -/
def IBrLift (p : ℕ) {R : Type*} [CommRing R] (τ : k → R) :
    Set ({g : G // (orderOf g).Coprime p} → R) :=
  {φ | ∃ (n : ℕ) (ρ : Representation k G (Fin n → k)), ρ.IsIrreducible ∧ φ = brauerChar p τ ρ}

/-- **Brauer**: at least as many irreducible `p`-Brauer characters as classes of `p`-regular
elements. -/
theorem card_le_IBrLift [IsAlgClosed k] [Finite G] {p : ℕ} [Fact p.Prime] [CharP k p]
    {R : Type*} [CommRing R] (red : R →+* k) (τ : k → R) (hτ : ∀ x, red (τ x) = x) {m : ℕ}
    (g : Fin m → G) (hg : ∀ i, (orderOf (g i)).Coprime p)
    (hc : ∀ i j, i ≠ j → ¬ IsConj (g i) (g j)) : (m : ℕ∞) ≤ (IBrLift G p τ).encard := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  have hfin : (IBrLift G p τ).Finite := Set.finite_of_encard_le_coe hlt.le
  let Φ : ({g : G // (orderOf g).Coprime p} → R) → (Fin m → k) := fun φ i => red (φ ⟨g i, hg i⟩)
  have hΦ : ∀ (n : ℕ) (ρ : Representation k G (Fin n → k)) i,
      Φ (brauerChar p τ ρ) i = LinearMap.trace k _ (ρ (g i)) := by
    intro n ρ i
    change red (((ρ (g i)).charpoly.roots.map τ).sum) = _
    rw [map_multiset_sum, Multiset.map_map,
      Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
    congr 1
    conv_rhs => rw [← Multiset.map_id ((ρ (g i)).charpoly.roots)]
    exact Multiset.map_congr rfl fun x _ => hτ x
  let S : Finset (Fin m → k) := hfin.toFinset.image Φ
  have hcard : S.card < m := by
    have h1 : S.card ≤ hfin.toFinset.card := Finset.card_image_le
    have h2 : (hfin.toFinset.card : ℕ∞) < m := by rwa [← hfin.encard_eq_coe_toFinset_card]
    exact h1.trans_lt (by exact_mod_cast h2)
  have hne : Submodule.span k (S : Set (Fin m → k)) < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop => ?_
    have h1 := finrank_span_finset_le_card (R := k) S
    unfold Set.finrank at h1
    rw [htop, finrank_top, Module.finrank_fin_fun] at h1
    omega
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ hne
  let c : Fin m → k := fun i => f (Pi.single i 1)
  have hfc : ∀ v, f v = ∑ i, c i * v i := by
    intro v
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    have : (Pi.single i (v i) : Fin m → k) = v i • Pi.single i 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  have hc0 : c = 0 := by
    refine coeff_eq_zero (p := p) g hg hc c fun n ρ hρ => ?_
    have h1 : Φ (brauerChar p τ ρ) ∈ Submodule.span k (S : Set (Fin m → k)) := by
      refine Submodule.subset_span ?_
      refine Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ?_)
      exact hfin.mem_toFinset.mpr ⟨n, ρ, hρ, rfl⟩
    have h2 : f (Φ (brauerChar p τ ρ)) = 0 := hf h1
    rw [hfc] at h2
    simpa only [hΦ] using h2
  apply hf0
  ext v
  simp [hfc, hc0]

end Group

end BrauerBound
