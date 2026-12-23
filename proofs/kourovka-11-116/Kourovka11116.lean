/-
Kourovka Notebook, Problem 11.116 (L. N. Shevrin, 11th issue, 1990), in its literal wording.

  "The dimension of a partially ordered set ⟨P, ≤⟩ is, by definition, the least cardinal number δ
  such that the relation ≤ is an intersection of δ relations of linear order on P. Is it true that,
  for any Chernikov group which does not contain a direct product of two quasicyclic groups over the
  same prime number, the subgroup lattice has finite dimension? Expected answer: yes."

This file proves the answer yes. It does not use the proof in facebookresearch/atlas-lean. The idea
(two endpoints per prime per coset, so at most `2 * r * m` linear orders) is that of M. Kinyon and
J. Urban, "Results on problems from the Kourovka Notebook", version 4, 19 September 2026,
Section 3.9.

Only Mathlib is imported.
-/
module

public import Mathlib

@[expose] public section

open Cardinal

universe u v

namespace Kourovka11116

/-! ## The definitions in the question -/

/-- The order relation of `P` is the intersection of `δ` linear orders on the set `P`. -/
def IsIntersectionOf (P : Type u) [PartialOrder P] (δ : Cardinal.{u}) : Prop :=
  ∃ (ι : Type u) (L : ι → LinearOrder P), #ι = δ ∧ ∀ x y : P, x ≤ y ↔ ∀ i, (L i).le x y

/-- `δ` is the dimension of `P`: the least cardinal number such that the order relation is an
intersection of `δ` linear orders. -/
def HasDimension (P : Type u) [PartialOrder P] (δ : Cardinal.{u}) : Prop :=
  IsLeast {δ : Cardinal.{u} | IsIntersectionOf P δ} δ

/-- The dimension of `P` exists and is a natural number. -/
def HasFiniteDimension (P : Type u) [PartialOrder P] : Prop :=
  ∃ n : ℕ, HasDimension P (n : Cardinal.{u})

/-- The quasicyclic group `C_{p^∞}`: the elements of `ℚ/ℤ` killed by some power of `p`. -/
def Quasicyclic (p : ℕ) : AddSubgroup (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) where
  carrier := {x | ∃ n : ℕ, p ^ n • x = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    rw [smul_add, pow_add, mul_smul, mul_smul, hn, smul_zero, add_zero, smul_comm, hm, smul_zero]
  neg_mem' := by
    rintro a ⟨m, hm⟩
    exact ⟨m, by rw [smul_neg, hm, neg_zero]⟩

/-- A Chernikov group: an extension of a direct product of finitely many quasicyclic groups by a
finite group (no factors at all gives the finite groups). -/
def IsChernikov (G : Type u) [Group G] : Prop :=
  ∃ N : Subgroup G, N.Normal ∧ Finite (G ⧸ N) ∧
    ∃ (r : ℕ) (p : Fin r → ℕ), (∀ i, (p i).Prime) ∧
      Nonempty (N ≃* Multiplicative (∀ i, Quasicyclic (p i)))

/-- `G` contains a direct product of two quasicyclic groups over the same prime number. -/
def ContainsSquare (G : Type u) [Group G] : Prop :=
  ∃ p : ℕ, p.Prime ∧
    ∃ f : Multiplicative (Quasicyclic p × Quasicyclic p) →* G, Function.Injective f

/-! ## Dimension from coordinates -/

/-- If `P` embeds in a product of chains indexed by `ι`, its order is the intersection of `#ι`
linear orders. -/
theorem isIntersectionOf_of_coordinates {P : Type u} [PartialOrder P] {ι : Type u}
    {C : ι → Type v} [∀ i, LinearOrder (C i)] (f : ∀ i, P → C i)
    (hf : ∀ x y, x ≤ y ↔ ∀ i, f i x ≤ f i y) : IsIntersectionOf P #ι := by
  classical
  refine ⟨ι, fun i => LinearOrder.lift' (fun x => toLex (f i x, toLinearExtension x)) ?_, rfl, ?_⟩
  · intro x y h
    exact congrArg (fun z => (ofLex z).2) h
  · intro x y
    constructor
    · intro h i
      change toLex (f i x, toLinearExtension x) ≤ toLex (f i y, toLinearExtension y)
      rw [Prod.Lex.toLex_le_toLex]
      rcases ((hf x y).1 h i).lt_or_eq with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨h1, toLinearExtension.monotone h⟩
    · intro h
      rw [hf]
      intro i
      have h2 := h i
      change toLex (f i x, toLinearExtension x) ≤ toLex (f i y, toLinearExtension y) at h2
      rw [Prod.Lex.toLex_le_toLex] at h2
      rcases h2 with h1 | h1
      exacts [h1.le, h1.1.le]

/-- An intersection of `n` linear orders gives a least such number, at most `n`. -/
theorem exists_dimension {P : Type u} [PartialOrder P] {n : ℕ}
    (h : IsIntersectionOf P (n : Cardinal.{u})) :
    ∃ m : ℕ, m ≤ n ∧ HasDimension P (m : Cardinal.{u}) := by
  classical
  have hex : ∃ m : ℕ, IsIntersectionOf P (m : Cardinal.{u}) := ⟨n, h⟩
  refine ⟨Nat.find hex, Nat.find_min' hex h, Nat.find_spec hex, ?_⟩
  intro δ hδ
  rcases lt_or_ge δ ℵ₀ with hlt | hge
  · obtain ⟨k, rfl⟩ := Cardinal.lt_aleph0.1 hlt
    exact_mod_cast Nat.find_min' hex hδ
  · exact (Cardinal.natCast_lt_aleph0).le.trans hge

/-! ## Quasicyclic groups -/

theorem quasicyclic_primary (p : ℕ) (x : Quasicyclic p) : ∃ n : ℕ, p ^ n • x = 0 := by
  obtain ⟨n, hn⟩ := x.2
  exact ⟨n, Subtype.ext (by simpa using hn)⟩

/-- Two elements of `C_{p^∞}` are multiples of a common element of `p`-power order. -/
theorem quasicyclic_common {p : ℕ} (hp : p.Prime) (a b : Quasicyclic p) :
    ∃ (N : ℕ) (z : Quasicyclic p) (i j : ℤ), p ^ N • z = 0 ∧ i • z = a ∧ j • z = b := by
  obtain ⟨⟨a⟩, m, hm⟩ := a
  obtain ⟨⟨b⟩, n, hn⟩ := b
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  change p ^ m • (QuotientAddGroup.mk a : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) = 0 at hm
  change p ^ n • (QuotientAddGroup.mk b : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) = 0 at hn
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_zmultiples_iff] at hm hn
  obtain ⟨i, hi⟩ := hm
  obtain ⟨j, hj⟩ := hn
  have hz : p ^ (m + n) •
      (QuotientAddGroup.mk (1 / (p : ℚ) ^ (m + n)) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) = 0 := by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_zmultiples_iff]
    refine ⟨1, ?_⟩
    simp only [nsmul_eq_mul, Nat.cast_pow, one_smul]
    field_simp
  refine ⟨m + n, ⟨_, m + n, hz⟩, i * p ^ n, j * p ^ m, Subtype.ext hz, Subtype.ext ?_,
    Subtype.ext ?_⟩
  · change (i * (p : ℤ) ^ n) • (QuotientAddGroup.mk (1 / (p : ℚ) ^ (m + n)) :
      ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) = QuotientAddGroup.mk a
    rw [← QuotientAddGroup.mk_zsmul]
    congr 1
    simp only [zsmul_eq_mul, mul_one, nsmul_eq_mul, Nat.cast_pow] at hi ⊢
    push_cast
    rw [hi, pow_add]
    field_simp
  · change (j * (p : ℤ) ^ m) • (QuotientAddGroup.mk (1 / (p : ℚ) ^ (m + n)) :
      ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) = QuotientAddGroup.mk b
    rw [← QuotientAddGroup.mk_zsmul]
    congr 1
    simp only [zsmul_eq_mul, mul_one, nsmul_eq_mul, Nat.cast_pow] at hj ⊢
    push_cast
    rw [hj, pow_add]
    field_simp

/-- In a `p`-power cyclic group, one of two multiples of the generator is a multiple of the
other. -/
theorem multiple_or_multiple {C : Type*} [AddCommGroup C] {p : ℕ} (hp : p.Prime) {N : ℕ} {z : C}
    (hz : p ^ N • z = 0) (i j : ℤ) :
    (∃ k : ℤ, j • z = k • i • z) ∨ ∃ k : ℤ, i • z = k • j • z := by
  have key : ∀ (i j : ℤ) (u v : ℕ), Int.gcd i ((p ^ N : ℕ) : ℤ) = p ^ u →
      Int.gcd j ((p ^ N : ℕ) : ℤ) = p ^ v → u ≤ v → ∃ k : ℤ, j • z = k • i • z := by
    intro i j u v hu hv huv
    have h1 : ((p ^ u : ℕ) : ℤ) ∣ j := by
      have h2 : ((p ^ u : ℕ) : ℤ) ∣ ((p ^ v : ℕ) : ℤ) := by
        exact_mod_cast pow_dvd_pow p huv
      exact h2.trans (hv ▸ Int.gcd_dvd_left j _)
    obtain ⟨c, hc⟩ := h1
    have hb := Int.gcd_eq_gcd_ab i ((p ^ N : ℕ) : ℤ)
    rw [hu] at hb
    refine ⟨c * Int.gcdA i ((p ^ N : ℕ) : ℤ), ?_⟩
    have hz' : ((p ^ N : ℕ) : ℤ) • z = 0 := by rw [natCast_zsmul]; exact hz
    rw [hc, hb, ← mul_smul]
    have : (i * Int.gcdA i ((p ^ N : ℕ) : ℤ) + ((p ^ N : ℕ) : ℤ) *
        Int.gcdB i ((p ^ N : ℕ) : ℤ)) * c = c * Int.gcdA i ((p ^ N : ℕ) : ℤ) * i +
        (c * Int.gcdB i ((p ^ N : ℕ) : ℤ)) * ((p ^ N : ℕ) : ℤ) := by ring
    rw [this, add_smul, mul_smul (c * Int.gcdB i ((p ^ N : ℕ) : ℤ)), hz', smul_zero, add_zero]
  have hd : ∀ i : ℤ, ∃ u, Int.gcd i ((p ^ N : ℕ) : ℤ) = p ^ u := by
    intro i
    have h1 : Int.gcd i ((p ^ N : ℕ) : ℤ) ∣ p ^ N := by
      have := Int.gcd_dvd_right i ((p ^ N : ℕ) : ℤ)
      exact_mod_cast this
    obtain ⟨u, _, hu⟩ := (Nat.dvd_prime_pow hp).1 h1
    exact ⟨u, hu⟩
  obtain ⟨u, hu⟩ := hd i
  obtain ⟨v, hv⟩ := hd j
  rcases le_total u v with h | h
  · exact Or.inl (key i j u v hu hv h)
  · exact Or.inr (key j i v u hv hu h)

/-- An element outside a subgroup `H` of `C_{p^∞}` has every element of `H` among its multiples by
multiples of `p`. -/
theorem multiple_of_not_mem {p : ℕ} (hp : p.Prime) (H : AddSubgroup (Quasicyclic p))
    {x h : Quasicyclic p} (hx : x ∉ H) (hh : h ∈ H) : ∃ k : ℤ, h = (k * p) • x := by
  obtain ⟨N, z, i, j, hz, rfl, rfl⟩ := quasicyclic_common hp x h
  rcases multiple_or_multiple hp hz i j with ⟨k, hk⟩ | ⟨k, hk⟩
  · by_cases hpk : (p : ℤ) ∣ k
    · obtain ⟨l, rfl⟩ := hpk
      exact ⟨l, by rw [hk, mul_comm]⟩
    · exfalso
      apply hx
      have hco : IsCoprime k ((p : ℤ) ^ N) :=
        (((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 hpk).symm).pow_right
      obtain ⟨s, t, hst⟩ := hco
      have hz' : ((p : ℤ) ^ N) • z = 0 := by
        rw [← Nat.cast_pow, natCast_zsmul]; exact hz
      have : i • z = s • j • z := by
        have h1 : i • z = (s * k + t * (p : ℤ) ^ N) • i • z := by rw [hst, one_smul]
        rw [h1, add_smul, mul_smul t, smul_comm ((p : ℤ) ^ N) i z, hz', smul_zero, smul_zero,
          add_zero, mul_smul, ← hk]
      rw [this]
      exact H.zsmul_mem hh s
  · exfalso
    exact hx (hk ▸ H.zsmul_mem hh k)

/-- `C_{p^∞}` has a linear order in which every coset of every subgroup is convex: compare the
sequences `x, p x, p² x, …` at the last place where they differ. -/
theorem exists_convex_order {p : ℕ} (hp : p.Prime) :
    ∃ (T : Type) (_ : LinearOrder T) (f : Quasicyclic p → T),
      ∀ (H : AddSubgroup (Quasicyclic p)) (x y w : Quasicyclic p), y - x ∈ H →
        f x ≤ f w → f w ≤ f y → w - x ∈ H := by
  classical
  let _ : LinearOrder (Quasicyclic p) := IsWellOrder.linearOrder WellOrderingRel
  have hfin : ∀ x : Quasicyclic p, (Function.support fun n : ℕ => p ^ n • x).Finite := by
    intro x
    obtain ⟨n, hn⟩ := quasicyclic_primary p x
    apply (Set.finite_lt_nat n).subset
    intro m hm
    by_contra hmn
    apply hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hmn)
    change p ^ (n + k) • x = 0
    rw [pow_add, mul_comm, mul_smul, hn, smul_zero]
  let g : Quasicyclic p → (ℕ →₀ Quasicyclic p) := fun x =>
    Finsupp.ofSupportFinite (fun n => p ^ n • x) (hfin x)
  have hg : ∀ x n, g x n = p ^ n • x := fun x n => rfl
  refine ⟨Colex (ℕ →₀ Quasicyclic p), inferInstance, fun x => toColex (g x), ?_⟩
  intro H x y w hyx hxw hwy
  by_contra hw
  obtain ⟨k, hk⟩ := multiple_of_not_mem hp H hw hyx
  have hne : toColex (g x) ≠ toColex (g w) := by
    intro h
    have h0 : g x 0 = g w 0 := congrArg (fun t => (ofColex t) 0) h
    rw [hg, hg, pow_zero, one_smul, one_smul] at h0
    exact hw (by rw [h0, sub_self]; exact H.zero_mem)
  obtain ⟨N, hN, hlt⟩ := Finsupp.Colex.lt_iff.1 (lt_of_le_of_ne hxw hne)
  change ∀ j, N < j → g x j = g w j at hN
  change g x N < g w N at hlt
  have hsame : ∀ j, N ≤ j → g y j = g x j := by
    intro j hj
    have h1 : p ^ (j + 1) • (w - x) = 0 := by
      rw [smul_sub, ← hg, ← hg, hN (j + 1) (by omega), sub_self]
    have h2 : p ^ j • (y - x) = 0 := by
      rw [hk, ← natCast_zsmul, ← mul_smul,
        show ((p ^ j : ℕ) : ℤ) * (k * p) = k * ((p ^ (j + 1) : ℕ) : ℤ) by push_cast; ring,
        mul_smul, natCast_zsmul, h1, smul_zero]
    rw [smul_sub, sub_eq_zero] at h2
    exact h2
  apply not_lt_of_ge hwy
  refine Finsupp.Colex.lt_iff.2 ⟨N, ?_, ?_⟩
  · intro j hj
    change g y j = g w j
    rw [hsame j hj.le, hN j hj]
  · change g y N < g w N
    rw [hsame N le_rfl]
    exact hlt

/-! ## Cosets in a product of quasicyclic groups over distinct primes -/

/-- `S` is empty or a coset of the subgroup `H`. -/
def IsCosetOf {A : Type*} [AddCommGroup A] (H : AddSubgroup A) (S : Set A) : Prop :=
  ∀ a ∈ S, ∀ x, x ∈ S ↔ x - a ∈ H

theorem IsCosetOf.image {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    {H : AddSubgroup A} {S : Set A} (h : IsCosetOf H S) : IsCosetOf (H.map f) (f '' S) := by
  rintro _ ⟨a, ha, rfl⟩ y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x - a, (h a ha x).1 hx, map_sub f x a⟩
  · rintro ⟨c, hc, hcy⟩
    refine ⟨c + a, (h a ha _).2 (by simpa using hc), ?_⟩
    rw [map_add, hcy, sub_add_cancel]

section Product

variable {r : ℕ} {p : Fin r → ℕ}

/-- A subgroup of a product of quasicyclic groups over distinct primes contains the components of
its elements. -/
theorem single_mem (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (H : AddSubgroup (∀ i, Quasicyclic (p i))) {h : ∀ i, Quasicyclic (p i)} (hh : h ∈ H)
    (i : Fin r) : Pi.single i (h i) ∈ H := by
  classical
  choose n hn using fun j => quasicyclic_primary (p j) (h j)
  let R := ∏ j ∈ Finset.univ.erase i, p j ^ n j
  have hco : Nat.Coprime (p i ^ n i) R := by
    apply Nat.Coprime.prod_right
    intro j hj
    apply Nat.Coprime.pow
    exact (Nat.coprime_primes (hp i) (hp j)).2 fun e => (Finset.ne_of_mem_erase hj) (hinj e).symm
  obtain ⟨s, t, hst⟩ := Nat.isCoprime_iff_coprime.2 hco
  have hEq : Pi.single i (h i) = (t * (R : ℤ)) • h := by
    funext j
    rw [Pi.smul_apply]
    by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same]
      have h1 : h j = (s * ((p j ^ n j : ℕ) : ℤ) + t * (R : ℤ)) • h j := by rw [hst, one_smul]
      have h2 : (s * ((p j ^ n j : ℕ) : ℤ)) • h j = 0 := by
        rw [mul_smul, natCast_zsmul, hn, smul_zero]
      rw [add_smul, h2, zero_add] at h1
      exact h1
    · rw [Pi.single_eq_of_ne hj]
      obtain ⟨c, hc⟩ : p j ^ n j ∣ R :=
        Finset.dvd_prod_of_mem (fun j => p j ^ n j) (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
      rw [hc, show t * ((p j ^ n j * c : ℕ) : ℤ) = (t * c) * ((p j ^ n j : ℕ) : ℤ) by
        push_cast; ring, mul_smul, natCast_zsmul, hn, smul_zero]
  rw [hEq]
  exact H.zsmul_mem hh _

/-- A coset in the product is the box of its projections. -/
theorem mem_of_projections (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hr : 0 < r)
    {H : AddSubgroup (∀ i, Quasicyclic (p i))} {S : Set (∀ i, Quasicyclic (p i))}
    (hS : IsCosetOf H S) {x : ∀ i, Quasicyclic (p i)}
    (hx : ∀ i, x i ∈ Pi.evalAddMonoidHom (fun i => Quasicyclic (p i)) i '' S) : x ∈ S := by
  classical
  choose s hs hsx using hx
  let a := s ⟨0, hr⟩
  rw [hS a (hs _)]
  have hsum : x - a = ∑ i, Pi.single i ((s i - a) i) := by
    rw [Finset.univ_sum_single fun i => (s i - a) i]
    funext i
    have := hsx i
    change s i i = x i at this
    rw [Pi.sub_apply, Pi.sub_apply, this]
  rw [hsum]
  exact H.sum_mem fun i _ => single_mem hp hinj H ((hS a (hs _) _).1 (hs i)) i

end Product

/-- Inclusion in a convex set is read off from the lower and upper closures. -/
theorem subset_iff_closures {C T : Type*} [LinearOrder T] (f : C → T) {S U : Set C}
    (hU : ∀ x ∈ U, ∀ y ∈ U, ∀ w, f x ≤ f w → f w ≤ f y → w ∈ U) :
    S ⊆ U ↔ lowerClosure (f '' S) ≤ lowerClosure (f '' U) ∧
      upperClosure (f '' U) ≤ upperClosure (f '' S) := by
  constructor
  · intro h
    exact ⟨lowerClosure_mono (Set.image_mono h), upperClosure_anti (Set.image_mono h)⟩
  · rintro ⟨h1, h2⟩ w hw
    have hL : f w ∈ lowerClosure (f '' U) := h1 (subset_lowerClosure ⟨w, hw, rfl⟩)
    have hR : f w ∈ upperClosure (f '' U) := h2 (subset_upperClosure ⟨w, hw, rfl⟩)
    obtain ⟨_, ⟨y, hy, rfl⟩, hwy⟩ := mem_lowerClosure.1 hL
    obtain ⟨_, ⟨x, hx, rfl⟩, hxw⟩ := mem_upperClosure.1 hR
    exact hU x hx y hy w hxw hwy

/-! ## The subgroup lattice -/

section Slices

variable {G : Type u} [Group G] {N : Subgroup G} {A : Type} [AddCommGroup A]

/-- The part of the subgroup `H` in the coset `q` of `N`, moved back into `A ≃ N`. -/
def slice (e : N ≃* Multiplicative A) (H : Subgroup G) (q : G ⧸ N) : Set A :=
  {x | q.out * (e.symm (Multiplicative.ofAdd x) : G) ∈ H}

theorem slice_isCosetOf (e : N ≃* Multiplicative A) (H : Subgroup G) (q : G ⧸ N) :
    IsCosetOf (Subgroup.toAddSubgroup' (H.comap (N.subtype.comp e.symm.toMonoidHom)))
      (slice e H q) := by
  intro a ha x
  change q.out * (e.symm (Multiplicative.ofAdd a) : G) ∈ H at ha
  change q.out * (e.symm (Multiplicative.ofAdd x) : G) ∈ H ↔
    (e.symm (Multiplicative.ofAdd (x - a)) : G) ∈ H
  have h1 : (e.symm (Multiplicative.ofAdd x) : G) =
      (e.symm (Multiplicative.ofAdd a) : G) * (e.symm (Multiplicative.ofAdd (x - a)) : G) := by
    rw [← Subgroup.coe_mul, ← map_mul, ← ofAdd_add, add_sub_cancel]
  rw [h1, ← mul_assoc]
  exact H.mul_mem_cancel_left ha

theorem le_iff_slices (e : N ≃* Multiplicative A) (H K : Subgroup G) :
    H ≤ K ↔ ∀ q : G ⧸ N, slice e H q ⊆ slice e K q := by
  constructor
  · intro h q x hx
    exact h hx
  · intro h g hg
    have hmem : ((g : G ⧸ N).out)⁻¹ * g ∈ N :=
      QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : G ⧸ N))
    have hrec : (g : G ⧸ N).out * (e.symm (Multiplicative.ofAdd
        (Multiplicative.toAdd (e ⟨_, hmem⟩))) : G) = g := by
      rw [ofAdd_toAdd, MulEquiv.symm_apply_apply]
      simp
    have h2 := @h (g : G ⧸ N) (Multiplicative.toAdd (e ⟨_, hmem⟩)) (by
      change _ * _ ∈ H
      rw [hrec]
      exact hg)
    change _ * _ ∈ K at h2
    rwa [hrec] at h2

end Slices

/-- **Bound of Kinyon and Urban.** If `N` is a subgroup of finite index `m` in `G`, isomorphic to a
direct product of `r ≥ 1` quasicyclic groups over distinct primes, then the subgroup lattice of `G`
has dimension at most `2 * r * m`. -/
theorem dimension_le (G : Type u) [Group G] (N : Subgroup G) [Finite (G ⧸ N)] {r : ℕ} (hr : 0 < r)
    (p : Fin r → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (e : N ≃* Multiplicative (∀ i, Quasicyclic (p i))) :
    ∃ n : ℕ, n ≤ 2 * r * N.index ∧ HasDimension (Subgroup G) (n : Cardinal.{u}) := by
  classical
  choose T inst f hf using fun i => exists_convex_order (hp i)
  let pr (i : Fin r) (H : Subgroup G) (q : G ⧸ N) : Set (Quasicyclic (p i)) :=
    Pi.evalAddMonoidHom (fun i => Quasicyclic (p i)) i '' slice e H q
  have hconv : ∀ i H q, ∀ x ∈ pr i H q, ∀ y ∈ pr i H q, ∀ w,
      f i x ≤ f i w → f i w ≤ f i y → w ∈ pr i H q := by
    intro i H q x hx y hy w hxw hwy
    have hc := (slice_isCosetOf e H q).image (Pi.evalAddMonoidHom (fun i => Quasicyclic (p i)) i)
    exact (hc x hx w).2 (hf i _ x y w ((hc x hx y).1 hy) hxw hwy)
  let C : (G ⧸ N) × Fin r × Bool → Type
    | (_, i, false) => LowerSet (T i)
    | (_, i, true) => (UpperSet (T i))ᵒᵈ
  let _ : ∀ j, LinearOrder (C j)
    | (_, i, false) => inferInstanceAs (LinearOrder (LowerSet (T i)))
    | (_, i, true) => inferInstanceAs (LinearOrder (UpperSet (T i))ᵒᵈ)
  let F : ∀ j, Subgroup G → C j
    | (q, i, false) => fun H => lowerClosure (f i '' pr i H q)
    | (q, i, true) => fun H => OrderDual.toDual (upperClosure (f i '' pr i H q))
  have hF : ∀ H K : Subgroup G, H ≤ K ↔ ∀ j, F j H ≤ F j K := by
    intro H K
    have h1 : (∀ j, F j H ≤ F j K) ↔ ∀ q i, pr i H q ⊆ pr i K q := by
      constructor
      · intro h q i
        exact (subset_iff_closures (f i) (hconv i K q)).2 ⟨h (q, i, false), h (q, i, true)⟩
      · rintro h ⟨q, i, _ | _⟩
        · exact ((subset_iff_closures (f i) (hconv i K q)).1 (h q i)).1
        · exact ((subset_iff_closures (f i) (hconv i K q)).1 (h q i)).2
    rw [h1, le_iff_slices e]
    constructor
    · intro h q i
      exact Set.image_mono (h q)
    · intro h q x hx
      exact mem_of_projections hp hinj hr (slice_isCosetOf e K q) fun i => h q i ⟨x, hx, rfl⟩
  have hI := isIntersectionOf_of_coordinates F hF
  have hcard : #((G ⧸ N) × Fin r × Bool) = ((2 * r * N.index : ℕ) : Cardinal.{u}) := by
    rw [← Nat.cast_card, Nat.card_prod, Nat.card_prod, ← Subgroup.index_eq_card]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_bool]
    congr 1
    ring
  rw [hcard] at hI
  exact exists_dimension hI

/-- The subgroup lattice of a finite group has finite dimension. -/
theorem finite_case (G : Type u) [Group G] [Finite G] : HasFiniteDimension (Subgroup G) := by
  classical
  have hI := isIntersectionOf_of_coordinates (P := Subgroup G) (ι := G) (C := fun _ => Bool)
    (fun g H => decide (g ∈ H)) (fun H K => by simp [IsConcreteLE.le_iff, Bool.le_iff_imp])
  rw [← Nat.cast_card] at hI
  obtain ⟨m, _, hm⟩ := exists_dimension hI
  exact ⟨m, hm⟩

/-- If two of the primes are equal, the product contains the square of a quasicyclic group. -/
theorem containsSquare_of_eq {G : Type u} [Group G] {N : Subgroup G} {r : ℕ} {p : Fin r → ℕ}
    (hp : ∀ i, (p i).Prime) (e : N ≃* Multiplicative (∀ i, Quasicyclic (p i))) {i j : Fin r}
    (hij : i ≠ j) (h : p i = p j) : ContainsSquare G := by
  classical
  let c : Quasicyclic (p i) ≃+ Quasicyclic (p j) := AddEquiv.addSubgroupCongr (by rw [h])
  let g : Quasicyclic (p i) × Quasicyclic (p i) →+ ∀ k, Quasicyclic (p k) :=
    AddMonoidHom.coprod (AddMonoidHom.single (fun k => Quasicyclic (p k)) i)
      ((AddMonoidHom.single (fun k => Quasicyclic (p k)) j).comp c.toAddMonoidHom)
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ hxy
    have hv : ∀ k, (Pi.single i x + Pi.single j (c y) : ∀ k, Quasicyclic (p k)) k = 0 :=
      fun k => congrFun hxy k
    have h1 := hv i
    have h2 := hv j
    rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero] at h1
    rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, zero_add] at h2
    rw [h1, (map_eq_zero_iff c c.injective).1 h2]
    rfl
  exact ⟨p i, hp i, (N.subtype.comp e.symm.toMonoidHom).comp (AddMonoidHom.toMultiplicative g),
    (N.subtype_injective.comp e.symm.injective).comp hg⟩

/-- **Kourovka Notebook 11.116: yes.** For every Chernikov group which does not contain a direct
product of two quasicyclic groups over the same prime number, the subgroup lattice has finite
dimension. -/
theorem kourovka_11_116 (G : Type u) [Group G] (hG : IsChernikov G) (hsq : ¬ ContainsSquare G) :
    HasFiniteDimension (Subgroup G) := by
  obtain ⟨N, _, hfin, r, p, hp, ⟨e⟩⟩ := hG
  have hinj : Function.Injective p := by
    intro i j h
    by_contra hij
    exact hsq (containsSquare_of_eq hp e hij h)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h1 : Finite N := Finite.of_equiv _ (e.toEquiv.trans Multiplicative.toAdd).symm
    have h2 : Finite G :=
      Finite.of_equiv ((G ⧸ N) × N) (Subgroup.groupEquivQuotientProdSubgroup (s := N)).symm
    exact finite_case G
  · obtain ⟨n, _, hn⟩ := dimension_le G N hr p hp hinj e
    exact ⟨n, hn⟩

/-! ## Check on the definition of `Quasicyclic`

The group defined above is infinite and all its proper subgroups are finite, as a quasicyclic group
should be. -/

theorem quasicyclic_infinite {p : ℕ} (hp : p.Prime) : Infinite (Quasicyclic p) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hz : ∀ n : ℕ, p ^ n •
      (QuotientAddGroup.mk (1 / (p : ℚ) ^ n) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) = 0 := by
    intro n
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_zmultiples_iff]
    refine ⟨1, ?_⟩
    simp only [nsmul_eq_mul, Nat.cast_pow, one_smul]
    field_simp
  apply Infinite.of_injective (fun n : ℕ => (⟨_, n, hz n⟩ : Quasicyclic p))
  have key : ∀ m n : ℕ, m < n →
      (QuotientAddGroup.mk (1 / (p : ℚ) ^ m) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) ≠
        QuotientAddGroup.mk (1 / (p : ℚ) ^ n) := by
    intro m n hmn h
    have h1 := hz m
    rw [h, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_zmultiples_iff] at h1
    obtain ⟨k, hk⟩ := h1
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    simp only [nsmul_eq_mul, Nat.cast_pow, zsmul_eq_mul, mul_one] at hk
    have h2 : (k : ℚ) * p ^ (d + 1) = 1 := by
      rw [hk, add_assoc, pow_add]
      field_simp
    have h3 : k * (p : ℤ) ^ (d + 1) = 1 := by exact_mod_cast h2
    have h4 : (p : ℤ) ∣ 1 := by
      rw [← h3, pow_succ, ← mul_assoc]
      exact dvd_mul_left _ _
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h4)
  intro m n h
  have h' := congrArg Subtype.val h
  rcases lt_trichotomy m n with hmn | hmn | hmn
  · exact absurd h' (key m n hmn)
  · exact hmn
  · exact absurd h'.symm (key n m hmn)

theorem quasicyclic_proper_finite {p : ℕ} (hp : p.Prime) (H : AddSubgroup (Quasicyclic p))
    (hH : H ≠ ⊤) : Finite H := by
  obtain ⟨x, hx⟩ : ∃ x, x ∉ H := by
    by_contra h
    push Not at h
    exact hH (eq_top_iff.2 fun x _ => h x)
  obtain ⟨n, hn⟩ := quasicyclic_primary p x
  have hle : (H : Set (Quasicyclic p)) ⊆ AddSubgroup.zmultiples x := by
    intro h hh
    obtain ⟨k, rfl⟩ := multiple_of_not_mem hp H hx hh
    exact ⟨k * p, rfl⟩
  have hox : IsOfFinAddOrder x :=
    isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨p ^ n, pow_pos hp.pos n, hn⟩
  have hfin : Finite (AddSubgroup.zmultiples x) := finite_zmultiples.2 hox
  exact Set.Finite.to_subtype (Set.Finite.subset (Set.toFinite _) hle)

end Kourovka11116

#print axioms Kourovka11116.kourovka_11_116
#print axioms Kourovka11116.dimension_le
#print axioms Kourovka11116.quasicyclic_infinite
#print axioms Kourovka11116.quasicyclic_proper_finite
