/-
Kourovka Notebook, Problem 21.88 (D. MacHale):

  "Is there a finite non-abelian group G of odd order, with k(G) conjugacy classes,
   such that k(G)/|G| = 1/17?"

The answer is no (B. Beyer de Ryke, arXiv:2608.03003v1, 4 August 2026).

This file proves the negative answer completely. It does not follow the preprint: it uses neither
the Feit-Thompson theorem nor the Guralnick-Robinson bound (their Theorem 13), which the preprint
cites. Only counting of commuting pairs, Burnside's transfer theorem and the Schur-Zassenhaus
theorem (both in Mathlib) are used.

Outline, with cp(G) = k(G)/|G| and |G| odd:
 1. A subgroup of index 17 is normal, since C_17 has 16 automorphisms.
 2. If G has no nontrivial normal 17-subgroup, a 17-element x != 1 has at least 19 conjugates.
 3. So cp(G) >= 1/17 forces a normal Sylow 17-subgroup P.
 4. Every element outside L = P C(P) centralizes at most |P|/289 elements of P, so
    1/17 <= cp(L)/a^2 + (1 - 1/a^2)/289 with a = |G : L|. Hence a = 1 or a = 3.
 5. a = 3 fails: cp(L) <= 7/15 if L is nonabelian, and cp(G) >= 1/9 if L is abelian.
 6. a = 1 gives G = P x H with 17 not dividing |H|, and then cp(P) = 1/17.
 7. That fails modulo 3: (g, h) -> (h, (gh)^(-1)) has order 3 on commuting pairs and fixes only
    (1, 1), so the number of commuting pairs of P is 1 mod 3, but it would be an odd power of 17.
-/
module

public import Mathlib

@[expose] public section

open Subgroup

namespace Kourovka2188

/-- The number of ordered pairs of commuting elements. -/
noncomputable def commPairs (G : Type*) [Group G] : ℕ :=
  Nat.card {p : G × G // Commute p.1 p.2}

/-- The centralizer of one element. -/
abbrev cent {G : Type*} [Group G] (g : G) : Subgroup G := Subgroup.centralizer {g}

section counting

variable {G : Type*} [Group G]

theorem mem_cent {g h : G} : h ∈ cent g ↔ Commute g h := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

theorem self_mem_cent (g : G) : g ∈ cent g := mem_cent.2 (Commute.refl g)

theorem commPairs_eq [Finite G] : commPairs G = Nat.card (ConjClasses G) * Nat.card G :=
  card_comm_eq_card_conjClasses_mul_card G

theorem commPairs_congr {H : Type*} [Group H] (e : G ≃* H) : commPairs G = commPairs H := by
  refine Nat.card_congr
    ⟨fun p => ⟨(e p.1.1, e p.1.2), p.2.map e⟩,
     fun p => ⟨(e.symm p.1.1, e.symm p.1.2), p.2.map e.symm⟩, ?_, ?_⟩
  · intro p; simp
  · intro p; simp

theorem commPairs_prod (H : Type*) [Group H] :
    commPairs (G × H) = commPairs G * commPairs H := by
  unfold commPairs
  rw [← Nat.card_prod]
  exact Nat.card_congr ⟨fun x => ⟨⟨⟨x.1.1.1, x.1.2.1⟩, (Prod.ext_iff.1 x.2).1⟩,
      ⟨⟨x.1.1.2, x.1.2.2⟩, (Prod.ext_iff.1 x.2).2⟩⟩,
    fun x => ⟨⟨⟨x.1.1.1, x.2.1.1⟩, ⟨x.1.1.2, x.2.1.2⟩⟩, Prod.ext x.1.2 x.2.2⟩,
    fun x => rfl, fun x => rfl⟩

theorem commPairs_le_sq [Finite G] : commPairs G ≤ Nat.card G ^ 2 := by
  rw [sq, ← Nat.card_prod]
  exact Finite.card_subtype_le _

theorem commPairs_of_comm [Finite G] (h : ∀ a b : G, a * b = b * a) :
    commPairs G = Nat.card G ^ 2 := by
  rw [sq, ← Nat.card_prod]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun p => h p.1 p.2)

theorem commPairs_subgroup_le [Finite G] (H : Subgroup G) : commPairs H ≤ commPairs G := by
  refine Nat.card_le_card_of_injective
    (fun p => (⟨((p.1.1 : G), (p.1.2 : G)), p.2.map H.subtype⟩ :
      {p : G × G // Commute p.1 p.2})) ?_
  exact fun p q h => by simpa only [Subtype.ext_iff, Prod.ext_iff] using h

/-- Passing to a quotient: `cp(G) ≤ cp(G/M)`. -/
theorem commPairs_le_quotient [Finite G] (M : Subgroup G) [M.Normal] :
    commPairs G ≤ Nat.card M ^ 2 * commPairs (G ⧸ M) := by
  have key : ∀ g : G, ((g : G ⧸ M).out)⁻¹ * g ∈ M := fun g => by
    rw [← QuotientGroup.eq]; simp
  have := Nat.card_le_card_of_injective
    (β := (M × M) × {p : (G ⧸ M) × (G ⧸ M) // Commute p.1 p.2})
    (fun p : {p : G × G // Commute p.1 p.2} =>
      ((⟨_, key p.1.1⟩, ⟨_, key p.1.2⟩),
        ⟨((p.1.1 : G ⧸ M), (p.1.2 : G ⧸ M)), p.2.map (QuotientGroup.mk' M)⟩)) ?_
  · simpa [Nat.card_prod, sq, commPairs] using this
  · intro p q e
    have h3 : ((p.1.1 : G) : G ⧸ M) = q.1.1 := congrArg (fun z => z.2.1.1) e
    have h4 : ((p.1.2 : G) : G ⧸ M) = q.1.2 := congrArg (fun z => z.2.1.2) e
    have h1 : ((p.1.1 : G) : G ⧸ M).out⁻¹ * p.1.1 = ((q.1.1 : G) : G ⧸ M).out⁻¹ * q.1.1 :=
      congrArg (fun z => (z.1.1 : G)) e
    have h2 : ((p.1.2 : G) : G ⧸ M).out⁻¹ * p.1.2 = ((q.1.2 : G) : G ⧸ M).out⁻¹ * q.1.2 :=
      congrArg (fun z => (z.1.2 : G)) e
    rw [h3] at h1; rw [h4] at h2
    exact Subtype.ext (Prod.ext (mul_left_cancel h1) (mul_left_cancel h2))

open Classical in
theorem card_cent_inf [Fintype G] (g : G) (L : Subgroup G) :
    Nat.card (cent g ⊓ L : Subgroup G) = ∑ h : G, if h ∈ L ∧ Commute g h then 1 else 0 := by
  rw [Finset.sum_boole, Nat.cast_id, Nat.card_eq_fintype_card,
    ← Fintype.card_subtype]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun h => ?_)
  rw [Subgroup.mem_inf, mem_cent, and_comm]

open Classical in
theorem card_cent [Fintype G] (g : G) :
    Nat.card (cent g) = ∑ h : G, if Commute g h then 1 else 0 := by
  have := card_cent_inf g ⊤
  simpa using this

open Classical in
theorem commPairs_sum [Fintype G] :
    commPairs G = ∑ g : G, ∑ h : G, if Commute g h then 1 else 0 := by
  rw [← Fintype.sum_prod_type', Finset.sum_boole, Nat.cast_id, commPairs,
    Nat.card_eq_fintype_card, ← Fintype.card_subtype]

theorem commPairs_sum_cent [Fintype G] : commPairs G = ∑ g : G, Nat.card (cent g) := by
  classical
  rw [commPairs_sum]; exact Finset.sum_congr rfl fun g _ => (card_cent g).symm

open Classical in
theorem commPairs_subgroup_sum [Fintype G] (L : Subgroup G) :
    commPairs L = ∑ g : G, if g ∈ L then Nat.card (cent g ⊓ L : Subgroup G) else 0 := by
  have h1 : commPairs L = Nat.card {p : G × G // p.1 ∈ L ∧ p.2 ∈ L ∧ Commute p.1 p.2} := by
    refine Nat.card_congr ⟨fun p => ⟨(p.1.1, p.1.2), p.1.1.2, p.1.2.2, p.2.map L.subtype⟩,
      fun p => ⟨(⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2.1⟩), Subtype.ext p.2.2.2⟩, ?_, ?_⟩
    · intro p; rfl
    · intro p; rfl
  rw [h1, Nat.card_eq_fintype_card, Fintype.card_subtype, ← Nat.cast_id (Finset.card _),
    ← Finset.sum_boole, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hg : g ∈ L
  · simp only [hg, true_and, ite_true, card_cent_inf]
  · simp [hg]

/-- If every element outside `L` has a centralizer of index at least `c` in `G` and in `L`, then
`cp(G) ≤ cp(L)/a² + (1 - 1/a²)/c` with `a = |G : L|`. -/
theorem commPairs_bound [Finite G] (L : Subgroup G) (c : ℕ)
    (h1 : ∀ y ∉ L, c * Nat.card (cent y) ≤ Nat.card G)
    (h2 : ∀ y ∉ L, c * Nat.card (cent y ⊓ L : Subgroup G) ≤ Nat.card L) :
    c * commPairs G + Nat.card L ^ 2 ≤ c * commPairs L + Nat.card G ^ 2 := by
  classical
  have := Fintype.ofFinite G
  have hn : Nat.card G = ∑ _g : G, 1 := by simp
  have hl : Nat.card L = ∑ g : G, if g ∈ L then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  have hsplit : Nat.card L + (∑ g : G, if g ∉ L then 1 else 0) = Nat.card G := by
    rw [hl, hn, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => by by_cases hg : g ∈ L <;> simp [hg]
  have hY : (∑ h : G, if h ∉ L then Nat.card (cent h ⊓ L : Subgroup G) else 0)
      = ∑ g : G, ∑ h : G, if g ∈ L ∧ h ∉ L ∧ Commute g h then 1 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    by_cases hh : h ∈ L
    · simp [hh]
    · simp only [hh, not_false_eq_true, ite_true, true_and, card_cent_inf]
      exact Finset.sum_congr rfl fun g _ => by rw [Commute.symm_iff]
  have hN : commPairs G = commPairs L
      + (∑ h : G, if h ∉ L then Nat.card (cent h ⊓ L : Subgroup G) else 0)
      + ∑ g : G, if g ∉ L then Nat.card (cent g) else 0 := by
    rw [hY, commPairs_subgroup_sum, commPairs_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : g ∈ L
    · simp only [hg, not_true_eq_false, ite_true, ite_false, true_and, card_cent_inf, add_zero,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun h _ => by
        by_cases hh : h ∈ L <;> by_cases hc : Commute g h <;> simp [hh, hc]
    · simp only [hg, not_false_eq_true, ite_true, ite_false, false_and, card_cent,
        Finset.sum_const_zero, zero_add]
  have b1 : c * (∑ h : G, if h ∉ L then Nat.card (cent h ⊓ L : Subgroup G) else 0)
      ≤ (∑ g : G, if g ∉ L then 1 else 0) * Nat.card L := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun h _ => ?_
    by_cases hh : h ∈ L
    · simp [hh]
    · simpa [hh] using h2 h hh
  have b2 : c * (∑ g : G, if g ∉ L then Nat.card (cent g) else 0)
      ≤ (∑ g : G, if g ∉ L then 1 else 0) * Nat.card G := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun h _ => ?_
    by_cases hh : h ∈ L
    · simp [hh]
    · simpa [hh] using h1 h hh
  rw [hN]
  generalize (∑ g : G, if g ∉ L then 1 else 0) = t at *
  rw [← hsplit] at b2 ⊢
  nlinarith

/-- Average over a subgroup: `cp(G)` is at most the probability that an element of `P` commutes
with an element of `G`. -/
theorem commPairs_le_sylow [Finite G] (P : Subgroup G) (c : ℕ)
    (h : ∀ x ∈ P, x ≠ 1 → c * Nat.card (cent x) ≤ Nat.card G) :
    c * (commPairs G * Nat.card P) + Nat.card G ^ 2 ≤
      Nat.card G ^ 2 * c + Nat.card G ^ 2 * Nat.card P := by
  classical
  have := Fintype.ofFinite G
  have hl : Nat.card P = ∑ g : G, if g ∈ P then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  have h0 : ∀ g : G, Nat.card (cent g) * Nat.card P ≤
      Nat.card G * Nat.card (cent g ⊓ P : Subgroup G) := fun g => by
    have h1 : (cent g).relIndex P ≤ (cent g).index := by
      rw [← Subgroup.relIndex_top_right]
      exact Subgroup.relIndex_le_of_le_right le_top
        (by rw [Subgroup.relIndex_top_right]; exact Subgroup.FiniteIndex.index_ne_zero)
    have h2 : (cent g).relIndex P * Nat.card (cent g ⊓ P : Subgroup G) = Nat.card P := Subgroup.relIndex_mul_card _ _
    have h3 := (cent g).index_mul_card
    calc Nat.card (cent g) * Nat.card P
        = Nat.card (cent g) * ((cent g).relIndex P * Nat.card (cent g ⊓ P : Subgroup G)) := by
          rw [h2]
      _ ≤ Nat.card (cent g) * ((cent g).index * Nat.card (cent g ⊓ P : Subgroup G)) := by gcongr
      _ = _ := by rw [← h3]; ring
  have h1 : commPairs G * Nat.card P ≤
      Nat.card G * ∑ x : G, if x ∈ P then Nat.card (cent x) else 0 := by
    have e : (∑ x : G, if x ∈ P then Nat.card (cent x) else 0)
        = ∑ g : G, Nat.card (cent g ⊓ P : Subgroup G) := by
      simp only [card_cent_inf]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ P
      · simp only [hx, ite_true, true_and, card_cent]
        exact Finset.sum_congr rfl fun g _ => by rw [Commute.symm_iff]
      · simp [hx]
    rw [e, commPairs_sum_cent, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun g _ => h0 g
  have h2 : c * (∑ x : G, if x ∈ P then Nat.card (cent x) else 0) + Nat.card G
      ≤ Nat.card G * c + Nat.card G * Nat.card P := by
    have e1 : ∀ x : G, c * (if x ∈ P then Nat.card (cent x) else 0)
        + (if x = 1 then Nat.card G else 0)
        ≤ (if x = 1 then Nat.card G * c else 0) + Nat.card G * (if x ∈ P then 1 else 0) := by
      intro x
      by_cases hx1 : x = 1
      · subst hx1
        have : Nat.card (cent (1 : G)) ≤ Nat.card G := Subgroup.card_le_card_group _
        simp only [P.one_mem, ite_true]
        nlinarith [Nat.mul_le_mul_left c this]
      · by_cases hx : x ∈ P
        · simpa [hx, hx1] using h x hx hx1
        · simp [hx, hx1]
    have := Finset.sum_le_sum fun (x : G) (_ : x ∈ Finset.univ) => e1 x
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← hl] at this
    simpa using this
  nlinarith [Nat.mul_le_mul_left c h1, Nat.mul_le_mul_left (Nat.card G) h2]

/-- Bound for a group whose noncentral elements have at least `m` conjugates. -/
theorem commPairs_center_bound [Finite G] (m : ℕ)
    (h : ∀ g ∉ Subgroup.center G, m * Nat.card (cent g) ≤ Nat.card G) :
    m * commPairs G + Nat.card (Subgroup.center G) * Nat.card G ≤
      m * Nat.card (Subgroup.center G) * Nat.card G + Nat.card G ^ 2 := by
  classical
  have := Fintype.ofFinite G
  have hl : Nat.card (Subgroup.center G) = ∑ g : G, if g ∈ Subgroup.center G then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  have hn : Nat.card G = ∑ _g : G, 1 := by simp
  have e1 : ∀ g : G, m * Nat.card (cent g) + (if g ∈ Subgroup.center G then 1 else 0) * Nat.card G
      ≤ m * ((if g ∈ Subgroup.center G then 1 else 0) * Nat.card G) + 1 * Nat.card G := by
    intro g
    by_cases hg : g ∈ Subgroup.center G
    · have : Nat.card (cent g) ≤ Nat.card G := Subgroup.card_le_card_group _
      simp only [hg, ite_true]
      nlinarith [Nat.mul_le_mul_left m this]
    · simpa [hg] using h g hg
  have := Finset.sum_le_sum fun (x : G) (_ : x ∈ Finset.univ) => e1 x
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_mul, ← Finset.sum_mul, ← hl, ← hn, ← commPairs_sum_cent] at this
  nlinarith

/-- The rotation `(g, h) ↦ (h, (g h)⁻¹)` of commuting pairs has order 3, so the number of
commuting pairs is `1` modulo 3 when `3` does not divide the group order. -/
theorem commPairs_mod_three [Finite G] (h3 : ¬ 3 ∣ Nat.card G) : commPairs G ≡ 1 [MOD 3] := by
  classical
  have := Fintype.ofFinite {p : G × G // Commute p.1 p.2}
  let f : {p : G × G // Commute p.1 p.2} → {p : G × G // Commute p.1 p.2} :=
    fun p => ⟨(p.1.2, (p.1.1 * p.1.2)⁻¹),
      ((p.2.symm.mul_right (Commute.refl _)).inv_right)⟩
  have hf : f^[3 ^ 1] = id := by
    funext p
    obtain ⟨⟨a, b⟩, hab⟩ := p
    have hab' : a * b = b * a := hab
    simp only [pow_one, Function.iterate_succ, Function.iterate_zero, Function.comp, id, f,
      Subtype.mk.injEq, Prod.mk.injEq]
    constructor
    · simp [← mul_assoc]
    · rw [hab']; group
  have key := Equiv.Perm.card_fixedPoints_modEq (p := 3) hf
  have h1 : Fintype.card (Function.fixedPoints f) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨⟨(1, 1), Commute.refl _⟩, by simp [Function.fixedPoints, Function.IsFixedPt, f]⟩, ?_⟩
    rintro ⟨⟨⟨a, b⟩, hab⟩, hfix⟩
    simp only [Function.fixedPoints, Function.IsFixedPt, Set.mem_ofPred_eq, f, Subtype.mk.injEq,
      Prod.mk.injEq] at hfix
    obtain ⟨e1, e2⟩ := hfix
    have hb : b = a := e1
    subst hb
    have h4 : b ^ 3 = 1 := by
      have : (b * b)⁻¹ * (b * b) = b * (b * b) := by rw [e2]
      rw [inv_mul_cancel] at this
      rw [pow_succ', sq]; exact this.symm
    have h5 : b = 1 := by
      have h6 : orderOf b ∣ 3 := orderOf_dvd_of_pow_eq_one h4
      rcases (Nat.dvd_prime Nat.prime_three).1 h6 with h7 | h7
      · exact orderOf_eq_one_iff.1 h7
      · exact absurd (h7 ▸ orderOf_dvd_natCard b) h3
    subst h5; rfl
  rw [h1] at key
  rwa [commPairs, Nat.card_eq_fintype_card]

end counting

instance fact17 : Fact (Nat.Prime 17) := ⟨by norm_num⟩

section seventeen

variable {G : Type*} [Group G]

/-- In a group of odd order a Sylow 17-subgroup of order 17 is central in its normalizer,
because its automorphism group has order 16. -/
theorem sylow17_normalizer [Finite G] (hodd : Odd (Nat.card G)) (P : Sylow 17 G)
    (hP : Nat.card P = 17) : normalizer (P : Set G) ≤ centralizer (P : Set G) := by
  have hcyc : IsCyclic P := isCyclic_of_prime_card hP
  have key := card_dvd_of_injective _
    (QuotientGroup.kerLift_injective (P : Subgroup G).normalizerMonoidHom)
  rw [normalizerMonoidHom_ker, ← index, ← relIndex] at key
  refine relIndex_eq_one.mp ?_
  have h16 : Nat.card (MulAut P) = 2 ^ 4 := by
    rw [IsCyclic.card_mulAut, hP, Nat.totient_prime fact17.out]; norm_num
  change _ ∣ Nat.card (MulAut P) at key
  rw [h16] at key
  have hodd' : Odd ((centralizer ((P : Subgroup G) : Set G)).relIndex
      (normalizer ((P : Subgroup G) : Set G))) :=
    hodd.of_dvd_nat ((relIndex_dvd_card _ _).trans (card_subgroup_dvd_card _))
  exact Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right 4 (Nat.coprime_two_right.2 hodd')) key

theorem normal_of_index17_aux [Finite G] (hodd : Odd (Nat.card G)) (H : Subgroup G)
    (hH : H.index = 17) (hsq : ¬ 17 ^ 2 ∣ Nat.card G) : H.Normal := by
  have hn : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have h17 : 17 ∣ Nat.card G := hH ▸ H.index_dvd_card
  let P : Sylow 17 G := default
  have hP : Nat.card P = 17 := by
    rw [P.card_eq_multiplicity]
    have h1 : 1 ≤ (Nat.card G).factorization 17 :=
      (Nat.Prime.dvd_iff_one_le_factorization fact17.out hn).1 h17
    have h2 : ¬ 2 ≤ (Nat.card G).factorization 17 := fun h =>
      hsq ((Nat.Prime.pow_dvd_iff_le_factorization fact17.out hn).2 h)
    rw [show (Nat.card G).factorization 17 = 1 by omega, pow_one]
  have hN := sylow17_normalizer hodd P hP
  set R := (MonoidHom.transferSylow P hN).ker with hR
  have hc : IsComplement' R (P : Subgroup G) := MonoidHom.ker_transferSylow_isComplement' P hN
  have hRn : R.Normal := MonoidHom.normal_ker _
  have hRi : R.index = 17 := by rw [hc.symm.index_eq_card]; exact hP
  have hRc : ¬ 17 ∣ Nat.card R := MonoidHom.not_dvd_card_ker_transferSylow P hN
  -- `R ≤ H`
  have e1 : H.relIndex R * R.index = (H ⊓ R).index := by
    rw [← relIndex_mul_index (inf_le_right : H ⊓ R ≤ R), inf_relIndex_right]
  have e2 : R.relIndex H * H.index = (H ⊓ R).index := by
    rw [← relIndex_mul_index (inf_le_left : H ⊓ R ≤ H), inf_relIndex_left]
  have e3 : H.relIndex R = R.relIndex H := by
    rw [hRi] at e1; rw [hH] at e2; omega
  have e4 : R.relIndex H ∣ 17 := hRi ▸ relIndex_dvd_index_of_normal R H
  have e5 : H.relIndex R = 1 := by
    rcases (Nat.dvd_prime fact17.out).1 (e3 ▸ e4) with h | h
    · exact h
    · exact absurd (h ▸ relIndex_dvd_card H R) hRc
  have hle : R ≤ H := relIndex_eq_one.1 e5
  have : R = H := by
    refine le_antisymm hle ?_
    rw [← relIndex_eq_one, ← e3, e5]
  exact this ▸ hRn

/-- In a group of odd order every subgroup of index 17 is normal. -/
theorem normal_of_index17 [Finite G] (hodd : Odd (Nat.card G)) (H : Subgroup G)
    (hH : H.index = 17) : H.Normal := by
  set K := H.normalCore with hK
  have hKH : K ≤ H := H.normalCore_le
  have hker : (QuotientGroup.mk' K).ker = K := QuotientGroup.ker_mk' K
  have hsurj := QuotientGroup.mk'_surjective K
  have hdvd : Nat.card (G ⧸ K) ∣ Nat.card G := K.card_quotient_dvd_card
  have hfac : Nat.card (G ⧸ K) ∣ Nat.factorial 17 := by
    have h1 : K.index = Nat.card (MulAction.toPermHom G (G ⧸ H)).range := by
      rw [hK, normalCore_eq_ker, index_ker]
    have h2 : Nat.card (Equiv.Perm (G ⧸ H)) = Nat.factorial 17 := by
      rw [Nat.card_perm, ← hH]; rfl
    change K.index ∣ _
    rw [h1, ← h2]
    exact card_subgroup_dvd_card _
  have hn := normal_of_index17_aux (G := G ⧸ K) (hodd.of_dvd_nat hdvd)
    (H.map (QuotientGroup.mk' K))
    (by rw [index_map_eq _ hsurj (by rw [hker]; exact hKH), hH])
    (fun h => absurd (h.trans hfac) (by norm_num [Nat.factorial]))
  have := hn.comap (QuotientGroup.mk' K)
  rwa [comap_map_eq_self (by rw [hker]; exact hKH)] at this

/-- If `1 ≠ x` is a 17-element of a group of odd order that has no nontrivial normal
17-subgroup, then `x` has at least 19 conjugates. -/
theorem class_ge_19 [Finite G] (hodd : Odd (Nat.card G)) {x : G} {k : ℕ}
    (hx : x ^ 17 ^ k = 1) (hx1 : x ≠ 1)
    (hno : ∀ M : Subgroup G, M.Normal → IsPGroup 17 M → M = ⊥) :
    19 * Nat.card (cent x) ≤ Nat.card G := by
  by_contra hlt
  have hmul := (cent x).index_mul_card
  have hpos : 0 < Nat.card (cent x) := Nat.card_pos
  have hm : (cent x).index < 19 := by
    by_contra h
    exact hlt (hmul ▸ Nat.mul_le_mul_right _ (not_lt.1 h))
  have hmodd : Odd (cent x).index := hodd.of_dvd_nat (cent x).index_dvd_card
  have hconj : ∀ g : G, Commute x (g * x * g⁻¹) := by
    intro g
    by_cases h17 : (cent x).index = 17
    · have hn := normal_of_index17 hodd _ h17
      exact mem_cent.1 (hn.conj_mem x (self_mem_cent x) g)
    · have hlt17 : (cent x).index < 17 := by
        obtain ⟨t, ht⟩ := hmodd; omega
      have hz : (g * x * g⁻¹) ^ 17 ^ k = 1 := by
        rw [conj_pow, hx]; simp
      have h1 : (cent x).relIndex (zpowers (g * x * g⁻¹)) ∣ 17 ^ k := by
        refine (relIndex_dvd_card _ _).trans ?_
        rw [Nat.card_zpowers]; exact orderOf_dvd_of_pow_eq_one hz
      have h2 : (cent x).relIndex (zpowers (g * x * g⁻¹)) ≤ (cent x).index := by
        rw [← Subgroup.relIndex_top_right]
        exact Subgroup.relIndex_le_of_le_right le_top
          (by rw [Subgroup.relIndex_top_right]; exact Subgroup.FiniteIndex.index_ne_zero)
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow fact17.out).1 h1
      have hj0 : j = 0 := by
        by_contra hj0
        have : 17 ^ 1 ≤ 17 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      rw [hj0, pow_zero, relIndex_eq_one] at hj
      exact mem_cent.1 (hj (mem_zpowers _))
  set M := normalClosure ({x} : Set G) with hM
  have hcomm : (Group.conjugatesOfSet ({x} : Set G)).Pairwise Commute := by
    intro a ha b hb _
    rw [Group.mem_conjugatesOfSet_iff] at ha hb
    obtain ⟨a', ha', ha⟩ := ha
    obtain ⟨b', hb', hb⟩ := hb
    rw [Set.mem_singleton_iff] at ha' hb'
    subst ha'; subst hb'
    obtain ⟨g, rfl⟩ := isConj_iff.1 ha
    obtain ⟨h, rfl⟩ := isConj_iff.1 hb
    have := (hconj (g⁻¹ * h)).map (MulAut.conj g).toMonoidHom
    simpa [mul_assoc] using this
  have hMc : IsMulCommutative M := isMulCommutative_closure hcomm
  have hMp : IsPGroup 17 M := by
    rintro ⟨y, hy⟩
    refine ⟨k, Subtype.ext ?_⟩
    change y ^ 17 ^ k = 1
    refine closure_induction (p := fun y _ => y ^ 17 ^ k = 1) ?_ (one_pow _) ?_ ?_ hy
    · intro a ha
      obtain ⟨a', ha', hc⟩ := Group.mem_conjugatesOfSet_iff.1 ha
      rw [Set.mem_singleton_iff] at ha'
      subst ha'
      obtain ⟨g, rfl⟩ := isConj_iff.1 hc
      rw [conj_pow, hx]; simp
    · intro a b ha hb h1 h2
      have hab : Commute a b := congrArg Subtype.val (hMc.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)
      rw [hab.mul_pow, h1, h2, one_mul]
    · intro a _ h1
      rw [inv_pow, h1, inv_one]
  have hbot := hno M normalClosure_normal hMp
  have : x ∈ M := subset_normalClosure (Set.mem_singleton x)
  rw [hbot, mem_bot] at this
  exact hx1 this

end seventeen

section main

variable {G : Type*} [Group G]

theorem cent_le_cent_pow (y : G) (m : ℕ) : cent y ≤ cent (y ^ m) := fun _ hh =>
  mem_cent.2 ((mem_cent.1 hh).pow_left m)

/-- A group of odd order divisible by 17 with `cp(G) ≥ 1/17` has a nontrivial normal
17-subgroup. -/
theorem exists_normal_17 [Finite G] (hodd : Odd (Nat.card G)) (h17 : 17 ∣ Nat.card G)
    (hN : Nat.card G ^ 2 ≤ 17 * commPairs G) :
    ∃ M : Subgroup G, M.Normal ∧ IsPGroup 17 M ∧ M ≠ ⊥ := by
  by_contra hcon
  have hno : ∀ M : Subgroup G, M.Normal → IsPGroup 17 M → M = ⊥ := by
    intro M h1 h2
    by_contra h3
    exact hcon ⟨M, h1, h2, h3⟩
  have hn : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hpos : 0 < Nat.card G := Nat.card_pos
  let P : Sylow 17 G := default
  have hPcard := P.card_eq_multiplicity
  by_cases hsq : 17 ^ 2 ∣ Nat.card G
  · -- Sylow subgroup of order at least 289
    have h2 : 2 ≤ (Nat.card G).factorization 17 :=
      (Nat.Prime.pow_dvd_iff_le_factorization fact17.out hn).1 hsq
    have h3 : 289 ≤ Nat.card P := by
      rw [hPcard]
      calc 289 = 17 ^ 2 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h2
    have h4 := commPairs_le_sylow (P : Subgroup G) 19 (fun x hx hx1 => by
      obtain ⟨k, hk⟩ := P.isPGroup ⟨x, hx⟩
      exact class_ge_19 hodd (k := k) (congrArg Subtype.val hk) hx1 hno)
    change 19 * (commPairs G * Nat.card P) + _ ≤ _ + _ * Nat.card P at h4
    have h5 : 0 < Nat.card G ^ 2 := by positivity
    have h6 := Nat.mul_le_mul_right (Nat.card P) hN
    have h7 : Nat.card G ^ 2 * (19 * Nat.card P + 17) ≤
        Nat.card G ^ 2 * (17 * 19 + 17 * Nat.card P) := by nlinarith
    have h8 := Nat.le_of_mul_le_mul_left h7 h5
    omega
  · -- Sylow subgroup of order 17: Burnside's transfer theorem
    have hP : Nat.card P = 17 := by
      rw [hPcard]
      have h1 : 1 ≤ (Nat.card G).factorization 17 :=
        (Nat.Prime.dvd_iff_one_le_factorization fact17.out hn).1 h17
      have h2 : ¬ 2 ≤ (Nat.card G).factorization 17 := fun h =>
        hsq ((Nat.Prime.pow_dvd_iff_le_factorization fact17.out hn).2 h)
      rw [show (Nat.card G).factorization 17 = 1 by omega, pow_one]
    have hNC := sylow17_normalizer hodd P hP
    set R := (MonoidHom.transferSylow P hNC).ker with hR
    have hc : IsComplement' R (P : Subgroup G) := MonoidHom.ker_transferSylow_isComplement' P hNC
    have hRn : R.Normal := MonoidHom.normal_ker _
    have hRi : R.index = 17 := by rw [hc.symm.index_eq_card]; exact hP
    have hRc : ¬ 17 ∣ Nat.card R := MonoidHom.not_dvd_card_ker_transferSylow P hNC
    have hcardR : 17 * Nat.card R = Nat.card G := hRi ▸ R.index_mul_card
    have hbig : ∀ y ∉ R, 19 * Nat.card (cent y) ≤ Nat.card G := by
      intro y hy
      have hz : (y ^ Nat.card R) ^ 17 ^ 1 = 1 := by
        rw [← pow_mul, pow_one, mul_comm, hcardR, pow_card_eq_one']
      have hz1 : y ^ Nat.card R ≠ 1 := by
        intro h
        have h1 : ((y : G) : G ⧸ R) ^ Nat.card R = 1 := by
          rw [← QuotientGroup.mk_pow, h]; rfl
        have h2 : ((y : G) : G ⧸ R) ^ 17 = 1 := by
          have : Nat.card (G ⧸ R) = 17 := hRi
          rw [← this]; exact pow_card_eq_one'
        have h3 : Nat.Coprime (Nat.card R) 17 :=
          ((Nat.Prime.coprime_iff_not_dvd fact17.out).2 hRc).symm
        have h4 : orderOf ((y : G) : G ⧸ R) ∣ 1 := by
          rw [← h3]
          exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2)
        exact hy ((QuotientGroup.eq_one_iff y).1 (orderOf_eq_one_iff.1 (Nat.dvd_one.1 h4)))
      have h5 := class_ge_19 hodd hz hz1 hno
      exact (Nat.mul_le_mul_left 19 (card_le_of_le (cent_le_cent_pow y _))).trans h5
    have hbig' : ∀ y ∉ R, 19 * Nat.card (cent y ⊓ R : Subgroup G) ≤ Nat.card R := by
      intro y hy
      have h1 : R.relIndex (cent y) = 17 := by
        have h2 : R.relIndex (cent y) ∣ 17 := hRi ▸ relIndex_dvd_index_of_normal R _
        rcases (Nat.dvd_prime fact17.out).1 h2 with h | h
        · exact absurd (relIndex_eq_one.1 h (self_mem_cent y)) hy
        · exact h
      have h2 := relIndex_mul_card R (cent y)
      rw [h1, inf_comm] at h2
      have h3 := hbig y hy
      omega
    have hb := commPairs_bound R 19 hbig hbig'
    have hle : commPairs R ≤ Nat.card R ^ 2 := commPairs_le_sq
    have hRpos : 0 < Nat.card R := Nat.card_pos
    rw [← hcardR] at hb hN
    nlinarith

/-- Under `cp(G) ≥ 1/17` a group of odd order has a normal Sylow 17-subgroup. -/
theorem exists_normal_sylow (n : ℕ) : ∀ (G : Type*) [Group G] [Finite G], Nat.card G = n →
    Odd (Nat.card G) → Nat.card G ^ 2 ≤ 17 * commPairs G →
    ∃ P : Subgroup G, P.Normal ∧ IsPGroup 17 P ∧ ¬ 17 ∣ P.index := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ hcard hodd hN
    by_cases h17 : 17 ∣ Nat.card G
    · obtain ⟨M, hMn, hMp, hM⟩ := exists_normal_17 hodd h17 hN
      have hmul : Nat.card M * Nat.card (G ⧸ M) = Nat.card G := M.card_mul_index
      have hMpos : 0 < Nat.card M := Nat.card_pos
      have hQpos : 0 < Nat.card (G ⧸ M) := Nat.card_pos
      have hM1 : 1 < Nat.card M := by
        have : Nat.card M ≠ 1 := fun h => hM (card_eq_one.1 h)
        omega
      have hlt : Nat.card (G ⧸ M) < n := by rw [← hcard, ← hmul]; nlinarith
      have hNq : Nat.card (G ⧸ M) ^ 2 ≤ 17 * commPairs (G ⧸ M) := by
        have h1 := commPairs_le_quotient M
        have h2 : Nat.card M ^ 2 * Nat.card (G ⧸ M) ^ 2 ≤
            Nat.card M ^ 2 * (17 * commPairs (G ⧸ M)) := by
          rw [← mul_pow, hmul]; nlinarith
        exact Nat.le_of_mul_le_mul_left h2 (by positivity)
      obtain ⟨Q, hQn, hQp, hQi⟩ := ih _ hlt (G ⧸ M) rfl
        (hodd.of_dvd_nat (M.card_quotient_dvd_card)) hNq
      refine ⟨Q.comap (QuotientGroup.mk' M), hQn.comap _, ?_, ?_⟩
      · exact hQp.comap_of_ker_isPGroup _ (by rw [QuotientGroup.ker_mk']; exact hMp)
      · rwa [index_comap_of_surjective _ (QuotientGroup.mk'_surjective M)]
    · exact ⟨⊥, inferInstance, IsPGroup.of_bot, by rwa [index_bot]⟩

end main

section final

variable {G : Type*} [Group G]

theorem mem_of_pow_mem_coprime {L : Subgroup G} {y : G} {a b : ℕ} (hab : Nat.Coprime a b)
    (ha : y ^ a ∈ L) (hb : y ^ b ∈ L) : y ∈ L := by
  have h := Nat.gcd_eq_gcd_ab a b
  rw [hab] at h
  have : y = (y ^ a) ^ (a.gcdA b) * (y ^ b) ^ (a.gcdB b) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← h]; simp
  rw [this]
  exact L.mul_mem (L.zpow_mem ha _) (L.zpow_mem hb _)

theorem coprime17 {m : ℕ} (hm : ¬ 17 ∣ m) (k : ℕ) : Nat.Coprime (17 ^ k) m :=
  Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd fact17.out).2 hm)

/-- A 17'-element that lies in `P C(P)` centralizes the 17-group `P`. -/
theorem mem_centralizer_of_mem_sup {P : Subgroup G} [P.Normal] (hP : IsPGroup 17 P)
    {s : G} {m : ℕ} (hsm : s ^ m = 1) (hm : ¬ 17 ∣ m)
    (hs : s ∈ P ⊔ centralizer (P : Set G)) : s ∈ centralizer (P : Set G) := by
  obtain ⟨u, hu, c, hc, rfl⟩ := mem_sup_of_normal_left.1 hs
  have huc : Commute u c := (mem_centralizer_iff.1 hc u hu)
  rw [huc.mul_pow] at hsm
  obtain ⟨k, hk⟩ := hP ⟨u, hu⟩
  have hk' : u ^ 17 ^ k = 1 := congrArg Subtype.val hk
  have h1 : u ^ m ∈ centralizer (P : Set G) := by
    rw [eq_inv_of_mul_eq_one_left hsm]
    exact inv_mem (pow_mem hc m)
  have h2 : u ∈ centralizer (P : Set G) :=
    mem_of_pow_mem_coprime (coprime17 hm k) (by rw [hk']; exact one_mem _) h1
  exact mul_mem h2 hc

/-- A 17'-element that acts nontrivially on the normal 17-subgroup `P` of a group of odd order
centralizes a subgroup of `P` of index at least `17²`. -/
theorem relIndex_ge_289 [Finite G] (hodd : Odd (Nat.card G)) {P : Subgroup G} [hPn : P.Normal]
    (hP : IsPGroup 17 P) {s : G} {m : ℕ} (hsm : s ^ m = 1) (hm : ¬ 17 ∣ m)
    (hs : s ∉ centralizer (P : Set G)) : 289 ≤ (cent s).relIndex P := by
  have hnle : ¬ P ≤ cent s := fun h => hs (mem_centralizer_iff.2 fun u hu => (mem_cent.1 (h hu)).symm)
  obtain ⟨e, he⟩ := IsPGroup.iff_card.1 hP
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow fact17.out).1 (he ▸ relIndex_dvd_card (cent s) P)
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact hnle (relIndex_eq_one.1 (by simpa using hj))
  by_cases hj1 : j = 1
  · exfalso
    rw [hj1, pow_one] at hj
    set C := cent s with hC
    set Z := zpowers s with hZ
    set E := P ⊔ Z with hE
    have hZC : Z ≤ C := by rw [hZ, zpowers_le]; exact self_mem_cent s
    have hPE : P ≤ E := le_sup_left
    have hZE : Z ≤ E := le_sup_right
    have a1 : P.relIndex E = P.relIndex Z := relIndex_sup_left Z P
    have a2 : (C ⊓ P).relIndex E = 17 * P.relIndex E := by
      rw [← relIndex_mul_relIndex (C ⊓ P) P E inf_le_right hPE, inf_relIndex_right, hj]
    have a3 : (C ⊓ P).relIndex E = P.relIndex (C ⊓ E) * C.relIndex E := by
      rw [← relIndex_mul_relIndex (C ⊓ P) (C ⊓ E) E (inf_le_inf_left _ hPE) inf_le_right,
        inf_relIndex_right]
      congr 1
      rw [← inf_relIndex_right (C ⊓ P), ← inf_relIndex_right P]
      congr 1
      ext x; simp only [mem_inf]; tauto
    have hne : ∀ K : Subgroup G, P.relIndex K ≠ 0 := fun K => by
      intro h
      have := relIndex_dvd_card P K
      rw [h, zero_dvd_iff] at this
      exact Nat.card_pos.ne' this
    have a4 : P.relIndex Z ≤ P.relIndex (C ⊓ E) :=
      relIndex_le_of_le_right (le_inf hZC hZE) (hne _)
    have a5 : P.relIndex (C ⊓ E) ≤ P.relIndex E := relIndex_le_of_le_right inf_le_right (hne _)
    have a6 : P.relIndex (C ⊓ E) = P.relIndex E := le_antisymm a5 (a1 ▸ a4)
    have a7 : C.relIndex E = 17 := by
      rw [a2, a6, mul_comm] at a3
      exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (hne E)) a3).symm
    have hn : (C.subgroupOf E).Normal :=
      normal_of_index17 (hodd.of_dvd_nat (card_subgroup_dvd_card E)) _ a7
    have hsE : s ∈ E := hZE (mem_zpowers s)
    refine hnle fun u hu => ?_
    have h1 : Commute s (u * s * u⁻¹) := by
      have := hn.conj_mem ⟨s, hsE⟩ (mem_subgroupOf.2 (self_mem_cent s)) ⟨u, hPE hu⟩
      exact mem_cent.1 (mem_subgroupOf.1 this)
    have hw : u * s * u⁻¹ * s⁻¹ ∈ P := by
      have : u * s * u⁻¹ * s⁻¹ = u * (s * u⁻¹ * s⁻¹) := by group
      rw [this]
      exact P.mul_mem hu (hPn.conj_mem _ (P.inv_mem hu) s)
    have h2 : Commute (u * s * u⁻¹ * s⁻¹) s :=
      (h1.symm.mul_left ((Commute.refl s).inv_left))
    have h3 : (u * s * u⁻¹ * s⁻¹) ^ m = 1 := by
      have h4 : (u * s * u⁻¹ * s⁻¹ * s) ^ m = 1 := by
        rw [inv_mul_cancel_right, conj_pow, hsm]; simp
      rwa [h2.mul_pow, hsm, mul_one] at h4
    obtain ⟨k, hk⟩ := hP ⟨_, hw⟩
    have hk' : (u * s * u⁻¹ * s⁻¹) ^ 17 ^ k = 1 := congrArg Subtype.val hk
    have h5 : u * s * u⁻¹ * s⁻¹ ∈ (⊥ : Subgroup G) :=
      mem_of_pow_mem_coprime (coprime17 hm k) (by rw [hk']; exact one_mem _)
        (by rw [h3]; exact one_mem _)
    rw [mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h5
    exact mem_cent.2 h5.symm
  · rw [hj]
    calc 289 = 17 ^ 2 := by norm_num
      _ ≤ 17 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The same bound for every element outside `P C(P)` when `P` is a normal Sylow 17-subgroup. -/
theorem relIndex_ge_289' [Finite G] (hodd : Odd (Nat.card G)) {P : Subgroup G} [hPn : P.Normal]
    (hP : IsPGroup 17 P) (hPi : ¬ 17 ∣ P.index) {y : G}
    (hy : y ∉ P ⊔ centralizer (P : Set G)) : 289 ≤ (cent y).relIndex P := by
  obtain ⟨a, m, hm, ham⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos y).ne' 17 (by norm_num)
  have hy1 : y ^ (17 ^ a * m) = 1 := ham ▸ pow_orderOf_eq_one y
  have ht : y ^ m ∈ P := by
    rw [← QuotientGroup.eq_one_iff, ← mem_bot]
    have h1 : ((y ^ m : G) : G ⧸ P) ^ 17 ^ a = 1 := by
      rw [← QuotientGroup.mk_pow, ← pow_mul, mul_comm, hy1]; rfl
    have h2 : ((y ^ m : G) : G ⧸ P) ^ P.index = 1 := pow_card_eq_one'
    exact mem_of_pow_mem_coprime (coprime17 hPi a) (by rw [h1]; exact one_mem _)
      (by rw [h2]; exact one_mem _)
  have hs : y ^ 17 ^ a ∉ centralizer (P : Set G) := fun h =>
    hy (mem_of_pow_mem_coprime (coprime17 hm a) (Subgroup.mem_sup_right h) (Subgroup.mem_sup_left ht))
  have h1 := relIndex_ge_289 hodd hP (s := y ^ 17 ^ a) (m := m) (by rw [← pow_mul, hy1]) hm hs
  refine h1.trans (relIndex_le_of_le_left (cent_le_cent_pow y _) ?_)
  intro h
  have := relIndex_dvd_card (cent y) P
  rw [h, zero_dvd_iff] at this
  exact Nat.card_pos.ne' this

theorem mul_card_le_of_le_relIndex [Finite G] {C K : Subgroup G} {c : ℕ} (h : c ≤ C.relIndex K) :
    c * Nat.card (C ⊓ K : Subgroup G) ≤ Nat.card K := by
  rw [← relIndex_mul_card C K]; exact Nat.mul_le_mul_right _ h

/-- A centre of index 1 forces commutativity. -/
theorem comm_of_center_eq_top (h : center G = ⊤) (a b : G) : a * b = b * a :=
  (mem_center_iff.1 (h ▸ mem_top a : a ∈ center G) b).symm

theorem index_cent_ne_one {g : G} (hg : g ∉ center G) : (cent g).index ≠ 1 := by
  intro h
  rw [index_eq_one] at h
  exact hg (mem_center_iff.2 fun x => (mem_cent.1 (h ▸ mem_top x : x ∈ cent g)).symm)

/-- Nonabelian groups of odd order have `cp ≤ 7/15`. -/
theorem odd_nonabelian_bound [Finite G] (hodd : Odd (Nat.card G))
    (hna : ¬ ∀ a b : G, a * b = b * a) : 15 * commPairs G ≤ 7 * Nat.card G ^ 2 := by
  have h1 := commPairs_center_bound (G := G) 3 (fun g hg => by
    have h := index_cent_ne_one hg
    have h' : Odd (cent g).index := hodd.of_dvd_nat (cent g).index_dvd_card
    have h3 : 3 ≤ (cent g).index := by obtain ⟨t, ht⟩ := h'; omega
    rw [← (cent g).index_mul_card]; exact Nat.mul_le_mul_right _ h3)
  have h5 : 5 ≤ (center G).index := by
    have h' : Odd (center G).index := hodd.of_dvd_nat (center G).index_dvd_card
    have n1 : (center G).index ≠ 1 := fun h => hna (comm_of_center_eq_top (index_eq_one.1 h))
    have n3 : (center G).index ≠ 3 := fun h => by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have hc : IsCyclic (G ⧸ center G) := isCyclic_of_prime_card (p := 3) h
      have hM := MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center
        (QuotientGroup.mk' (center G)) (by rw [QuotientGroup.ker_mk'])
      exact hna fun a b => hM.is_comm.comm a b
    obtain ⟨t, ht⟩ := h'; omega
  have h2 := (center G).index_mul_card
  have h3 : 5 * Nat.card (center G) ≤ Nat.card G := by
    rw [← h2]; exact Nat.mul_le_mul_right _ h5
  nlinarith [Nat.mul_le_mul_right (Nat.card G) h3]

/-- Nonabelian 17-groups have `cp ≤ 33/289`. -/
theorem pgroup_nonabelian_bound [Finite G] (hp : IsPGroup 17 G)
    (hna : ¬ ∀ a b : G, a * b = b * a) : 289 * commPairs G ≤ 33 * Nat.card G ^ 2 := by
  have hidx : ∀ H : Subgroup G, H.index ≠ 1 → 17 ≤ H.index := by
    intro H hH
    obtain ⟨k, hk⟩ := hp.index H
    have hk0 : k ≠ 0 := by rintro rfl; exact hH (by simpa using hk)
    rw [hk]
    calc 17 = 17 ^ 1 := by norm_num
      _ ≤ 17 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 := commPairs_center_bound (G := G) 17 (fun g hg => by
    rw [← (cent g).index_mul_card]
    exact Nat.mul_le_mul_right _ (hidx _ (index_cent_ne_one hg)))
  have h3 : 17 * Nat.card (center G) ≤ Nat.card G := by
    rw [← (center G).index_mul_card]
    exact Nat.mul_le_mul_right _ (hidx _ fun h => hna (comm_of_center_eq_top (index_eq_one.1 h)))
  nlinarith [Nat.mul_le_mul_right (Nat.card G) h3]

/-- No 17-group has commuting probability 1/17. -/
theorem pgroup_ne [Finite G] (hp : IsPGroup 17 G) : 17 * commPairs G ≠ Nat.card G ^ 2 := by
  intro h
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hp
  have h3 : ¬ 3 ∣ Nat.card G := by
    rw [hk]; intro h
    have := Nat.prime_three.dvd_of_dvd_pow h
    norm_num at this
  have h1 := commPairs_mod_three h3
  have h2 : Nat.card G ^ 2 ≡ 1 [MOD 3] := by
    rw [hk, ← pow_mul, mul_comm, pow_mul]
    have : (17 ^ 2) ^ k ≡ 1 ^ k [MOD 3] := Nat.ModEq.pow k (by decide)
    simpa using this
  rw [← h] at h2
  unfold Nat.ModEq at h1 h2
  omega

/-- The main theorem, in terms of commuting pairs. -/
theorem commPairs_ne [Finite G] (hodd : Odd (Nat.card G)) :
    17 * commPairs G ≠ Nat.card G ^ 2 := by
  intro hN
  obtain ⟨P, hPn, hP, hPi⟩ := exists_normal_sylow _ G rfl hodd hN.ge
  set L := P ⊔ centralizer (P : Set G) with hL
  have hPL : P ≤ L := le_sup_left
  have hrel : ∀ y ∉ L, 289 ≤ (cent y).relIndex P := fun y hy =>
    relIndex_ge_289' hodd hP hPi hy
  have hne : ∀ C K : Subgroup G, C.relIndex K ≠ 0 := fun C K h => by
    have := relIndex_dvd_card C K
    rw [h, zero_dvd_iff] at this
    exact Nat.card_pos.ne' this
  have hb := commPairs_bound L 289
    (fun y hy => by
      have := mul_card_le_of_le_relIndex (K := ⊤)
        ((hrel y hy).trans (relIndex_le_of_le_right le_top (hne _ _)))
      simpa using this)
    (fun y hy => mul_card_le_of_le_relIndex
      ((hrel y hy).trans (relIndex_le_of_le_right hPL (hne _ _))))
  have hLpos : 0 < Nat.card L := Nat.card_pos
  have hmul := L.index_mul_card
  have hLodd : Odd (Nat.card L) := hodd.of_dvd_nat (card_subgroup_dvd_card L)
  have hiodd : Odd L.index := hodd.of_dvd_nat L.index_dvd_card
  have hLle : commPairs L ≤ Nat.card L ^ 2 := commPairs_le_sq
  have hi : L.index < 5 := by
    by_contra h
    have h5 : 5 * Nat.card L ≤ Nat.card G := by
      rw [← hmul]; exact Nat.mul_le_mul_right _ (not_lt.1 h)
    nlinarith
  have hi' : L.index = 1 ∨ L.index = 3 := by obtain ⟨t, ht⟩ := hiodd; omega
  rcases hi' with h1 | h3
  · -- `G = P C(P)`, so `G = P × H`
    have hLtop : L = ⊤ := index_eq_one.1 h1
    obtain ⟨e, he⟩ := IsPGroup.iff_card.1 hP
    obtain ⟨H, hH⟩ := exists_right_complement'_of_coprime (N := P) (he ▸ coprime17 hPi e)
    have hHc : ¬ 17 ∣ Nat.card H := by rw [← hH.symm.index_eq_card]; exact hPi
    have hcent : ∀ (u : P) (h : H), Commute (P.subtype u) (H.subtype h) := by
      intro u h
      have hh : (h : G) ∈ centralizer (P : Set G) :=
        mem_centralizer_of_mem_sup hP (m := Nat.card H)
          (by have := pow_card_eq_one' (x := h); exact congrArg Subtype.val this) hHc
          (by rw [← hL, hLtop]; exact mem_top _)
      exact mem_centralizer_iff.1 hh u u.2
    let f : P × H →* G := MonoidHom.noncommCoprod P.subtype H.subtype hcent
    have hf : Function.Bijective f := hH
    have hcP : commPairs G = commPairs P * commPairs H := by
      rw [← commPairs_prod, commPairs_congr (MulEquiv.ofBijective f hf)]
    have hcard : Nat.card G = Nat.card P * Nat.card H := hH.card_mul_card.symm
    have hHodd : Odd (Nat.card H) := hodd.of_dvd_nat (card_subgroup_dvd_card H)
    have hPpos : 0 < Nat.card P := Nat.card_pos
    have hHpos : 0 < Nat.card H := Nat.card_pos
    rw [hcP, hcard, mul_pow] at hN
    by_cases hPa : ∀ a b : P, a * b = b * a
    · rw [commPairs_of_comm hPa] at hN
      have h2 : 17 * commPairs H = Nat.card H ^ 2 :=
        Nat.eq_of_mul_eq_mul_left (show 0 < Nat.card P ^ 2 by positivity) (by linarith)
      exact hHc (fact17.out.dvd_of_dvd_pow (Dvd.intro _ h2))
    · by_cases hHa : ∀ a b : H, a * b = b * a
      · rw [commPairs_of_comm hHa] at hN
        have h2 : 17 * commPairs P = Nat.card P ^ 2 :=
          Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card H ^ 2 by positivity) (by linarith)
        exact pgroup_ne hP h2
      · have b1 := pgroup_nonabelian_bound hP hPa
        have b2 := odd_nonabelian_bound hHodd hHa
        have b3 := Nat.mul_le_mul b1 b2
        have b4 : 0 < Nat.card P ^ 2 * Nat.card H ^ 2 := by positivity
        nlinarith
  · -- index 3
    rw [h3] at hmul
    by_cases hLa : ∀ a b : L, a * b = b * a
    · have h4 := commPairs_subgroup_le L
      rw [commPairs_of_comm hLa] at h4
      nlinarith
    · have h4 := odd_nonabelian_bound hLodd hLa
      nlinarith

end final

/-- **Kourovka Notebook, Problem 21.88 (D. MacHale).** There is no finite nonabelian group `G` of
odd order, with `k(G)` conjugacy classes, such that `k(G)/|G| = 1/17`. -/
theorem kourovka_21_88 :
    ¬ ∃ (G : Type*) (_ : Group G) (_ : Finite G), (∃ a b : G, a * b ≠ b * a) ∧
      Odd (Nat.card G) ∧ (Nat.card (ConjClasses G) : ℚ) / Nat.card G = 1 / 17 := by
  rintro ⟨G, _, _, -, hodd, h⟩
  apply commPairs_ne hodd
  have hpos : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [div_eq_div_iff hpos (by norm_num), one_mul] at h
  have h' : Nat.card (ConjClasses G) * 17 = Nat.card G := by exact_mod_cast h
  rw [commPairs_eq, ← h']; ring

/-- The same statement with Mathlib's commuting probability; "nonabelian" is not needed. -/
theorem commProb_ne_one_div_seventeen (G : Type*) [Group G] [Finite G]
    (hodd : Odd (Nat.card G)) : commProb G ≠ 1 / 17 := by
  intro h
  refine kourovka_21_88 ⟨G, inferInstance, inferInstance, ?_, hodd, by rwa [← commProb_def']⟩
  by_contra hab
  push Not at hab
  have : commProb G = 1 := commProb_eq_one_iff.2 ⟨⟨hab⟩⟩
  rw [this] at h; norm_num at h

end Kourovka2188
