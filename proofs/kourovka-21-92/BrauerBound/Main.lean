module

public import BrauerBound.Group
public import BrauerBound.Brauer

@[expose] public section

/-!
# 23 classes of elements of order prime to 5

The 23 elements `RR` are told apart by the numbers of fixed points of their powers, except for seven
pairs `r, r⁻¹`; there a power of `r` is one of the elements `h3`, `h4` of order 3, which are not
conjugate to their inverses.
-/

namespace BrauerBound

open Subgroup

set_option maxRecDepth 100000
set_option Elab.async false

/-- number of fixed points -/
def fixc (f : ℕ → ℕ) : ℕ := (Finset.univ.filter fun x : Fin 42 => f (9 * (x : ℕ)) = 9 * (x : ℕ)).card

theorem fixc_eq {f : ℕ → ℕ} {g : V} (h : Act f g) :
    fixc f = (Finset.univ.filter fun x => g x = x).card := by
  unfold fixc
  congr 1
  ext x
  rw [Finset.mem_filter, Finset.mem_filter, h x]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, Fin.ext (by omega)⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]⟩

theorem fix_conj (g x : V) : (Finset.univ.filter fun i => (g * x * g⁻¹) i = i).card =
    (Finset.univ.filter fun i => x i = i).card := by
  refine Finset.card_bij (fun i _ => g⁻¹ i) ?_ ?_ ?_
  · intro i hi
    have h1 := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h2 : g (x (g⁻¹ i)) = i := h1
    exact g.injective (h2.trans (g.apply_symm_apply i).symm)
  · intro i _ j _ h
    exact g⁻¹.injective h
  · intro j hj
    have h1 := (Finset.mem_filter.mp hj).2
    refine ⟨g j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, g.symm_apply_apply j⟩
    change g (x (g⁻¹ (g j))) = g j
    rw [show g⁻¹ (g j) = j from g.symm_apply_apply j, h1]

/-- numbers of fixed points of the first eight powers -/
def sig (c : ℕ) : List ℕ := (List.range 8).map fun k => fixc (at' c 0)^[k + 1]

/-- the values of `sig` -/
def SIG : List (List ℕ) := [
  [42, 42, 42, 42, 42, 42, 42, 42],
  [10, 42, 10, 42, 10, 42, 10, 42],
  [6, 6, 42, 6, 6, 42, 6, 6],
  [2, 10, 2, 42, 2, 10, 2, 42],
  [0, 0, 0, 0, 0, 0, 42, 0],
  [0, 42, 0, 42, 0, 42, 0, 42],
  [0, 6, 0, 6, 0, 42, 0, 6],
  [0, 2, 0, 10, 0, 2, 0, 42],
  [0, 10, 0, 42, 0, 10, 0, 42],
  [12, 12, 42, 12, 12, 42, 12, 12],
  [12, 12, 42, 12, 12, 42, 12, 12],
  [4, 12, 10, 12, 4, 42, 4, 12],
  [4, 12, 10, 12, 4, 42, 4, 12],
  [0, 0, 42, 0, 0, 42, 0, 0],
  [0, 0, 42, 0, 0, 42, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 12, 0, 12, 0, 42, 0, 12],
  [0, 12, 0, 12, 0, 42, 0, 12],
  [0, 4, 0, 12, 0, 10, 0, 12],
  [0, 4, 0, 12, 0, 10, 0, 12],
  [0, 0, 0, 0, 0, 42, 0, 0],
  [0, 0, 0, 0, 0, 42, 0, 0]]

theorem sig_ok : RR.map sig = SIG := by decide +kernel

/-- the elements are in the group, and their orders divide 168 -/
def chkR : Bool :=
  allB (fun i => cond (eq42 (at' (nth 0 RR i) 0) (up UU (nth 0 RU i)))
    (eq5 (at' (nth 0 RR i) 0)^[168] (fun x => x)) false) 23

theorem chkR_ok : chkR = true := by decide +kernel

/-- element number `i` -/
noncomputable def rr (i : ℕ) : V := el Grp (nth 0 RR i) 0

theorem rr_good {i : ℕ} (hi : i < 23) : Good Grp (nth 0 RR i) 0 ∧ rr i ^ 168 = 1 := by
  have h := allB_iff.mp chkR_ok i hi
  rw [cond_and] at h
  obtain ⟨u, hu, hua⟩ := up_good uok (nth 0 RU i)
  have hg : Good Grp (nth 0 RR i) 0 := ⟨u, hu, hua.of_eq42 h.1⟩
  exact ⟨hg, (eq5_iff base (Grp.pow_mem (el_mem _ _) 168) Grp.one_mem (hg.act.iterate 168) Act.id).mp h.2⟩

theorem rr_mem (i : ℕ) : rr i ∈ Grp := el_mem _ _

theorem sig_conj {i j : ℕ} (hi : i < 23) (hj : j < 23) {g : V} (h : g * rr i * g⁻¹ = rr j) :
    sig (nth 0 RR i) = sig (nth 0 RR j) := by
  unfold sig
  refine List.map_congr_left fun k _ => ?_
  rw [fixc_eq ((rr_good hi).1.act.iterate (k + 1)), fixc_eq ((rr_good hj).1.act.iterate (k + 1))]
  change _ = (Finset.univ.filter fun x => (rr j ^ (k + 1)) x = x).card
  rw [← h, conj_pow, fix_conj]; rfl

theorem h3_ord : chkOrd h3 hu3 3 = true := by decide +kernel
theorem h4_ord : chkOrd h4 hu4 3 = true := by decide +kernel

/-- `r * s = 1` and `r ^ e = h` -/
def chkPair (r s e h : ℕ) : Bool :=
  cond (eq5 (fun x => at' r 0 (at' s 0 x)) (fun x => x)) (eq5 (at' r 0)^[e] (at' h 0)) false

theorem pair_of_chk {i e h hu : ℕ} (hi : i + 1 < 23) (ho : chkOrd h hu 3 = true)
    (hc : ∀ g ∈ Grp, g * el Grp h 0 ≠ el Grp h 0 * (el Grp h 0 * g))
    (c : chkPair (nth 0 RR i) (nth 0 RR (i + 1)) e h = true) {g : V} (hg : g ∈ Grp) :
    g * rr i * g⁻¹ ≠ rr (i + 1) := by
  intro hcon
  obtain ⟨h1, h2⟩ := ord_of_chk (n := 3) ho
  unfold chkPair at c
  rw [cond_and] at c
  have g1 := (rr_good (i := i) (by omega)).1.act
  have g2 := (rr_good hi).1.act
  have c1 : rr i * rr (i + 1) = 1 := (eq5_iff base (Grp.mul_mem (rr_mem _) (rr_mem _)) Grp.one_mem
    (g1.comp g2) Act.id).mp c.1
  have c2 : rr i ^ e = el Grp h 0 := (eq5_iff base (Grp.pow_mem (rr_mem _) e) (el_mem _ _)
    (g1.iterate e) h1.act).mp c.2
  have c3 : rr (i + 1) = (rr i)⁻¹ := (inv_eq_of_mul_eq_one_right c1).symm
  have h3 : el Grp h 0 ^ 3 = 1 := h2 ▸ pow_orderOf_eq_one _
  have h4 : (el Grp h 0)⁻¹ = el Grp h 0 * el Grp h 0 := by
    rw [inv_eq_iff_mul_eq_one, ← mul_assoc, ← pow_three', h3]
  have h5 : g * el Grp h 0 * g⁻¹ = (el Grp h 0)⁻¹ := by
    rw [← c2, ← conj_pow, hcon, c3, inv_pow]
  apply hc g hg
  rw [h4] at h5
  rw [← mul_assoc, ← h5, inv_mul_cancel_right]

theorem h3_ne1 : el Grp h3 0 ≠ 1 := fun h => by
  have := (ord_of_chk (n := 3) h3_ord).2; rw [h, orderOf_one] at this; omega
theorem h4_ne1 : el Grp h4 0 ≠ 1 := fun h => by
  have := (ord_of_chk (n := 3) h4_ord).2; rw [h, orderOf_one] at this; omega

theorem pair9 : chkPair (nth 0 RR 9) (nth 0 RR 10) 1 h4 = true := by decide +kernel
theorem pair11 : chkPair (nth 0 RR 11) (nth 0 RR 12) 2 h4 = true := by decide +kernel
theorem pair13 : chkPair (nth 0 RR 13) (nth 0 RR 14) 1 h3 = true := by decide +kernel
theorem pair15 : chkPair (nth 0 RR 15) (nth 0 RR 16) 7 h3 = true := by decide +kernel
theorem pair17 : chkPair (nth 0 RR 17) (nth 0 RR 18) 2 h4 = true := by decide +kernel
theorem pair19 : chkPair (nth 0 RR 19) (nth 0 RR 20) 4 h4 = true := by decide +kernel
theorem pair21 : chkPair (nth 0 RR 21) (nth 0 RR 22) 2 h3 = true := by decide +kernel

/-- the first members of the seven pairs -/
def PP : List ℕ := [9, 11, 13, 15, 17, 19, 21]

theorem pairs : ∀ i ∈ PP, ∀ g ∈ Grp, g * rr i * g⁻¹ ≠ rr (i + 1) := by
  intro i hi g hg
  simp only [PP, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pair_of_chk (by norm_num) h4_ord (cen4.2.2.2 rfl h4_ne1) pair9 hg
  · exact pair_of_chk (by norm_num) h4_ord (cen4.2.2.2 rfl h4_ne1) pair11 hg
  · exact pair_of_chk (by norm_num) h3_ord (cen3.2.2.2 rfl h3_ne1) pair13 hg
  · exact pair_of_chk (by norm_num) h3_ord (cen3.2.2.2 rfl h3_ne1) pair15 hg
  · exact pair_of_chk (by norm_num) h4_ord (cen4.2.2.2 rfl h4_ne1) pair17 hg
  · exact pair_of_chk (by norm_num) h4_ord (cen4.2.2.2 rfl h4_ne1) pair19 hg
  · exact pair_of_chk (by norm_num) h3_ord (cen3.2.2.2 rfl h3_ne1) pair21 hg

theorem sep : ∀ i j : Fin 23, i ≠ j → nth [] SIG i ≠ nth [] SIG j ∨
    ((i : ℕ) ∈ PP ∧ (j : ℕ) = i + 1) ∨ ((j : ℕ) ∈ PP ∧ (i : ℕ) = j + 1) := by decide +kernel

theorem nth_map {α β : Type} (d : α) (e : β) (f : α → β) (l : List α) {i : ℕ} (hi : i < l.length) :
    nth e (l.map f) i = f (nth d l i) := by
  induction l generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (by simpa using hi)

theorem nth_SIG {i : ℕ} (hi : i < 23) : nth [] SIG i = sig (nth 0 RR i) := by
  rw [← sig_ok]; exact nth_map 0 [] sig RR hi

/-- the 23 elements are pairwise not conjugate in the group -/
theorem rr_not_conj {i j : Fin 23} (hij : i ≠ j) {g : V} (hg : g ∈ Grp) :
    g * rr i * g⁻¹ ≠ rr j := by
  intro h
  rcases sep i j hij with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h1 (by rw [nth_SIG i.2, nth_SIG j.2]; exact sig_conj i.2 j.2 h)
  · exact pairs i h1 g hg (by rw [h, h2])
  · refine pairs j h1 g⁻¹ (Grp.inv_mem hg) ?_
    rw [← h2, ← h]; group

theorem rr_coprime (i : Fin 23) : (orderOf (rr i)).Coprime 5 := by
  have h1 : orderOf (rr i) ∣ 168 := orderOf_dvd_of_pow_eq_one (rr_good i.2).2
  exact Nat.Coprime.coprime_dvd_left h1 (by norm_num)

end BrauerBound

/-!
# Kourovka Notebook 21.92 (Malle, Navarro, Robinson): the answer is no

**Question.** Let `p` be a prime and `G` a finite group.  Is the number of irreducible `p`-Brauer
characters of `G` at most the maximum of the numbers `k(H)` of conjugacy classes of the
`p'`-subgroups `H` of `G`?

`not_bounded` proves the negation of that statement.  The group is `Grp` (`PSL(3,4).6`, of order
120960), with `p = 5`: at least 23 irreducible 5-Brauer characters, and `k(H) ≤ 22` for every
subgroup `H` of order prime to 5.
-/

namespace BrauerBound

open Subgroup

/-- The set of irreducible `p`-Brauer characters of `G`.  The representations are over an algebraic
closure `k` of the field with `p` elements; the eigenvalues are lifted to characteristic 0 by the
Teichmüller map from `k` to the ring of Witt vectors of `k`. -/
noncomputable def IBr (p : ℕ) [Fact p.Prime] (G : Type) [Group G] :
    Set ({g : G // (orderOf g).Coprime p} → WittVector p (AlgebraicClosure (ZMod p))) :=
  IBrLift G p (WittVector.teichmuller p : AlgebraicClosure (ZMod p) →* _)

/-- The conjecture: for every prime `p` and every finite group `G` some subgroup `H` of order prime
to `p` has at least as many conjugacy classes as `G` has irreducible `p`-Brauer characters. -/
def Conjecture2192 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G],
    ∃ H : Subgroup G, ¬ p ∣ Nat.card H ∧ (IBr p G).encard ≤ (Nat.card (ConjClasses H) : ℕ∞)

theorem card_conjClasses_congr {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    Nat.card (ConjClasses A) = Nat.card (ConjClasses B) := by
  refine Nat.card_congr (Equiv.ofBijective (ConjClasses.map (e : A →* B)) ⟨?_, ?_⟩)
  · intro a b
    obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective a
    obtain ⟨y, rfl⟩ := ConjClasses.mk_surjective b
    intro h
    have h' := ConjClasses.mk_eq_mk_iff_isConj.mp h
    refine ConjClasses.mk_eq_mk_iff_isConj.mpr ?_
    obtain ⟨c, hc⟩ := isConj_iff.mp h'
    refine isConj_iff.mpr ⟨e.symm c, e.injective ?_⟩
    rw [map_mul, map_mul, map_inv, e.apply_symm_apply]
    exact hc
  · exact ConjClasses.map_surjective e.surjective

/-- Every subgroup `H` of the group of order prime to 5 has at most 22 conjugacy classes. -/
theorem card_conjClasses_le (H : Subgroup Grp) (h5 : ¬ 5 ∣ Nat.card H) :
    Nat.card (ConjClasses H) ≤ 22 := by
  let e : H ≃* H.map Grp.subtype := H.equivMapOfInjective Grp.subtype Subtype.val_injective
  rw [card_conjClasses_congr e]
  refine kc_le ?_ ?_
  · rintro _ ⟨x, _, rfl⟩; exact x.2
  · rwa [← Nat.card_congr e.toEquiv]

/-- the 23 elements, in the group -/
noncomputable def rG (i : Fin 23) : Grp := ⟨rr i, rr_mem i⟩

theorem rG_coprime (i : Fin 23) : (orderOf (rG i)).Coprime 5 := by
  rw [← orderOf_injective Grp.subtype Subtype.val_injective (rG i)]; exact rr_coprime i

theorem rG_not_conj (i j : Fin 23) (h : i ≠ j) : ¬ IsConj (rG i) (rG j) := by
  intro hc
  obtain ⟨g, hg⟩ := isConj_iff.mp hc
  exact rr_not_conj h g.2 (congrArg Subtype.val hg)

/-- The group has at least 23 irreducible 5-Brauer characters, for every choice of an algebraically
closed field `k` of characteristic 5 and of a lift `τ` of its elements to a ring `R`. -/
theorem card_IBrLift {k : Type*} [Field k] [IsAlgClosed k] [CharP k 5] {R : Type*} [CommRing R]
    (red : R →+* k) (τ : k → R) (hτ : ∀ x, red (τ x) = x) : 23 ≤ (IBrLift Grp 5 τ).encard :=
  card_le_IBrLift red τ hτ rG rG_coprime rG_not_conj

theorem card_IBr : 23 ≤ (IBr 5 Grp).encard := by
  have : CharP (AlgebraicClosure (ZMod 5)) 5 := inferInstance
  exact card_IBrLift (WittVector.constantCoeff (p := 5)) _ fun x => WittVector.teichmuller_coeff_zero 5 x

/-- **Kourovka 21.92 has a negative answer.** -/
theorem not_bounded : ¬ Conjecture2192 := by
  intro h
  obtain ⟨H, h5, hH⟩ := h 5 Grp
  have h1 := card_IBr.trans hH
  have h2 := card_conjClasses_le H h5
  have h3 : 23 ≤ Nat.card (ConjClasses H) := by exact_mod_cast h1
  omega

/-- The same with classes of elements of order prime to 5 in place of Brauer characters. -/
theorem classes_version (H : Subgroup Grp) (h5 : ¬ 5 ∣ Nat.card H) :
    Nat.card (ConjClasses H) <
      Nat.card {c : ConjClasses Grp // ∃ g, (orderOf g).Coprime 5 ∧ ConjClasses.mk g = c} := by
  refine (Nat.lt_succ_of_le (card_conjClasses_le H h5)).trans_le ?_
  have : Function.Injective (fun i : Fin 23 =>
      (⟨ConjClasses.mk (rG i), rG i, rG_coprime i, rfl⟩ :
        {c : ConjClasses Grp // ∃ g, (orderOf g).Coprime 5 ∧ ConjClasses.mk g = c})) := by
    intro i j h
    by_contra hij
    exact rG_not_conj i j hij (ConjClasses.mk_eq_mk_iff_isConj.mp (congrArg Subtype.val h))
  simpa using Nat.card_le_card_of_injective _ this

theorem card_group : Nat.card Grp = 120960 := card_Grp

end BrauerBound
