module

public import Mathlib

@[expose] public section

/-!
# Kourovka Notebook 9.43 a) (N. D. Podufalov): the planes need not be Galois planes

The archive entry asks whether the projective planes of order `p ^ n`, built from groups like the one in
the solution of 8.73, are always Galois planes (Russian text: "Будут ли полученные плоскости плоскостями
Галуа?").  The lines are the conjugates of a cyclic subgroup `C` whose order is a product of `p ^ n + 1`
different primes, and `p ^ n + 1` added lines; the points are the subgroups of prime order in the
conjugates of `C`, and one added point.

`Kourovka943.kourovka_9_43_a` gives such a group for `p = 3`, `n = 2` whose plane has order 9 and is not
isomorphic to the plane over any field.  The spread behind it is that of the near-field of order 9.  The
proof that it is not a Galois plane: it contains a Fano subplane, which forces characteristic 2.
-/

open Configuration
open scoped LinearAlgebra.Projectivization
open Projectivization

namespace Kourovka943

/-! ### Galois planes contain no Fano configuration unless the field has characteristic 2 -/

section Fano
variable {K : Type*} [Field K]

/-- the determinant of three vectors -/
def D (x y z : Fin 3 → K) : K :=
  x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0) + x 2 * (y 0 * z 1 - y 1 * z 0)

lemma exists_line_of_D_eq_zero {x y z : Fin 3 → K} (h : D x y z = 0) :
    ∃ w : Fin 3 → K, w ≠ 0 ∧ x ⬝ᵥ w = 0 ∧ y ⬝ᵥ w = 0 ∧ z ⬝ᵥ w = 0 := by
  have hdet : (Matrix.of ![x, y, z]).det = 0 := by
    rw [Matrix.det_fin_three, ← h]
    simp [D]
    ring
  obtain ⟨w, hw, hM⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨w, hw, ?_, ?_, ?_⟩
  · simpa [Matrix.mulVec] using congrFun hM 0
  · simpa [Matrix.mulVec] using congrFun hM 1
  · simpa [Matrix.mulVec] using congrFun hM 2

lemma D_ne_zero {x y z : Fin 3 → K} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    {l : ℙ K (Fin 3 → K)} (hxy : mk K x hx ≠ mk K y hy)
    (h1 : mk K x hx ∈ l) (h2 : mk K y hy ∈ l) (h3 : mk K z hz ∉ l) : D x y z ≠ 0 := by
  intro h
  obtain ⟨w, hw, a, b, c⟩ := exists_line_of_D_eq_zero h
  have hx' : mk K x hx ∈ mk K w hw := (orthogonal_mk hx hw).2 a
  have hy' : mk K y hy ∈ mk K w hw := (orthogonal_mk hy hw).2 b
  have hz' : mk K z hz ∈ mk K w hw := (orthogonal_mk hz hw).2 c
  rcases Nondegenerate.eq_or_eq h1 h2 hx' hy' with h | h
  · exact hxy h
  · exact h3 (h ▸ hz')

/-- A quadrangle `a b c d` whose three diagonal points `e f g` are collinear exists in the plane over
a field `K` only if `2 = 0` in `K`. -/
theorem two_eq_zero_of_fano {a b c d e f g ab cd ac bd ad bc efg : ℙ K (Fin 3 → K)}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : a ∈ ab) (h2 : b ∈ ab) (h3 : e ∈ ab) (h4 : c ∈ cd) (h5 : d ∈ cd) (h6 : e ∈ cd)
    (h7 : a ∈ ac) (h8 : c ∈ ac) (h9 : f ∈ ac) (h10 : b ∈ bd) (h11 : d ∈ bd) (h12 : f ∈ bd)
    (h13 : a ∈ ad) (h14 : d ∈ ad) (h15 : g ∈ ad) (h16 : b ∈ bc) (h17 : c ∈ bc) (h18 : g ∈ bc)
    (h19 : e ∈ efg) (h20 : f ∈ efg) (h21 : g ∈ efg)
    (n1 : c ∉ ab) (n2 : d ∉ ab) (n3 : d ∉ ac) (n4 : d ∉ bc) : (2 : K) = 0 := by
  have hl1 : ab ≠ cd := fun h => n1 (h ▸ h4)
  have hl2 : ac ≠ bd := fun h => n3 (h ▸ h11)
  have hl3 : ad ≠ bc := fun h => n4 (h ▸ h14)
  induction a with | h a ha =>
  induction b with | h b hb =>
  induction c with | h c hc =>
  induction d with | h d hd =>
  have hs := D_ne_zero ha hb hc hab h1 h2 n1
  have hr := D_ne_zero ha hb hd hab h1 h2 n2
  have hq := D_ne_zero ha hc hd hac h7 h8 n3
  have hp := D_ne_zero hb hc hd hbc h16 h17 n4
  set s := D a b c with hsdef
  set r := D a b d with hrdef
  set q := D a c d with hqdef
  set p := D b c d with hpdef
  have key : p • a - q • b + r • c - s • d = 0 := by
    ext j
    fin_cases j <;> simp [hsdef, hrdef, hqdef, hpdef, D] <;> ring
  have e0 : p • a - q • b ≠ 0 := by
    intro h
    have : D (p • a - q • b) b c = p * s := by simp [hsdef, D]; ring
    rw [h] at this
    exact mul_ne_zero hp hs (by rw [← this]; simp [D])
  have f0 : p • a + r • c ≠ 0 := by
    intro h
    have : D (p • a + r • c) b c = p * s := by simp [hsdef, D]; ring
    rw [h] at this
    exact mul_ne_zero hp hs (by rw [← this]; simp [D])
  have g0 : r • c - q • b ≠ 0 := by
    intro h
    have : D a (r • c - q • b) c = - (q * s) := by simp [hsdef, D]; ring
    rw [h] at this
    exact neg_ne_zero.2 (mul_ne_zero hq hs) (by rw [← this]; simp [D])
  have e1 : p • a - q • b = s • d - r • c := by
    rw [← sub_eq_zero, ← key]; abel
  have f1 : p • a + r • c = q • b + s • d := by
    rw [← sub_eq_zero, ← key]; abel
  have g1 : r • c - q • b = s • d - p • a := by
    rw [← sub_eq_zero, ← key]; abel
  have mem {v : Fin 3 → K} (hv : v ≠ 0) {l : ℙ K (Fin 3 → K)} :
      mk K v hv ∈ l ↔ v ⬝ᵥ l.rep = 0 := by
    conv_lhs => rw [← l.mk_rep]
    exact orthogonal_mk hv l.rep_nonzero
  have he : mk K _ e0 = e := by
    refine (Nondegenerate.eq_or_eq (l₁ := ab) (l₂ := cd) ?_ h3 ?_ h6).resolve_right hl1
    · rw [mem] at h1 h2 ⊢; simp [sub_dotProduct, h1, h2]
    · rw [mem] at h4 h5 ⊢; simp [e1, sub_dotProduct, h4, h5]
  have hf : mk K _ f0 = f := by
    refine (Nondegenerate.eq_or_eq (l₁ := ac) (l₂ := bd) ?_ h9 ?_ h12).resolve_right hl2
    · rw [mem] at h7 h8 ⊢; simp [add_dotProduct, h7, h8]
    · rw [mem] at h10 h11 ⊢; simp [f1, add_dotProduct, h10, h11]
  have hg : mk K _ g0 = g := by
    refine (Nondegenerate.eq_or_eq (l₁ := ad) (l₂ := bc) ?_ h15 ?_ h18).resolve_right hl3
    · rw [mem] at h13 h14 ⊢; simp [g1, sub_dotProduct, h13, h14]
    · rw [mem] at h16 h17 ⊢; simp [sub_dotProduct, h16, h17]
  rw [← he, mem] at h19
  rw [← hf, mem] at h20
  rw [← hg, mem] at h21
  simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at h19 h20 h21
  by_contra h2ne
  have ha0 : a ⬝ᵥ efg.rep = 0 := by
    have : 2 * (p * (a ⬝ᵥ efg.rep)) = 0 := by linear_combination h19 + h20 - h21
    simpa [h2ne, hp] using this
  have hb0 : b ⬝ᵥ efg.rep = 0 := by
    have : q * (b ⬝ᵥ efg.rep) = 0 := by linear_combination p * ha0 - h19
    simpa [hq] using this
  have hc0 : c ⬝ᵥ efg.rep = 0 := by
    have : r * (c ⬝ᵥ efg.rep) = 0 := by linear_combination h20 - p * ha0
    simpa [hr] using this
  have := (Nondegenerate.eq_or_eq (l₁ := ab) (l₂ := efg) h1 h2 ((mem ha).2 ha0) ((mem hb).2 hb0)).resolve_left hab
  exact n1 (this ▸ (mem hc).2 hc0)

end Fano


section Plane
variable {G : Type*} [Group G]

/-- The conjugate `g H g⁻¹`. -/
def conjBy (g : G) (H : Subgroup G) : Subgroup G := H.map (MulAut.conj g).toMonoidHom

/-- Lines: the conjugates of `C`, and one added line for every prime divisor of `|C|`. -/
def Line (C : Subgroup G) : Type _ :=
  {H : Subgroup G // ∃ g : G, H = conjBy g C} ⊕ {l : ℕ // l.Prime ∧ l ∣ Nat.card C}

/-- Points: the subgroups of prime order lying in some conjugate of `C`, and one added point. -/
def Point (C : Subgroup G) : Type _ :=
  {P : Subgroup G // (Nat.card P).Prime ∧ ∃ g : G, P ≤ conjBy g C} ⊕ Unit

/-- Incidence: inclusion of subgroups; the added line of the prime `l` consists of all points of
order `l` and the added point. -/
def Inc (C : Subgroup G) : Point C → Line C → Prop
  | .inl P, .inl H => P.1 ≤ H.1
  | .inl P, .inr l => Nat.card P.1 = l.1
  | .inr _, .inl _ => False
  | .inr _, .inr _ => True

instance (C : Subgroup G) : Membership (Point C) (Line C) := ⟨fun l p => Inc C p l⟩

end Plane

/-- `(P, L)` is a Galois plane: isomorphic to the projective plane over a field. -/
def IsGaloisPlane (P L : Type*) [Membership P L] : Prop :=
  ∃ (K : Type) (_ : Field K) (f : P ≃ ℙ K (Fin 3 → K)) (g : L ≃ ℙ K (Fin 3 → K)),
    ∀ p l, p ∈ l ↔ f p ∈ g l

/-- sanity check of the definition: the plane over a field is a Galois plane -/
theorem isGaloisPlane_field (K : Type) [Field K] :
    IsGaloisPlane (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) :=
  ⟨K, inferInstance, Equiv.refl _, Equiv.refl _, fun _ _ => Iff.rfl⟩

/-! ### The group -/

/-- ten primes, all congruent to 2 modulo 3; the first four are those of 8.73 -/
def r : Fin 10 → ℕ := ![2, 5, 11, 17, 23, 29, 41, 47, 53, 59]

lemma r_prime (i : Fin 10) : (r i).Prime := by
  fin_cases i <;> simp [r] <;> norm_num

instance (i : Fin 10) : Fact (r i).Prime := ⟨r_prime i⟩
instance (i : Fin 10) : NeZero (r i) := ⟨(r_prime i).ne_zero⟩

lemma r_inj : Function.Injective r := by decide

/-- `ω ^ a` for the regular automorphism `ω : (x, y) ↦ (-y, x - y)` of order 3 -/
def rot {R : Type*} [Ring R] (a : ZMod 3) (v : R × R) : R × R :=
  if a = 0 then v else if a = 1 then (-v.2, v.1 - v.2) else (v.2 - v.1, -v.1)

section rot
variable {R : Type*} [Ring R]
lemma rot_zero' (v : R × R) : rot 0 v = v := by simp [rot]
lemma rot_one' (v : R × R) : rot 1 v = (-v.2, v.1 - v.2) := by simp [rot]
lemma rot_two' (v : R × R) : rot 2 v = (v.2 - v.1, -v.1) := by
  simp [rot, show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide]
lemma cases3 (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
lemma rot_add (a : ZMod 3) (v w : R × R) : rot a (v + w) = rot a v + rot a w := by
  rcases cases3 a with rfl | rfl | rfl <;> ext <;> simp [rot_zero', rot_one', rot_two'] <;> abel
lemma rot_rot (a b : ZMod 3) (v : R × R) : rot a (rot b v) = rot (a + b) v := by
  rcases cases3 a with rfl | rfl | rfl <;> rcases cases3 b with rfl | rfl | rfl <;>
    simp only [show (1 : ZMod 3) + 1 = 2 by decide, show (1 : ZMod 3) + 2 = 0 by decide,
      show (2 : ZMod 3) + 1 = 0 by decide, show (2 : ZMod 3) + 2 = 1 by decide, zero_add, add_zero,
      rot_zero', rot_one', rot_two'] <;> ext <;> simp <;> abel
end rot

abbrev F (i : Fin 10) := ZMod (r i)
/-- `R i` is elementary abelian of order `(r i) ^ 4` -/
abbrev V (i : Fin 10) := (F i × F i) × (F i × F i)
abbrev B := ZMod 3 × ZMod 3
/-- `S` is elementary abelian of order `3 ^ 4` -/
abbrev S := B × B

def act (i : Fin 10) (b : B) (v : V i) : V i := (rot b.1 v.1, rot b.2 v.2)

lemma act_add (i) (b : B) (v w : V i) : act i b (v + w) = act i b v + act i b w := by
  ext : 1 <;> simp [act, rot_add]
lemma act_act (i) (b c : B) (v : V i) : act i b (act i c v) = act i (b + c) v := by
  ext : 1 <;> simp [act, rot_rot]
lemma act_zero (i) (v : V i) : act i 0 v = v := by
  ext : 1 <;> simp [act, rot_zero']

/-- `act i b` as an additive automorphism -/
def actE (i : Fin 10) (b : B) : V i ≃+ V i where
  toFun := act i b
  invFun := act i (-b)
  left_inv v := by rw [act_act, neg_add_cancel, act_zero]
  right_inv v := by rw [act_act, add_neg_cancel, act_zero]
  map_add' := act_add i b

/-- coefficients of the maps `S → S / K i`; `pi i (x, y) = y - M i x` for the nine matrices `M i` that
are zero or lie in the quaternion group in `GL(2,3)` (near-field of order 9), and `pi 9 (x, y) = x` -/
def m : Fin 10 → ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 :=
  ![(1, 0, 0, 0, 0), (1, 1, 0, 0, 1), (1, 2, 0, 0, 2), (1, 0, 2, 1, 0), (1, 0, 1, 2, 0),
    (1, 1, 1, 1, 2), (1, 2, 2, 2, 1), (1, 2, 1, 1, 1), (1, 1, 2, 2, 2), (0, 2, 0, 0, 2)]

def pi (i : Fin 10) (s : S) : B :=
  ((m i).1 * s.2.1 - ((m i).2.1 * s.1.1 + (m i).2.2.1 * s.1.2),
   (m i).1 * s.2.2 - ((m i).2.2.2.1 * s.1.1 + (m i).2.2.2.2 * s.1.2))

lemma pi_add (i) (s t : S) : pi i (s + t) = pi i s + pi i t := by
  ext <;> simp [pi] <;> ring
lemma pi_zero (i) : pi i 0 = 0 := by ext <;> simp [pi]
lemma pi_neg (i) (s : S) : pi i (-s) = - pi i s := by
  ext <;> simp [pi] <;> ring
lemma pi_sub (i) (s t : S) : pi i (s - t) = pi i s - pi i t := by
  rw [sub_eq_add_neg, pi_add, pi_neg, sub_eq_add_neg]

/-- two different members of the spread meet trivially -/
lemma spread_inj : ∀ i j : Fin 10, i ≠ j → ∀ s : S, pi i s = 0 → pi j s = 0 → s = 0 := by
  decide +kernel
/-- the spread covers `S` -/
lemma spread_cover : ∀ s : S, ∃ i, pi i s = 0 := by decide +kernel

lemma pi_pair_inj {i j : Fin 10} (h : i ≠ j) {s t : S} (h1 : pi i s = pi i t)
    (h2 : pi j s = pi j t) : s = t := by
  rw [← sub_eq_zero]
  exact spread_inj i j h _ (by rw [pi_sub, h1, sub_self]) (by rw [pi_sub, h2, sub_self])

lemma pi_pair_surj {i j : Fin 10} (h : i ≠ j) (b c : B) : ∃ s, pi i s = b ∧ pi j s = c := by
  have : Function.Surjective (fun s : S => ((pi i s, pi j s) : S)) :=
    Finite.injective_iff_surjective.mp fun s t hst => by
      simp only [Prod.mk.injEq] at hst
      exact pi_pair_inj h hst.1 hst.2
  obtain ⟨s, hs⟩ := this (b, c)
  simp only [Prod.mk.injEq] at hs
  exact ⟨s, hs⟩

/-- the group `G = (R 0 × ... × R 9) ⋊ S` -/
@[ext] structure Grp where
  n : ∀ i, V i
  s : S

namespace Grp

def actP (s : S) (n : ∀ i, V i) : ∀ i, V i := fun i => act i (pi i s) (n i)

lemma actP_add (s) (a b) : actP s (a + b) = actP s a + actP s b := by
  ext1 i; exact act_add _ _ _ _
lemma actP_actP (s t) (a) : actP s (actP t a) = actP (s + t) a := by
  ext1 i; simp only [actP, act_act, pi_add]
lemma actP_zero (a) : actP 0 a = a := by
  ext1 i; simp only [actP, pi_zero, act_zero]
lemma actP_zero' (s) : actP s 0 = 0 := by
  have := actP_add s 0 0; simpa using this
lemma actP_neg (s) (a) : actP s (-a) = - actP s a := by
  rw [eq_neg_iff_add_eq_zero, ← actP_add, neg_add_cancel, actP_zero']

instance : Mul Grp := ⟨fun x y => ⟨x.n + actP x.s y.n, x.s + y.s⟩⟩
instance : One Grp := ⟨⟨0, 0⟩⟩
instance : Inv Grp := ⟨fun x => ⟨- actP (-x.s) x.n, -x.s⟩⟩
@[simp] lemma mul_n (x y : Grp) : (x * y).n = x.n + actP x.s y.n := rfl
@[simp] lemma mul_s (x y : Grp) : (x * y).s = x.s + y.s := rfl
@[simp] lemma one_n : (1 : Grp).n = 0 := rfl
@[simp] lemma one_s : (1 : Grp).s = 0 := rfl
@[simp] lemma inv_n (x : Grp) : (x⁻¹).n = - actP (-x.s) x.n := rfl
@[simp] lemma inv_s (x : Grp) : (x⁻¹).s = -x.s := rfl

instance : Group Grp := Group.ofLeftAxioms
  (fun x y z => by
    ext1
    · simp only [mul_n, mul_s, actP_add, actP_actP, add_assoc]
    · simp only [mul_s, add_assoc])
  (fun x => by
    ext1
    · simp [actP_zero]
    · simp)
  (fun x => by
    ext1
    · simp
    · simp)

/-- an additive subgroup of `∏ V i` as a subgroup of `G` -/
def sub (A : AddSubgroup (∀ i, V i)) : Subgroup Grp where
  carrier := {x | x.s = 0 ∧ x.n ∈ A}
  one_mem' := ⟨rfl, A.zero_mem⟩
  mul_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨by simp [h1, h3], ?_⟩
    rw [mul_n, h1, actP_zero]; exact A.add_mem h2 h4
  inv_mem' := by
    rintro x ⟨h1, h2⟩
    refine ⟨by simp [h1], ?_⟩
    rw [inv_n, h1, neg_zero, actP_zero]; exact A.neg_mem h2

lemma mem_sub {A : AddSubgroup (∀ i, V i)} {x : Grp} : x ∈ sub A ↔ x.s = 0 ∧ x.n ∈ A := Iff.rfl

lemma sub_le {A A' : AddSubgroup (∀ i, V i)} : sub A ≤ sub A' ↔ A ≤ A' :=
  ⟨fun h a ha => (h (show (⟨a, 0⟩ : Grp) ∈ sub A from ⟨rfl, ha⟩)).2, fun h _ hx => ⟨hx.1, h hx.2⟩⟩

lemma sub_inj {A A' : AddSubgroup (∀ i, V i)} (h : sub A = sub A') : A = A' :=
  le_antisymm (sub_le.1 h.le) (sub_le.1 h.ge)

/-- `sub A` is isomorphic to `A` -/
def subEquiv (A : AddSubgroup (∀ i, V i)) : sub A ≃* Multiplicative A where
  toFun x := Multiplicative.ofAdd ⟨x.1.n, x.2.2⟩
  invFun a := ⟨⟨(Multiplicative.toAdd a).1, 0⟩, rfl, (Multiplicative.toAdd a).2⟩
  left_inv x := by
    apply Subtype.ext; ext1
    · rfl
    · exact x.2.1.symm
  right_inv a := rfl
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    show x.1.n + actP x.1.s y.1.n = x.1.n + y.1.n
    rw [x.2.1, actP_zero]

lemma card_sub (A : AddSubgroup (∀ i, V i)) : Nat.card (sub A) = Nat.card A :=
  Nat.card_congr (subEquiv A).toEquiv

lemma mem_conjBy {G : Type*} [Group G] {g x : G} {H : Subgroup G} :
    x ∈ conjBy g H ↔ g⁻¹ * x * g ∈ H := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [mul_assoc] using hy
  · intro h
    exact ⟨_, h, by simp [mul_assoc]⟩

lemma conj_mem_sub {g x : Grp} {A : AddSubgroup (∀ i, V i)} :
    g⁻¹ * x * g ∈ sub A ↔ x.s = 0 ∧ actP (-g.s) x.n ∈ A := by
  rw [mem_sub]
  have h1 : (g⁻¹ * x * g).s = x.s := by simp
  rw [h1]
  refine and_congr_right fun h => ?_
  have : (g⁻¹ * x * g).n = actP (-g.s) x.n := by
    simp [h]
  rw [this]

end Grp

open Grp

/-- the vector `((1,0),(1,0))` -/
def e (i : Fin 10) : V i := ((1, 0), (1, 0))

/-- a subgroup of order `r i` of `R i` -/
def L (i : Fin 10) (b : B) : AddSubgroup (V i) := AddSubgroup.zmultiples (act i b (e i))

lemma rot_e_inj {R : Type*} [CommRing R] [Nontrivial R] {a b : ZMod 3} {k : ℤ}
    (h : k • rot b ((1, 0) : R × R) = rot a (1, 0)) : a = b := by
  rcases cases3 a with rfl | rfl | rfl <;> rcases cases3 b with rfl | rfl | rfl <;>
    simp [rot_zero', rot_one', rot_two', Prod.ext_iff] at h ⊢
  all_goals
    obtain ⟨h1, h2⟩ := h
    simp_all

lemma act_e_ne (i) (b : B) : act i b (e i) ≠ 0 := by
  intro h
  have := congrArg (act i (-b)) h
  rw [act_act, neg_add_cancel, act_zero] at this
  have h0 : act i (-b) 0 = 0 := (actE i (-b)).map_zero
  rw [h0] at this
  exact one_ne_zero (congrArg (fun v => v.1.1) this : (1 : F i) = 0)

lemma L_inj {i} {b c : B} (h : act i b (e i) ∈ L i c) : b = c := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h
  have h1 := congrArg Prod.fst hk
  have h2 := congrArg Prod.snd hk
  exact Prod.ext (rot_e_inj h1) (rot_e_inj h2)

lemma r_nsmul (i) (v : V i) : r i • v = 0 := by
  ext <;> simp

lemma card_L (i b) : Nat.card (L i b) = r i := by
  rw [L, Nat.card_zmultiples]
  exact addOrderOf_eq_prime (r_nsmul i _) (act_e_ne i b)

lemma act_mem_L {i} {b c : B} {v : V i} : act i (-b) v ∈ L i c ↔ v ∈ L i (b + c) := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨k, ?_⟩
    have := congrArg (act i b) hk
    rw [act_act, add_neg_cancel, act_zero] at this
    rw [← this, ← act_act]
    exact (map_zsmul (actE i b) k (act i c (e i))).symm
  · intro h
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 h
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨k, ?_⟩
    have : act i c (e i) = act i (-b) (act i (b + c) (e i)) := by
      rw [act_act, neg_add_cancel_left]
    rw [this]
    exact (map_zsmul (actE i (-b)) k (act i (b + c) (e i))).symm

/-- the conjugate of `C` belonging to `s ∈ S` -/
def H (s : S) : AddSubgroup (∀ i, V i) := AddSubgroup.pi Set.univ fun i => L i (pi i s)

lemma mem_H {s : S} {x : ∀ i, V i} : x ∈ H s ↔ ∀ i, x i ∈ L i (pi i s) := by
  simp [H, AddSubgroup.mem_pi]

/-- the subgroup `C` of order `2·5·11·17·23·29·41·47·53·59` -/
def C : Subgroup Grp := sub (H 0)

lemma conj_H (g : Grp) (t : S) : conjBy g (sub (H t)) = sub (H (g.s + t)) := by
  ext x
  rw [mem_conjBy, conj_mem_sub, mem_sub, mem_H, mem_H]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  rw [actP, pi_neg, act_mem_L, pi_add]

lemma conj_C (g : Grp) : conjBy g C = sub (H g.s) := by
  rw [C, conj_H, add_zero]

/-- the point of type `i` belonging to the coset `b` -/
def Q (i : Fin 10) (b : B) : AddSubgroup (∀ i, V i) := (L i b).map (AddMonoidHom.single V i)

lemma card_Q (i b) : Nat.card (Q i b) = r i := by
  rw [← card_L i b]
  exact (Nat.card_congr ((L i b).equivMapOfInjective _ (Pi.single_injective i)).toEquiv).symm

lemma Q_le_H {i b s} : Q i b ≤ H s ↔ pi i s = b := by
  constructor
  · intro h
    have h1 : Pi.single i (act i b (e i)) ∈ H s :=
      h ⟨_, AddSubgroup.mem_zmultiples _, rfl⟩
    have := mem_H.1 h1 i
    rw [Pi.single_eq_same] at this
    exact (L_inj this).symm
  · rintro rfl
    rintro _ ⟨v, hv, rfl⟩
    rw [mem_H]
    intro j
    rcases eq_or_ne j i with rfl | hj
    · simpa using hv
    · simp [Pi.single_eq_of_ne hj]

lemma ne_succ : ∀ i : Fin 10, i ≠ i + 1 := by decide

lemma Q_inj {i j b c} (h : Q i b = Q j c) : i = j ∧ b = c := by
  have hr : r i = r j := by rw [← card_Q i b, ← card_Q j c, h]
  obtain rfl := r_inj hr
  refine ⟨rfl, ?_⟩
  obtain ⟨s, hs, -⟩ := pi_pair_surj (ne_succ i) c 0
  have h1 : Q i b ≤ H s := h ▸ Q_le_H.2 hs
  rw [← Q_le_H.1 h1, hs]

lemma H_inj {s t} (h : H s = H t) : s = t := by
  have key : ∀ i, pi i s = pi i t := fun i =>
    (Q_le_H.1 (h ▸ Q_le_H.2 rfl : Q i (pi i s) ≤ H t)).symm
  exact pi_pair_inj (i := 0) (j := 1) (by decide) (key 0) (key 1)

/-- every subgroup of prime order inside a conjugate of `C` is one of the `Q i b` -/
lemma prime_sub {A : AddSubgroup (∀ i, V i)} {s} (hp : (Nat.card A).Prime) (hA : A ≤ H s) :
    ∃ i, A = Q i (pi i s) := by
  have hfin : Finite A := Nat.finite_of_card_ne_zero hp.ne_zero
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ A, x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : A = ⊥ := (AddSubgroup.eq_bot_iff_forall A).2 hcon
    rw [this] at hp
    simp at hp
    exact Nat.not_prime_one hp
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx0 (funext hcon)
  have hcard : Nat.card A • x = 0 := by
    have : Nat.card A • (⟨x, hx⟩ : A) = 0 := card_nsmul_eq_zero'
    exact congrArg Subtype.val this
  have hdiv (j) (hj : x j ≠ 0) : Nat.card A = r j := by
    have h1 : addOrderOf (x j) = r j := addOrderOf_eq_prime (r_nsmul j _) hj
    have h2 : addOrderOf (x j) ∣ Nat.card A := addOrderOf_dvd_of_nsmul_eq_zero (congrFun hcard j)
    rw [h1] at h2
    exact ((Nat.prime_dvd_prime_iff_eq (r_prime j) hp).1 h2).symm
  have hsingle : x = Pi.single i (x i) := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · rw [Pi.single_eq_of_ne hj]
      by_contra hne
      exact hj (r_inj ((hdiv j hne).symm.trans (hdiv i hi)))
  refine ⟨i, ?_⟩
  have hQfin : Finite (Q i (pi i s)) :=
    Nat.finite_of_card_ne_zero (by rw [card_Q]; exact (r_prime i).ne_zero)
  have hxQ : x ∈ Q i (pi i s) := ⟨x i, mem_H.1 (hA hx) i, hsingle.symm⟩
  have gen {A' : AddSubgroup (∀ i, V i)} (hc : Nat.card A' = r i) (hm : x ∈ A') :
      A' = AddSubgroup.zmultiples x := by
    have : Finite A' := Nat.finite_of_card_ne_zero (by rw [hc]; exact (r_prime i).ne_zero)
    have hle : AddSubgroup.zmultiples x ≤ A' := AddSubgroup.zmultiples_le_of_mem hm
    refine (AddSubgroup.eq_of_le_of_card_ge hle ?_).symm
    have ho : addOrderOf x = r i :=
      addOrderOf_eq_prime (by
        funext j
        show r i • x j = 0
        rcases eq_or_ne j i with rfl | hj
        · exact r_nsmul _ _
        · have h0 : x j = 0 := by rw [hsingle, Pi.single_eq_of_ne hj]
          rw [h0, smul_zero]) hx0
    rw [hc, Nat.card_zmultiples, ho]
  rw [gen (hdiv i hi) hx, gen (card_Q i _) hxQ]

lemma card_C : Nat.card C = ∏ i, r i := by
  rw [C, card_sub]
  let f : H 0 ≃ ∀ i, L i (pi i 0) :=
    { toFun := fun x i => ⟨x.1 i, mem_H.1 x.2 i⟩
      invFun := fun y => ⟨fun i => (y i).1, mem_H.2 fun i => (y i).2⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  rw [Nat.card_congr f, Nat.card_pi]
  exact Finset.prod_congr rfl fun i _ => card_L i _

lemma prime_dvd_C {l : ℕ} : (l.Prime ∧ l ∣ Nat.card C) ↔ ∃ i, r i = l := by
  rw [card_C]
  constructor
  · rintro ⟨hl, hd⟩
    obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hl.prime _).1 hd
    exact ⟨i, ((Nat.prime_dvd_prime_iff_eq hl (r_prime i)).1 hi).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨r_prime i, Finset.dvd_prod_of_mem _ (Finset.mem_univ i)⟩

/-! ### Coordinates for the plane -/

abbrev MPt := (Fin 10 × B) ⊕ Unit
abbrev MLn := S ⊕ Fin 10

def MInc : MPt → MLn → Prop
  | .inl p, .inl s => pi p.1 s = p.2
  | .inl p, .inr j => p.1 = j
  | .inr _, .inl _ => False
  | .inr _, .inr _ => True

instance : Membership MPt MLn := ⟨fun l p => MInc p l⟩

instance (p : MPt) (l : MLn) : Decidable (p ∈ l) := by
  change Decidable (MInc p l)
  rcases p with p | p <;> rcases l with l | l <;> simp only [MInc] <;> infer_instance

lemma conj_elt (s : S) : conjBy (⟨0, s⟩ : Grp) C = sub (H s) := conj_C _

lemma exists_conj (g : Grp) : ∃ s, conjBy g C = sub (H s) := ⟨g.s, conj_C g⟩

def fL : MLn → Line C
  | .inl s => .inl ⟨sub (H s), ⟨0, s⟩, (conj_elt s).symm⟩
  | .inr i => .inr ⟨r i, prime_dvd_C.2 ⟨i, rfl⟩⟩

lemma Q_mem (i : Fin 10) (b : B) : ∃ g : Grp, sub (Q i b) ≤ conjBy g C := by
  obtain ⟨s, hs, -⟩ := pi_pair_surj (ne_succ i) b 0
  exact ⟨⟨0, s⟩, by rw [conj_elt, sub_le]; exact Q_le_H.2 hs⟩

def fP : MPt → Point C
  | .inl p => .inl ⟨sub (Q p.1 p.2), by rw [card_sub, card_Q]; exact r_prime _, Q_mem _ _⟩
  | .inr u => .inr u

lemma fL_bij : Function.Bijective fL := by
  constructor
  · rintro (s | i) (t | j) h
    · rw [H_inj (sub_inj (congrArg Subtype.val (Sum.inl.inj h)))]
    · simp [fL] at h
    · simp [fL] at h
    · rw [r_inj (congrArg Subtype.val (Sum.inr.inj h))]
  · rintro (⟨K, g, rfl⟩ | ⟨l, hl⟩)
    · refine ⟨.inl g.s, ?_⟩
      exact congrArg Sum.inl (Subtype.ext (conj_C g).symm)
    · obtain ⟨i, rfl⟩ := prime_dvd_C.1 hl
      exact ⟨.inr i, rfl⟩

lemma fP_bij : Function.Bijective fP := by
  constructor
  · rintro (p | u) (q | v) h
    · have := Q_inj (sub_inj (congrArg Subtype.val (Sum.inl.inj h)))
      rw [Prod.ext this.1 this.2]
    · simp [fP] at h
    · simp [fP] at h
    · rfl
  · rintro (⟨P, hP, g, hg⟩ | u)
    · rw [conj_C] at hg
      obtain ⟨A, rfl⟩ : ∃ A, P = sub A := by
        refine ⟨{ carrier := {n | (⟨n, 0⟩ : Grp) ∈ P}
                  zero_mem' := P.one_mem
                  add_mem' := fun {a b} ha hb => ?_
                  neg_mem' := fun {a} ha => ?_ }, ?_⟩
        · have := P.mul_mem ha hb
          rwa [show (⟨a, 0⟩ : Grp) * ⟨b, 0⟩ = ⟨a + b, 0⟩ by
            ext1 <;> simp [actP_zero]] at this
        · have := P.inv_mem ha
          rwa [show (⟨a, 0⟩ : Grp)⁻¹ = ⟨-a, 0⟩ by
            ext1 <;> simp [actP_zero]] at this
        · ext x
          rw [mem_sub]
          constructor
          · intro hx
            have h0 := (hg hx).1
            refine ⟨h0, ?_⟩
            show (⟨x.n, 0⟩ : Grp) ∈ P
            rwa [← h0]
          · rintro ⟨h0, hx⟩
            have : (⟨x.n, 0⟩ : Grp) ∈ P := hx
            rwa [← h0] at this
      rw [card_sub] at hP
      obtain ⟨i, rfl⟩ := prime_sub hP (sub_le.1 hg)
      exact ⟨.inl (i, _), rfl⟩
    · exact ⟨.inr u, rfl⟩

lemma f_inc (p : MPt) (l : MLn) : p ∈ l ↔ fP p ∈ fL l := by
  rcases p with ⟨i, b⟩ | u <;> rcases l with s | j
  · exact (Q_le_H (i := i) (b := b) (s := s)).symm.trans sub_le.symm
  · change i = j ↔ Nat.card (sub (Q i b)) = r j
    rw [card_sub, card_Q]
    exact r_inj.eq_iff.symm
  · exact Iff.rfl
  · exact Iff.rfl


open Grp

/-! ### The plane -/

lemma mem_ll (i : Fin 10) (b : B) (s : S) : ((.inl (i, b) : MPt) ∈ (.inl s : MLn)) ↔ pi i s = b := Iff.rfl
lemma mem_lr (i : Fin 10) (b : B) (j : Fin 10) : ((.inl (i, b) : MPt) ∈ (.inr j : MLn)) ↔ i = j := Iff.rfl
lemma mem_rl (u : Unit) (s : S) : ¬ ((.inr u : MPt) ∈ (.inl s : MLn)) := id
lemma mem_rr (u : Unit) (j : Fin 10) : (.inr u : MPt) ∈ (.inr j : MLn) := trivial

lemma m_eq_or_eq {p₁ p₂ : MPt} {l₁ l₂ : MLn} (h1 : p₁ ∈ l₁) (h2 : p₂ ∈ l₁) (h3 : p₁ ∈ l₂)
    (h4 : p₂ ∈ l₂) : p₁ = p₂ ∨ l₁ = l₂ := by
  rcases p₁ with ⟨i, b⟩ | u <;> rcases p₂ with ⟨j, c⟩ | v <;> rcases l₁ with s | k <;>
    rcases l₂ with t | l <;>
    simp only [mem_ll, mem_lr, mem_rl, mem_rr] at h1 h2 h3 h4
  · rcases eq_or_ne i j with rfl | hij
    · exact Or.inl (by rw [← h1, ← h2])
    · exact Or.inr (congrArg _ (pi_pair_inj hij (h1.trans h3.symm) (h2.trans h4.symm)))
  · left; subst h3 h4 h1 h2; rfl
  · left; subst h1 h2 h3 h4; rfl
  · right; subst h1 h3; rfl
  · right; subst h1 h3; rfl
  · right; subst h2 h4; rfl
  · exact Or.inl rfl

lemma m_point (l₁ l₂ : MLn) : ∃ p : MPt, p ∈ l₁ ∧ p ∈ l₂ := by
  rcases l₁ with s | i <;> rcases l₂ with t | j
  · obtain ⟨i, hi⟩ := spread_cover (s - t)
    rw [pi_sub, sub_eq_zero] at hi
    exact ⟨.inl (i, pi i s), rfl, hi.symm⟩
  · exact ⟨.inl (j, pi j s), rfl, rfl⟩
  · exact ⟨.inl (i, pi i t), rfl, rfl⟩
  · exact ⟨.inr (), trivial, trivial⟩

lemma m_line {p₁ p₂ : MPt} : ∃ l : MLn, p₁ ∈ l ∧ p₂ ∈ l := by
  rcases p₁ with ⟨i, b⟩ | u <;> rcases p₂ with ⟨j, c⟩ | v
  · rcases eq_or_ne i j with rfl | hij
    · exact ⟨.inr i, rfl, rfl⟩
    · obtain ⟨s, h1, h2⟩ := pi_pair_surj hij b c
      exact ⟨.inl s, h1, h2⟩
  · exact ⟨.inr i, rfl, trivial⟩
  · exact ⟨.inr j, trivial, rfl⟩
  · exact ⟨.inr 0, trivial, trivial⟩

noncomputable instance mPlane : ProjectivePlane MPt MLn where
  exists_point l := by
    rcases l with s | j
    · exact ⟨.inr (), id⟩
    · exact ⟨.inl (j + 1, 0), fun h => ne_succ j (Eq.symm h)⟩
  exists_line p := by
    rcases p with ⟨i, b⟩ | u
    · exact ⟨.inr (i + 1), ne_succ i⟩
    · exact ⟨.inl 0, id⟩
  eq_or_eq := m_eq_or_eq
  mkPoint {l₁ l₂} _ := (m_point l₁ l₂).choose
  mkPoint_ax {l₁ l₂} _ := (m_point l₁ l₂).choose_spec
  mkLine {p₁ p₂} _ := (m_line (p₁ := p₁) (p₂ := p₂)).choose
  mkLine_ax {p₁ p₂} _ := (m_line (p₁ := p₁) (p₂ := p₂)).choose_spec
  exists_config :=
    ⟨.inr (), .inl (0, 0), .inl (1, 0), .inr 2, .inl 0, .inl ((1, 0), (0, 0)), by decide⟩

/-- a projective plane structure is transported along an isomorphism of incidence structures -/
@[implicit_reducible] noncomputable def transport {P L P' L' : Type*} [Membership P L] [Membership P' L']
    (h : ProjectivePlane P L) (f : P ≃ P') (g : L ≃ L') (hfg : ∀ p l, p ∈ l ↔ f p ∈ g l) :
    ProjectivePlane P' L' :=
  have key : ∀ p' l', p' ∈ l' ↔ f.symm p' ∈ g.symm l' := fun p' l' => by
    rw [hfg, f.apply_symm_apply, g.apply_symm_apply]
  { exists_point := fun l => by
      obtain ⟨p, hp⟩ := h.exists_point (g.symm l)
      exact ⟨f p, by rwa [key, f.symm_apply_apply]⟩
    exists_line := fun p => by
      obtain ⟨l, hl⟩ := h.exists_line (f.symm p)
      exact ⟨g l, by rwa [key, g.symm_apply_apply]⟩
    eq_or_eq := fun {p₁ p₂ l₁ l₂} h1 h2 h3 h4 => by
      rw [key] at h1 h2 h3 h4
      exact (h.eq_or_eq h1 h2 h3 h4).imp (fun h => f.symm.injective h) fun h => g.symm.injective h
    mkPoint := fun {l₁ l₂} hl => f (h.mkPoint (g.symm.injective.ne hl))
    mkPoint_ax := fun {l₁ l₂} hl => by
      have := h.mkPoint_ax (g.symm.injective.ne hl)
      rwa [key, key, f.symm_apply_apply]
    mkLine := fun {p₁ p₂} hp => g (h.mkLine (f.symm.injective.ne hp))
    mkLine_ax := fun {p₁ p₂} hp => by
      have := h.mkLine_ax (f.symm.injective.ne hp)
      rwa [key, key, g.symm_apply_apply]
    exists_config := by
      obtain ⟨p₁, p₂, p₃, l₁, l₂, l₃, hc⟩ := h.exists_config
      exact ⟨f p₁, f p₂, f p₃, g l₁, g l₂, g l₃, by simpa only [← hfg] using hc⟩ }

noncomputable def eP : MPt ≃ Point C := Equiv.ofBijective fP fP_bij
noncomputable def eL : MLn ≃ Line C := Equiv.ofBijective fL fL_bij

/-- the plane built from `G` and `C` -/
noncomputable instance plane : ProjectivePlane (Point C) (Line C) :=
  transport mPlane eP eL f_inc

instance : Finite (Point C) := Finite.of_equiv _ eP
instance : Finite (Line C) := Finite.of_equiv _ eL

lemma card_point : Nat.card (Point C) = 91 := by
  rw [← Nat.card_congr eP, Nat.card_eq_fintype_card]; rfl

theorem order_plane : ProjectivePlane.order (Point C) (Line C) = 9 := by
  have := Fintype.ofFinite (Point C)
  have h := ProjectivePlane.card_points (Point C) (Line C)
  rw [← Nat.card_eq_fintype_card, card_point] at h
  nlinarith

/-- for fields in any universe -/
theorem not_iso (K : Type*) [Field K] (f : Point C ≃ ℙ K (Fin 3 → K)) (g : Line C ≃ ℙ K (Fin 3 → K))
    (hfg : ∀ p l, p ∈ l ↔ f p ∈ g l) : False := by
  classical
  -- the field has nine elements
  have hfin : Finite (ℙ K (Fin 3 → K)) := Finite.of_equiv _ f
  have hne (x : K) : (![1, x, 0] : Fin 3 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hKf : Finite K := by
    refine Finite.of_injective (fun x : K => mk K ![1, x, 0] (hne x)) fun x y hxy => ?_
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' K _ _ (hne x) (hne y)).1 hxy
    have h0 := congrFun ha 0
    have h1 := congrFun ha 1
    simp at h0 h1
    rw [← h1, h0, one_mul]
  have hcard : Nat.card K = 9 := by
    have h := card_of_finrank K (Fin 3 → K) (n := 3) (by simp)
    rw [← Nat.card_congr f, card_point] at h
    simp [Finset.sum_range_succ] at h
    nlinarith
  have h2 : (2 : K) = 0 := by
    let a : MPt := .inl (0, (0, 0))
    let b : MPt := .inl (0, (0, 1))
    let c : MPt := .inl (1, (0, 0))
    let d : MPt := .inl (3, (0, 1))
    let e : MPt := .inl (0, (1, 2))
    let f' : MPt := .inl (9, (0, 0))
    let g' : MPt := .inl (8, (1, 2))
    let ab : MLn := .inr 0
    let cd : MLn := .inl ((1, 2), (1, 2))
    let ac : MLn := .inl ((0, 0), (0, 0))
    let bd : MLn := .inl ((0, 0), (0, 1))
    let ad : MLn := .inl ((2, 0), (0, 0))
    let bc : MLn := .inl ((0, 1), (0, 1))
    let efg : MLn := .inl ((0, 0), (1, 2))
    have T (p : MPt) (l : MLn) : p ∈ l ↔ f (eP p) ∈ g (eL l) :=
      (f_inc p l).trans (hfg _ _)
    have I : Function.Injective fun p : MPt => f (eP p) := f.injective.comp eP.injective
    exact two_eq_zero_of_fano (a := f (eP a)) (b := f (eP b)) (c := f (eP c)) (d := f (eP d))
      (e := f (eP e)) (f := f (eP f')) (g := f (eP g')) (ab := g (eL ab)) (cd := g (eL cd))
      (ac := g (eL ac)) (bd := g (eL bd)) (ad := g (eL ad)) (bc := g (eL bc)) (efg := g (eL efg))
      (I.ne (by decide)) (I.ne (by decide)) (I.ne (by decide))
      ((T _ _).1 (by decide)) ((T _ _).1 (by decide)) ((T _ _).1 (by decide))
      ((T _ _).1 (by decide)) ((T _ _).1 (by decide)) ((T _ _).1 (by decide))
      ((T _ _).1 (by decide)) ((T _ _).1 (by decide)) ((T _ _).1 (by decide))
      ((T _ _).1 (by decide)) ((T _ _).1 (by decide)) ((T _ _).1 (by decide))
      ((T _ _).1 (by decide)) ((T _ _).1 (by decide)) ((T _ _).1 (by decide))
      ((T _ _).1 (by decide)) ((T _ _).1 (by decide)) ((T _ _).1 (by decide))
      ((T _ _).1 (by decide)) ((T _ _).1 (by decide)) ((T _ _).1 (by decide))
      (fun h => absurd ((T _ _).2 h) (by decide)) (fun h => absurd ((T _ _).2 h) (by decide))
      (fun h => absurd ((T _ _).2 h) (by decide)) (fun h => absurd ((T _ _).2 h) (by decide))
  -- an element of additive order 2 in a group of order 9
  have h3 : addOrderOf (1 : K) = 2 :=
    addOrderOf_eq_prime (by rw [two_nsmul, one_add_one_eq_two, h2]) one_ne_zero
  have h4 := addOrderOf_dvd_natCard (1 : K)
  rw [h3, hcard] at h4
  omega

theorem not_galois : ¬ IsGaloisPlane (Point C) (Line C) := by
  rintro ⟨K, _, f, g, h⟩
  exact not_iso K f g h



/-- `G` is built like the group of 8.73: `G = (R 0 × R 1 × ...) ⋊ S`, where the `R i` are normal
elementary abelian subgroups for different primes `r i`, `S` is an elementary abelian `p`-group of
order `N`, and `G` has no nontrivial cyclic normal subgroup. -/
structure Like873 {G : Type*} [Group G] {k : ℕ} (p N : ℕ) (r : Fin k → ℕ) (R : Fin k → Subgroup G)
    (S : Subgroup G) : Prop where
  r_prime : ∀ i, (r i).Prime
  r_inj : Function.Injective r
  R_normal : ∀ i, (R i).Normal
  R_comm : ∀ i, ∀ x ∈ R i, ∀ j, ∀ y ∈ R j, x * y = y * x
  R_exp : ∀ i, ∀ x ∈ R i, x ^ r i = 1
  S_comm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x
  S_exp : ∀ x ∈ S, x ^ p = 1
  S_card : Nat.card S = N
  compl : Subgroup.IsComplement' (⨆ i, R i) S
  no_cyclic : ∀ N : Subgroup G, N.Normal → IsCyclic N → N = ⊥

open Grp

/-- the embedding of `∏ V i` -/
def inl : Multiplicative (∀ i, V i) →* Grp where
  toFun a := ⟨Multiplicative.toAdd a, 0⟩
  map_one' := rfl
  map_mul' a b := by ext1 <;> simp [actP_zero]

lemma eq_inl {x : Grp} (h : x.s = 0) : x = inl (Multiplicative.ofAdd x.n) := by
  ext1
  · rfl
  · exact h

lemma zpow_n {x : Grp} (h : x.s = 0) (k : ℤ) : (x ^ k).n = k • x.n := by
  conv_lhs => rw [eq_inl h, ← map_zpow]
  rfl

lemma pow_eq {x : Grp} (h : x.s = 0) (k : ℕ) : x ^ k = inl (Multiplicative.ofAdd (k • x.n)) := by
  conv_lhs => rw [eq_inl h, ← map_pow]
  rfl

/-- the normal subgroup `R i` -/
def RR (i : Fin 10) : Subgroup Grp := sub (AddMonoidHom.single V i).range

/-- the complement `S` -/
def SS : Subgroup Grp where
  carrier := {x | x.n = 0}
  one_mem' := rfl
  mul_mem' := by
    rintro x y (hx : x.n = 0) (hy : y.n = 0)
    show (x * y).n = 0
    simp [hx, hy, actP_zero']
  inv_mem' := by
    rintro x (hx : x.n = 0)
    show (x⁻¹).n = 0
    simp [hx, actP_zero']

lemma mem_SS {x : Grp} : x ∈ SS ↔ x.n = 0 := Iff.rfl

lemma mem_RR {i} {x : Grp} : x ∈ RR i ↔ x.s = 0 ∧ ∃ v, Pi.single i v = x.n := Iff.rfl

lemma comm_of_s {x y : Grp} (hx : x.s = 0) (hy : y.s = 0) : x * y = y * x := by
  ext1
  · simp [hx, hy, actP_zero, add_comm]
  · simp [hx, hy]

lemma actP_single (s : S) (i : Fin 10) (v : V i) :
    actP s (Pi.single i v) = Pi.single i (act i (pi i s) v) := by
  funext j
  rcases eq_or_ne j i with rfl | hj
  · simp [actP]
  · have h0 : act j (pi j s) 0 = 0 := (actE j _).map_zero
    simp [actP, Pi.single_eq_of_ne hj, h0]

lemma iSup_RR : (⨆ i, RR i) = sub ⊤ := by
  refine le_antisymm (iSup_le fun i => sub_le.2 le_top) fun x hx => ?_
  let A : AddSubgroup (∀ i, V i) :=
    { carrier := {n | (⟨n, 0⟩ : Grp) ∈ ⨆ i, RR i}
      zero_mem' := (⨆ i, RR i).one_mem
      add_mem' := fun {a b} ha hb => by
        have := (⨆ i, RR i).mul_mem ha hb
        rwa [show (⟨a, 0⟩ : Grp) * ⟨b, 0⟩ = ⟨a + b, 0⟩ by ext1 <;> simp [actP_zero]] at this
      neg_mem' := fun {a} ha => by
        have := (⨆ i, RR i).inv_mem ha
        rwa [show (⟨a, 0⟩ : Grp)⁻¹ = ⟨-a, 0⟩ by ext1 <;> simp [actP_zero]] at this }
  have h1 : x.n ∈ A := by
    rw [← Finset.univ_sum_single x.n]
    refine A.sum_mem fun i _ => ?_
    exact (le_iSup RR i) (show (⟨Pi.single i (x.n i), 0⟩ : Grp) ∈ RR i from ⟨rfl, _, rfl⟩)
  have h2 : (⟨x.n, 0⟩ : Grp) ∈ ⨆ i, RR i := h1
  rwa [← hx.1] at h2

lemma no_root : ∀ i : Fin 10, ∀ t : ZMod (r i), t * t + t + 1 ≠ 0 := by
  decide +kernel

lemma rot_one_eigen {i : Fin 10} {u : F i × F i} {k : ℤ} (h : rot 1 u = k • u) : u = 0 := by
  rw [rot_one'] at h
  have h1 : -u.2 = (k : F i) * u.1 := by simpa using congrArg Prod.fst h
  have h2 : u.1 - u.2 = (k : F i) * u.2 := by simpa using congrArg Prod.snd h
  have h3 : ((k : F i) * k + k + 1) * u.1 = 0 := by linear_combination h2 - (1 + (k : F i)) * h1
  have h4 : u.1 = 0 := (mul_eq_zero.1 h3).resolve_left (no_root i _)
  have h5 : u.2 = 0 := by rw [h4, mul_zero, neg_eq_zero] at h1; exact h1
  exact Prod.ext h4 h5

theorem no_cyclic_normal (N : Subgroup Grp) (hN : N.Normal) (hc : IsCyclic N) : N = ⊥ := by
  obtain ⟨⟨z, hz⟩, hgen⟩ := hc.exists_generator
  have gen : ∀ x ∈ N, ∃ k : ℤ, z ^ k = x := fun x hx => by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hgen ⟨x, hx⟩)
    exact ⟨k, congrArg Subtype.val hk⟩
  -- conjugation acts on N by powers
  have pow : ∀ g : Grp, ∀ x ∈ N, ∃ k : ℤ, g * x * g⁻¹ = x ^ k := fun g x hx => by
    obtain ⟨k, hk⟩ := gen _ (hN.conj_mem z hz g)
    obtain ⟨j, rfl⟩ := gen x hx
    exact ⟨k, by rw [← conj_zpow, ← hk, ← zpow_mul, ← zpow_mul, mul_comm]⟩
  -- N meets the product of the R i trivially
  have step2 : ∀ x ∈ N, x.s = 0 → x = 1 := fun x hx h0 => by
    have hn : x.n = 0 := by
      funext i
      obtain ⟨s, hs, -⟩ := pi_pair_surj (ne_succ i) (1, 1) 0
      obtain ⟨k, hk⟩ := pow ⟨0, s⟩ x hx
      have h1 := congrArg (fun y : Grp => y.n i) hk
      simp only [zpow_n h0] at h1
      have h2 : act i (1, 1) (x.n i) = k • x.n i := by
        have h3 : actP s x.n i = k • x.n i := by simpa [h0, actP_zero'] using h1
        rw [← hs]
        exact h3
      exact Prod.ext (rot_one_eigen (congrArg Prod.fst h2)) (rot_one_eigen (congrArg Prod.snd h2))
    ext1
    · exact hn
    · exact h0
  -- N centralizes the product of the R i, hence lies in it
  have step1 : ∀ x ∈ N, x.s = 0 := fun x hx => by
    have key : ∀ i, pi i x.s = 0 := fun i => by
      let y : Grp := ⟨Pi.single i (e i), 0⟩
      have h1 : y * x * y⁻¹ * x⁻¹ ∈ N := N.mul_mem (hN.conj_mem x hx y) (N.inv_mem hx)
      have h2 : y * x * y⁻¹ * x⁻¹ = 1 := step2 _ h1 (by simp [y])
      have h3 : y * x = x * y := by
        rwa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h2
      have h4 := congrArg Grp.n h3
      simp only [mul_n, y, actP_zero, actP_single] at h4
      rw [add_comm, add_left_cancel_iff] at h4
      have h5 := congrFun h4 i
      rw [Pi.single_eq_same, Pi.single_eq_same] at h5
      refine L_inj (i := i) (c := 0) ?_
      rw [← h5, L, act_zero]
      exact AddSubgroup.mem_zmultiples _
    exact pi_pair_inj (i := 0) (j := 1) (by decide) ((key 0).trans (pi_zero 0).symm)
      ((key 1).trans (pi_zero 1).symm)
  exact (Subgroup.eq_bot_iff_forall N).2 fun x hx => step2 x hx (step1 x hx)

lemma three_add_S : ∀ s : S, s + s + s = 0 := by decide +kernel

theorem like873 : Like873 3 (3 ^ 4) r RR SS where
  r_prime := r_prime
  r_inj := r_inj
  R_normal i := ⟨fun x hx g => by
    obtain ⟨h0, v, hv⟩ := mem_RR.1 hx
    refine mem_RR.2 ⟨by simp [h0], act i (pi i g.s) v, ?_⟩
    rw [← actP_single, hv]
    simp [h0, actP_neg, actP_actP, actP_zero]⟩
  R_comm i x hx j y hy := comm_of_s hx.1 hy.1
  R_exp i x hx := by
    obtain ⟨h0, v, hv⟩ := mem_RR.1 hx
    rw [pow_eq h0, ← hv, ← Pi.single_smul, r_nsmul, Pi.single_zero]
    rfl
  S_comm x hx y hy := by
    rw [mem_SS] at hx hy
    ext1
    · simp [hx, hy, actP_zero']
    · simp [add_comm]
  S_exp x hx := by
    rw [mem_SS] at hx
    ext1
    · simp [pow_succ, hx, actP_zero']
    · simpa [pow_succ] using three_add_S x.s
  S_card := by
    let f : SS ≃ S := ⟨fun x => x.1.s, fun s => ⟨⟨0, s⟩, rfl⟩,
      fun x => Subtype.ext (Grp.ext x.2.symm rfl), fun _ => rfl⟩
    rw [Nat.card_congr f, Nat.card_eq_fintype_card]
    rfl
  compl := by
    rw [iSup_RR]
    refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
    · rw [Subgroup.disjoint_def]
      intro x hx hy
      ext1
      · exact hy
      · exact hx.1
    · refine Set.eq_univ_of_forall fun x => ?_
      refine ⟨⟨x.n, 0⟩, ⟨rfl, trivial⟩, ⟨0, x.s⟩, rfl, ?_⟩
      ext1 <;> simp [actP_zero]
  no_cyclic := no_cyclic_normal

lemma C_le : C ≤ ⨆ i, RR i := by
  rw [iSup_RR]; exact sub_le.2 le_top

/-- `C` is cyclic (Chinese remainder theorem) -/
theorem C_cyclic : IsCyclic C := by
  have hco : Pairwise (Function.onFun Nat.Coprime r) := fun i j hij =>
    (Nat.coprime_primes (r_prime i) (r_prime j)).2 (r_inj.ne hij)
  have hcm : (fun i => act i (pi i 0) (e i)) ∈ H 0 := mem_H.2 fun i => AddSubgroup.mem_zmultiples _
  let c : C := ⟨⟨fun i => act i (pi i 0) (e i), 0⟩, rfl, hcm⟩
  refine ⟨⟨c, fun x => ?_⟩⟩
  have hx := mem_H.1 x.2.2
  choose k hk using fun i => AddSubgroup.mem_zmultiples_iff.1 (hx i)
  obtain ⟨t, ht⟩ := (ZMod.prodEquivPi r hco).surjective fun i => (k i : ZMod (r i))
  obtain ⟨T, rfl⟩ := ZMod.intCast_surjective t
  refine Subgroup.mem_zpowers_iff.2 ⟨T, Subtype.ext ?_⟩
  have hs : (c.1 ^ T).s = 0 := (C.zpow_mem c.2 T).1
  show c.1 ^ T = x.1
  refine Grp.ext ?_ (hs.trans x.2.1.symm)
  rw [zpow_n (x := c.1) rfl]
  funext i
  rw [← hk i]
  have h1 : (T : ZMod (r i)) = (k i : ZMod (r i)) := by
    rw [← congrFun ht i, map_intCast]; rfl
  have h2 (v : V i) : T • v = k i • v := by
    ext <;> simp [h1]
  exact h2 _

/-- **Kourovka Notebook 9.43 a), answer no.**  There is a group `G` built like the group of 8.73 from
ten primes and an elementary abelian group `S` of order `3 ^ 4`, and a cyclic subgroup `C` whose order
is the product of the ten primes, such that the conjugates of `C` together with ten added lines are the
lines of a projective plane of order `3 ^ 2`, and this plane is not a Galois plane. -/
theorem kourovka_9_43_a :
    ∃ (G : Type) (_ : Group G) (r : Fin (3 ^ 2 + 1) → ℕ) (R : Fin (3 ^ 2 + 1) → Subgroup G)
      (S C : Subgroup G),
      Like873 3 (3 ^ (2 * 2)) r R S ∧ C ≤ (⨆ i, R i) ∧ IsCyclic C ∧ Nat.card C = ∏ i, r i ∧
      (∃ h : ProjectivePlane (Point C) (Line C), @ProjectivePlane.order _ _ _ h = 3 ^ 2) ∧
      ¬ IsGaloisPlane (Point C) (Line C) :=
  ⟨Grp, inferInstance, r, RR, SS, C, like873, C_le, C_cyclic, card_C, ⟨plane, order_plane⟩, not_galois⟩

end Kourovka943

#print axioms Kourovka943.kourovka_9_43_a
#print axioms Kourovka943.not_iso
