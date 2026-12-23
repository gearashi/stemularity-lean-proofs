/-
Kourovka Notebook, Problem 18.59 (D. V. Lytkina, 18th issue, 2014).

"Does there exist a periodic group G such that G contains an involution, all involutions in G are
conjugate, and the centralizer of every involution i is isomorphic to ⟨i⟩ × L₂(P), where P is some
infinite locally finite field of characteristic 2?"

Answer: no.  `kourovka_18_59` below is the negation of the question with every definition written
out.  Groups and fields may live in any universes, and the field is allowed to change with the
involution.

The first answer is K. Muliarchyk, "Involution Centralizers and a Linear Obstruction: Kourovka
Problems 18.59 and 18.60" (preprint, 2026).  This file is a separate, self-contained proof of a more
general fact, `no_group_with_centralizers`: L₂(P) can be replaced by any perfect group S with
trivial centre in which all involutions are conjugate and which has an elementary abelian
2-subgroup with more than 4 elements.  Periodicity is not needed.

Idea.  For an involution a let D(a) be the derived subgroup of C(a).  Then C(a) = ⟨a⟩ × D(a).
Put f(a, b) = 0 if b ∈ D(a) and 1 otherwise.  For commuting involutions f(a, ·) is additive,
f(a, a) = 1, and any two ordered pairs of distinct commuting involutions with the same label are
conjugate in G.  So f(b, a) depends only on f(a, b), and either f is symmetric on all such pairs or
f(a, b) + f(b, a) = 1 on all of them.  Both are impossible in an elementary abelian group of
order 16.
-/
module

public import Mathlib

@[expose] public section

namespace Kourovka1859

open Matrix

universe u v

/-! ### The derived subgroup of an involution centralizer -/

section General

variable {G : Type u} [Group G]

/-- The derived subgroup of the centralizer of `a`, as a subgroup of `G`. -/
def D (a : G) : Subgroup G := ⁅Subgroup.centralizer {a}, Subgroup.centralizer {a}⁆

lemma D_le (a : G) : D a ≤ Subgroup.centralizer {a} :=
  Subgroup.commutator_le.mpr fun x hx y hy ↦ by
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem hx hy) (inv_mem hx)) (inv_mem hy)

lemma zpowers_comm {a : G} (x y : Subgroup.zpowers a) : x * y = y * x := by
  obtain ⟨_, m, rfl⟩ := x
  obtain ⟨_, n, rfl⟩ := y
  exact Subtype.ext (zpow_mul_comm a m n)

lemma commute_of_mem_D {a b : G} (h : b ∈ D a) : Commute b a :=
  Subgroup.mem_centralizer_singleton_iff.mp (D_le a h)

lemma conj_mem_D {a b : G} (g : G) (h : b ∈ D a) : g * b * g⁻¹ ∈ D (g * a * g⁻¹) := by
  have hle : (Subgroup.centralizer {a}).map (MulAut.conj g).toMonoidHom ≤
      Subgroup.centralizer {g * a * g⁻¹} := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' : Commute x a := Subgroup.mem_centralizer_singleton_iff.mp hx
    exact Subgroup.mem_centralizer_singleton_iff.mpr (hx'.map (MulAut.conj g).toMonoidHom)
  have h1 : (MulAut.conj g).toMonoidHom b ∈ (D a).map (MulAut.conj g).toMonoidHom :=
    Subgroup.mem_map_of_mem _ h
  rw [D, Subgroup.map_commutator] at h1
  exact Subgroup.commutator_mono hle hle h1

lemma conj_mem_D_iff {a b : G} (g : G) : g * b * g⁻¹ ∈ D (g * a * g⁻¹) ↔ b ∈ D a := by
  refine ⟨fun h ↦ ?_, conj_mem_D g⟩
  have := conj_mem_D g⁻¹ h
  simpa [mul_assoc] using this

/-- The three facts about the centralizer of an involution that the proof uses. -/
structure Good (a : G) : Prop where
  self_notMem : a ∉ D a
  split : ∀ b, Commute b a → b ∈ D a ∨ a * b ∈ D a
  conj : ∀ x ∈ D a, ∀ y ∈ D a, orderOf x = 2 → orderOf y = 2 →
    ∃ c, Commute c a ∧ c * x * c⁻¹ = y

variable {S : Type v} [Group S]

lemma good_of_equiv (hperf : commutator S = ⊤) (hcen : Subgroup.center S = ⊥)
    (hinv : ∀ x y : S, orderOf x = 2 → orderOf y = 2 → IsConj x y)
    {a : G} (ha : orderOf a = 2)
    (e : Subgroup.centralizer {a} ≃* Subgroup.zpowers a × S) : Good a := by
  -- membership in `D a` is read off the first coordinate
  have hcomm : ∀ x : Subgroup.centralizer {a}, (x : G) ∈ D a ↔ (e x).1 = 1 := by
    intro x
    have h1 : (x : G) ∈ D a ↔ x ∈ commutator (Subgroup.centralizer {a}) := by
      rw [D, ← Subgroup.map_subtype_commutator]
      exact ⟨fun ⟨y, hy, hxy⟩ ↦ Subtype.ext hxy ▸ hy, fun h ↦ ⟨x, h, rfl⟩⟩
    have h2 : x ∈ commutator (Subgroup.centralizer {a}) ↔
        e x ∈ commutator (Subgroup.zpowers a × S) := by
      rw [← map_commutator_of_surjective (f := e.toMonoidHom) e.surjective, Subgroup.mem_map]
      exact ⟨fun h ↦ ⟨x, h, rfl⟩, fun ⟨y, hy, hxy⟩ ↦ e.injective hxy ▸ hy⟩
    have h3 : commutator (Subgroup.zpowers a × S) = (⊥ : Subgroup (Subgroup.zpowers a)).prod ⊤ := by
      rw [commutator_def, ← Subgroup.top_prod_top, Subgroup.commutator_prod_prod,
        ← commutator_def, ← commutator_def, hperf]
      congr 1
      rw [commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
      intro x _ y _
      exact zpowers_comm y x
    rw [h1, h2, h3, Subgroup.mem_prod]
    simp
  -- the image of `a`
  let a' : Subgroup.centralizer {a} := ⟨a, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
  have ha1 : a ≠ 1 := fun h ↦ by simp [h] at ha
  have haa : a * a = 1 := by rw [← pow_two, ← ha, pow_orderOf_eq_one]
  have ha2 : (e a').2 = 1 := by
    rw [← Subgroup.mem_bot, ← hcen, Subgroup.mem_center_iff]
    intro s
    obtain ⟨x, hx⟩ := e.surjective (1, s)
    have hxa : x * a' = a' * x :=
      Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp x.property)
    have := congrArg (fun y ↦ (e y).2) hxa
    simpa [hx] using this
  have hz : (e a').1 ≠ 1 := by
    intro h
    have h1 : e a' = 1 := Prod.ext h ha2
    exact ha1 (congrArg Subtype.val ((map_eq_one_iff e e.injective).mp h1))
  have hcard : Nat.card (Subgroup.zpowers a) = 2 := by rw [Nat.card_zpowers, ha]
  refine ⟨fun h ↦ hz ((hcomm a').mp h), ?_, ?_⟩
  · intro b hb
    let b' : Subgroup.centralizer {a} := ⟨b, Subgroup.mem_centralizer_singleton_iff.mpr hb⟩
    by_cases h : (e b').1 = 1
    · exact Or.inl ((hcomm b').mpr h)
    · right
      have h1 : (e b').1 = (e a').1 := by
        obtain ⟨y, _, hy⟩ := (Nat.card_eq_two_iff' (1 : Subgroup.zpowers a)).mp hcard
        rw [hy _ h, hy _ hz]
      have h2 : (e (a' * b')).1 = 1 := by
        rw [map_mul, Prod.fst_mul, h1, ← Prod.fst_mul, ← map_mul]
        have : a' * a' = 1 := Subtype.ext haa
        rw [this]; simp
      exact (hcomm (a' * b')).mpr h2
  · intro x hx y hy hx2 hy2
    let x' : Subgroup.centralizer {a} := ⟨x, D_le a hx⟩
    let y' : Subgroup.centralizer {a} := ⟨y, D_le a hy⟩
    have key : ∀ z : Subgroup.centralizer {a}, (z : G) ∈ D a → orderOf (z : G) = 2 →
        orderOf (e z).2 = 2 := by
      intro z hz hz2
      have h1 : orderOf (e z) = 2 := by
        rw [MulEquiv.orderOf_eq, ← Subgroup.orderOf_coe, hz2]
      have h2 : e z = (1, (e z).2) := Prod.ext ((hcomm z).mp hz) rfl
      rw [h2, Prod.orderOf_mk] at h1
      simpa using h1
    obtain ⟨s, hs⟩ := isConj_iff.mp (hinv _ _ (key x' hx hx2) (key y' hy hy2))
    let c := e.symm (1, s)
    have hc : c * x' * c⁻¹ = y' := by
      apply e.injective
      have hx1 := (hcomm x').mp hx
      have hy1 := (hcomm y').mp hy
      ext1
      · simp [c, hx1, hy1]
      · simpa [c] using hs
    exact ⟨c, Subgroup.mem_centralizer_singleton_iff.mp c.property, congrArg Subtype.val hc⟩

/-! ### The label of an ordered pair -/

open Classical in
/-- The label of an ordered pair: `0` when `b` lies in the derived subgroup of `C(a)`. -/
noncomputable def f (a b : G) : ZMod 2 := if b ∈ D a then 0 else 1

lemma f_eq_zero {a b : G} : f a b = 0 ↔ b ∈ D a := by
  unfold f; split_ifs with h <;> simp [h]

lemma f_conj (g a b : G) : f (g * a * g⁻¹) (g * b * g⁻¹) = f a b := by
  classical exact if_congr (conj_mem_D_iff g) rfl rfl

lemma f_self {a : G} (h : Good a) : f a a = 1 := by simp [f, h.self_notMem]

lemma zmod2 (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

lemma f_eq_one {a b : G} : f a b = 1 ↔ b ∉ D a := by
  unfold f; split_ifs with h <;> simp [h]

lemma f_mul {a b c : G} (h : Good a) (ha : a * a = 1) (hb : Commute b a) (hc : Commute c a) :
    f a (b * c) = f a b + f a c := by
  rcases zmod2 (f a b) with h1 | h1 <;> rcases zmod2 (f a c) with h2 | h2
  · rw [h1, h2, add_zero, f_eq_zero]
    exact mul_mem (f_eq_zero.mp h1) (f_eq_zero.mp h2)
  · rw [h1, h2, zero_add, f_eq_one]
    exact fun h3 ↦ f_eq_one.mp h2 ((Subgroup.mul_mem_cancel_left _ (f_eq_zero.mp h1)).mp h3)
  · rw [h1, h2, add_zero, f_eq_one]
    exact fun h3 ↦ f_eq_one.mp h1 ((Subgroup.mul_mem_cancel_right _ (f_eq_zero.mp h2)).mp h3)
  · rw [h1, h2, show (1 : ZMod 2) + 1 = 0 by decide, f_eq_zero]
    have h3 := (h.split b hb).resolve_left (f_eq_one.mp h1)
    have h4 := (h.split c hc).resolve_left (f_eq_one.mp h2)
    have h5 : a * b * (a * c) = b * c := by
      rw [← hb.eq, mul_assoc, ← mul_assoc a a c, ha, one_mul]
    exact h5 ▸ mul_mem h3 h4

/-- Two ordered pairs of distinct commuting involutions with the same label also have the same
label after both pairs are reversed, because the pairs are conjugate. -/
lemma f_swap {a b c d : G} (hG : ∀ x : G, orderOf x = 2 → Good x)
    (hconj : ∀ x y : G, orderOf x = 2 → orderOf y = 2 → IsConj x y)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2) (hd : orderOf d = 2)
    (hab : Commute b a) (hcd : Commute d c) (hne : b ≠ a) (hne' : d ≠ c)
    (h : f a b = f c d) : f b a = f d c := by
  obtain ⟨g, hg⟩ := isConj_iff.mp (hconj a c ha hc)
  -- move the first pair so that both start with `c`
  obtain ⟨b', hb'⟩ : ∃ b', b' = g * b * g⁻¹ := ⟨_, rfl⟩
  have hb'2 : orderOf b' = 2 := by
    rw [hb', ← hb]; exact MulEquiv.orderOf_eq (MulAut.conj g) b
  have hb'c : Commute b' c := by
    rw [hb', ← hg]; exact hab.map (MulAut.conj g).toMonoidHom
  have hb'ne : b' ≠ c := by
    rw [hb', ← hg]; exact fun h ↦ hne ((MulAut.conj g).injective h)
  have hl : f c b' = f c d := by rw [hb', ← h, ← f_conj g a b, hg]
  have hcc : c * c = 1 := by rw [← pow_two, ← hc, pow_orderOf_eq_one]
  have two : ∀ x : G, orderOf x = 2 → Commute x c → x ≠ c → orderOf (c * x) = 2 := by
    intro x hx hxc hxne
    have hxx : x * x = 1 := by rw [← pow_two, ← hx, pow_orderOf_eq_one]
    refine orderOf_eq_prime ?_ fun h ↦ hxne ?_
    · calc (c * x) ^ 2 = c * (x * c) * x := by rw [pow_two]; group
        _ = (c * c) * (x * x) := by rw [hxc.eq]; group
        _ = 1 := by rw [hcc, hxx, one_mul]
    · calc x = c * (c * x) := by rw [← mul_assoc, hcc, one_mul]
        _ = c := by rw [h, mul_one]
  -- align the second members inside `C(c)`
  obtain ⟨k, hkc, hk⟩ : ∃ k, Commute k c ∧ k * b' * k⁻¹ = d := by
    rcases zmod2 (f c d) with h0 | h1
    · exact (hG c hc).conj b' (f_eq_zero.mp (hl.trans h0)) d (f_eq_zero.mp h0) hb'2 hd
    · have m1 := ((hG c hc).split b' hb'c).resolve_left (f_eq_one.mp (hl.trans h1))
      have m2 := ((hG c hc).split d hcd).resolve_left (f_eq_one.mp h1)
      obtain ⟨k, hkc, hk⟩ := (hG c hc).conj _ m1 _ m2 (two b' hb'2 hb'c hb'ne) (two d hd hcd hne')
      refine ⟨k, hkc, mul_left_cancel (a := c) ?_⟩
      rw [← hk, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← hkc.eq]
  have hkc' : k * c * k⁻¹ = c := by rw [hkc.eq, mul_inv_cancel_right]
  calc f b a = f (g * b * g⁻¹) (g * a * g⁻¹) := (f_conj g b a).symm
    _ = f b' c := by rw [hb', hg]
    _ = f (k * b' * k⁻¹) (k * c * k⁻¹) := (f_conj k b' c).symm
    _ = f d c := by rw [hk, hkc']

/-! ### The general theorem -/

/-- **General form.**  Let `S` be a perfect group with trivial centre, in which all involutions are
conjugate and which has a subgroup `E` of exponent dividing 2 with more than 4 elements.  Then no
group `G`, periodic or not, contains an involution, has all its involutions conjugate, and has the
centralizer of every involution `i` isomorphic to `⟨i⟩ × S`. -/
theorem no_group_with_centralizers (hperf : commutator S = ⊤) (hcen : Subgroup.center S = ⊥)
    (hinv : ∀ x y : S, orderOf x = 2 → orderOf y = 2 → IsConj x y)
    (E : Subgroup S) (hE : ∀ x ∈ E, x * x = 1) (hcard : 4 < (E : Set S).encard) :
    ¬ ((∃ i : G, orderOf i = 2) ∧ (∀ i j : G, orderOf i = 2 → orderOf j = 2 → IsConj i j) ∧
      ∀ i : G, orderOf i = 2 →
        Nonempty (Subgroup.centralizer {i} ≃* Subgroup.zpowers i × S)) := by
  rintro ⟨⟨a, ha⟩, hconj, hC⟩
  have hG : ∀ x : G, orderOf x = 2 → Good x := fun x hx ↦
    good_of_equiv hperf hcen hinv hx (hC x hx).some
  obtain ⟨e⟩ := hC a ha
  -- three independent elements of `E`
  have hEcomm : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x := by
    intro x hx y hy
    have h1 := hE _ (mul_mem hx hy)
    calc x * y = x * (x * y * (x * y)) * y := by rw [h1, mul_one]
      _ = (x * x) * (y * x) * (y * y) := by group
      _ = y * x := by rw [hE x hx, hE y hy, one_mul, mul_one]
  have pick : ∀ p q r s : S, ∃ x ∈ E, x ≠ p ∧ x ≠ q ∧ x ≠ r ∧ x ≠ s := by
    intro p q r s
    have h4 : ({p, q, r, s} : Set S).encard ≤ 4 := by
      refine (Set.encard_insert_le _ _).trans ?_
      refine (add_le_add_left (Set.encard_insert_le _ _) 1).trans ?_
      refine (add_le_add_left (add_le_add_left (Set.encard_insert_le _ _) 1) 1).trans ?_
      rw [Set.encard_singleton]; norm_num
    obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp fun h ↦
      absurd (h4.trans_lt hcard) (not_lt.mpr (Set.encard_le_encard h))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx'
    exact ⟨x, hx, hx'⟩
  obtain ⟨b₀, hb₀, hb1, -⟩ := pick 1 1 1 1
  obtain ⟨c₀, hc₀, hc1, hcb, -⟩ := pick 1 b₀ 1 1
  obtain ⟨d₀, hd₀, hd1, hdb, hdc, hdbc⟩ := pick 1 b₀ c₀ (b₀ * c₀)
  -- the elementary abelian subgroup `⟨a⟩ × E` of `G`, given by an injective homomorphism
  let φ : Subgroup.zpowers a × S →* G :=
    (Subgroup.centralizer {a}).subtype.comp e.symm.toMonoidHom
  have hφ : Function.Injective φ := Subtype.val_injective.comp e.symm.injective
  obtain ⟨z, hz, hz1, hzz⟩ : ∃ z : Subgroup.zpowers a, φ (z, 1) = a ∧ z ≠ 1 ∧ z * z = 1 := by
    let a' : Subgroup.centralizer {a} := ⟨a, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
    have ha2 : (e a').2 = 1 := by
      rw [← Subgroup.mem_bot, ← hcen, Subgroup.mem_center_iff]
      intro s
      obtain ⟨x, hx⟩ := e.surjective (1, s)
      have hxa : x * a' = a' * x :=
        Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp x.property)
      have := congrArg (fun y ↦ (e y).2) hxa
      simpa [hx] using this
    have hea : ((e a').1, (1 : S)) = e a' := Prod.ext rfl ha2.symm
    have hval : φ ((e a').1, 1) = a := by
      rw [hea]; change ((e.symm (e a') : Subgroup.centralizer {a}) : G) = a
      rw [e.symm_apply_apply]
    refine ⟨(e a').1, hval, fun h ↦ ?_, ?_⟩
    · rw [h] at hval
      have : a = 1 := by rw [← hval]; exact map_one φ
      simp [this] at ha
    · have h1 : (e a').1 ^ Nat.card (Subgroup.zpowers a) = 1 := pow_card_eq_one'
      rwa [Nat.card_zpowers, ha, pow_two] at h1
  -- elements `(w, s)` with `w ∈ {1, z}`, `s ∈ E`
  have hord : ∀ p : Subgroup.zpowers a × S, p * p = 1 → p ≠ 1 → orderOf (φ p) = 2 := by
    intro p hp hp1
    refine orderOf_eq_prime ?_ fun h ↦ hp1 (hφ (h.trans (map_one φ).symm))
    rw [pow_two, ← map_mul, hp, map_one]
  have hcom : ∀ p q : Subgroup.zpowers a × S, p.2 ∈ E → q.2 ∈ E → Commute (φ p) (φ q) := by
    intro p q hp hq
    have h : p * q = q * p := Prod.ext (zpowers_comm _ _) (hEcomm _ hp _ hq)
    exact (show Commute p q from h).map φ
  -- rename: `L p q` is the label of `(φ p, φ q)`
  let L (p q : Subgroup.zpowers a × S) : ZMod 2 := f (φ p) (φ q)
  let V (p : Subgroup.zpowers a × S) : Prop := p * p = 1 ∧ p.2 ∈ E
  have Vmul : ∀ {p q}, V p → V q → V (p * q) := by
    intro p q hp hq
    refine ⟨?_, mul_mem hp.2 hq.2⟩
    have h : p * q = q * p := Prod.ext (zpowers_comm _ _) (hEcomm _ hp.2 _ hq.2)
    calc p * q * (p * q) = p * (q * p) * q := by group
      _ = (p * p) * (q * q) := by rw [← h]; group
      _ = 1 := by rw [hp.1, hq.1, one_mul]
  have Lself : ∀ {p}, V p → p ≠ 1 → L p p = 1 := fun hp h1 ↦ f_self (hG _ (hord _ hp.1 h1))
  have Lmul : ∀ {p q r}, V p → p ≠ 1 → V q → V r → L p (q * r) = L p q + L p r := by
    intro p q r hp h1 hq hr
    change f (φ p) (φ (q * r)) = _
    rw [map_mul]
    exact f_mul (hG _ (hord _ hp.1 h1)) (by rw [← map_mul, hp.1, map_one])
      (hcom _ _ hq.2 hp.2) (hcom _ _ hr.2 hp.2)
  have Lswap : ∀ {p q r s}, V p → p ≠ 1 → V q → q ≠ 1 → q ≠ p → V r → r ≠ 1 → V s → s ≠ 1 →
      s ≠ r → L p q = L r s → L q p = L s r := by
    intro p q r s hp hp1 hq hq1 hqp hr hr1 hs hs1 hsr h
    exact f_swap hG hconj (hord _ hp.1 hp1) (hord _ hq.1 hq1) (hord _ hr.1 hr1) (hord _ hs.1 hs1)
      (hcom _ _ hq.2 hp.2) (hcom _ _ hs.2 hr.2) (fun h ↦ hqp (hφ h)) (fun h ↦ hsr (hφ h)) h
  -- the four basis vectors
  have Vx : V (z, 1) := ⟨Prod.ext hzz (one_mul _), one_mem _⟩
  have VE : ∀ {s : S}, s ∈ E → V (1, s) := fun hs ↦ ⟨Prod.ext (one_mul _) (hE _ hs), hs⟩
  obtain ⟨x, hx⟩ : ∃ x : Subgroup.zpowers a × S, x = (z, 1) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Subgroup.zpowers a × S, y = (1, b₀) := ⟨_, rfl⟩
  have hVx : V x := hx ▸ Vx
  have hVy : V y := hy ▸ VE hb₀
  have x1 : x ≠ 1 := fun h ↦ hz1 (by rw [hx] at h; exact congrArg Prod.fst h)
  have y1 : y ≠ 1 := fun h ↦ hb1 (by rw [hy] at h; exact congrArg Prod.snd h)
  have xy : y ≠ x := fun h ↦ hb1 (by rw [hx, hy] at h; exact congrArg Prod.snd h)
  have xy1 : x * y ≠ 1 := fun h ↦ hb1 (by rw [hx, hy] at h; simpa using congrArg Prod.snd h)
  have hVxy : V (x * y) := Vmul hVx hVy
  have xyx : x * y ≠ x := fun h ↦ y1 (mul_eq_left.mp h)
  have xyy : x * y ≠ y := fun h ↦ x1 (mul_eq_right.mp h)
  by_cases hsym : L x y = L y x
  · -- symmetric case
    have sym : ∀ {p q}, V p → p ≠ 1 → V q → q ≠ 1 → q ≠ p → L p q = L q p := by
      intro p q hp hp1 hq hq1 hqp
      by_cases h : L x y = L p q
      · exact h.symm.trans (hsym.trans (Lswap hVx x1 hVy y1 xy hp hp1 hq hq1 hqp h))
      · by_contra hne
        have h' : L x y = L q p := by
          revert h hne; generalize L x y = α; generalize L p q = β; generalize L q p = γ
          revert α β γ; decide
        have := Lswap hVx x1 hVy y1 xy hq hq1 hp hp1 hqp.symm h'
        exact h (hsym.trans this)
    have e1 : L (x * y) (x * y) = 1 := Lself hVxy xy1
    rw [Lmul hVxy xy1 hVx hVy, sym hVxy xy1 hVx x1 xyx.symm, sym hVxy xy1 hVy y1 xyy.symm,
      Lmul hVx x1 hVx hVy, Lmul hVy y1 hVx hVy, Lself hVx x1, Lself hVy y1, hsym] at e1
    revert e1; generalize L y x = α; revert α; decide
  · -- skew case
    have skew : ∀ {p q}, V p → p ≠ 1 → V q → q ≠ 1 → q ≠ p → L p q = 1 + L q p := by
      intro p q hp hp1 hq hq1 hqp
      by_cases h : L x y = L p q
      · have h2 := Lswap hVx x1 hVy y1 xy hp hp1 hq hq1 hqp h
        rw [← h, ← h2]
        revert hsym; generalize L x y = α; generalize L y x = β; revert α β; decide
      · have h' : L y x = L p q := by
          revert h hsym; generalize L x y = α; generalize L p q = β; generalize L y x = γ
          revert α β γ; decide
        have h2 := Lswap hVy y1 hVx x1 xy.symm hp hp1 hq hq1 hqp h'
        rw [← h', ← h2]
        revert hsym; generalize L x y = α; generalize L y x = β; revert α β; decide
    let K (p : Subgroup.zpowers a × S) : ZMod 2 := L (x * y) p + L x p + L y p
    have hK : ∀ {s : S}, s ∈ E → s ≠ 1 → s ≠ b₀ → K (1, s) = 1 := by
      intro s hs hs1 hsb
      have hVp : V (1, s) := VE hs
      have p1 : ((1, s) : Subgroup.zpowers a × S) ≠ 1 := fun h ↦ hs1 (congrArg Prod.snd h)
      have px : ((1, s) : Subgroup.zpowers a × S) ≠ x := fun h ↦
        hs1 (by rw [hx] at h; exact congrArg Prod.snd h)
      have py : ((1, s) : Subgroup.zpowers a × S) ≠ y := fun h ↦
        hsb (by rw [hy] at h; exact congrArg Prod.snd h)
      have pxy : ((1, s) : Subgroup.zpowers a × S) ≠ x * y := fun h ↦
        hsb (by rw [hx, hy] at h; simpa using congrArg Prod.snd h)
      change L (x * y) (1, s) + L x (1, s) + L y (1, s) = 1
      rw [skew hVxy xy1 hVp p1 pxy, skew hVx x1 hVp p1 px, skew hVy y1 hVp p1 py,
        Lmul hVp p1 hVx hVy]
      generalize L (1, s) x = α; generalize L (1, s) y = β; revert α β; decide
    have hcd1 : c₀ * d₀ ≠ 1 := fun h ↦ hdc (by
      calc d₀ = c₀ * (c₀ * d₀) := by rw [← mul_assoc, hE _ hc₀, one_mul]
        _ = c₀ := by rw [h, mul_one])
    have hcdb : c₀ * d₀ ≠ b₀ := fun h ↦ hdbc (by
      calc d₀ = c₀ * (c₀ * d₀) := by rw [← mul_assoc, hE _ hc₀, one_mul]
        _ = b₀ * c₀ := by rw [h, hEcomm _ hc₀ _ hb₀])
    have h1 := hK hc₀ hc1 hcb
    have h2 := hK hd₀ hd1 hdb
    have h3 := hK (mul_mem hc₀ hd₀) hcd1 hcdb
    have hsplit : ((1, c₀ * d₀) : Subgroup.zpowers a × S) = (1, c₀) * (1, d₀) :=
      Prod.ext (one_mul _).symm rfl
    have h4 : K (1, c₀ * d₀) = K (1, c₀) + K (1, d₀) := by
      change L (x * y) _ + L x _ + L y _ = _
      rw [hsplit, Lmul hVxy xy1 (VE hc₀) (VE hd₀), Lmul hVx x1 (VE hc₀) (VE hd₀),
        Lmul hVy y1 (VE hc₀) (VE hd₀)]
      change _ = (L (x * y) _ + L x _ + L y _) + (L (x * y) _ + L x _ + L y _)
      ring
    rw [h1, h2, h3] at h4
    revert h4; decide

end General

/-! ### `SL₂(P)` and `L₂(P)` over a perfect field of characteristic 2 -/

section Field

variable {P : Type v} [Field P] [CharP P 2]

lemma sq_inj {x y : P} (h : x * x = y * y) : x = y :=
  frobenius_inj P 2 (by simpa [frobenius_def, pow_two] using h)

lemma SL_center : Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) P) = ⊥ := by
  rw [eq_bot_iff]
  intro A hA
  obtain ⟨r, hr, h⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hA
  have hr1 : r = 1 := sq_inj (by simpa [pow_two] using hr)
  subst hr1
  exact Subgroup.mem_bot.mpr (Subtype.ext (by simpa using h.symm))

/-- In characteristic 2 the centre of `SL₂(P)` is trivial, so `L₂(P) = SL₂(P)`. -/
noncomputable def pslEquiv :
    ProjectiveSpecialLinearGroup (Fin 2) P ≃* Matrix.SpecialLinearGroup (Fin 2) P :=
  (QuotientGroup.quotientMulEquivOfEq SL_center).trans QuotientGroup.quotientBot

/-- The transvection group `U = {(1 t; 0 1)}` as the image of a homomorphism. -/
def uHom : Multiplicative P →* Matrix.SpecialLinearGroup (Fin 2) P where
  toFun t := ⟨!![1, t.toAdd; 0, 1], by simp [det_fin_two_of]⟩
  map_one' := Subtype.ext (by simp [Matrix.one_fin_two])
  map_mul' s t := Subtype.ext (by
    change _ = (!![1, s.toAdd; 0, 1] : Matrix _ _ P) * !![1, t.toAdd; 0, 1]
    simp [add_comm])

omit [CharP P 2] in
lemma uHom_injective : Function.Injective (uHom : Multiplicative P →* _) := by
  intro s t h
  exact congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) P ↦ A.1 0 1) h

/-- Over a perfect field of characteristic 2 every involution of `SL₂(P)` is conjugate to
`(1 1; 0 1)`. -/
lemma conj_u (hsq : ∀ x : P, ∃ y, y * y = x) (A : Matrix.SpecialLinearGroup (Fin 2) P)
    (hA : orderOf A = 2) : IsConj (uHom (Multiplicative.ofAdd 1)) A := by
  have hA1 : A ≠ 1 := fun h ↦ by simp [h] at hA
  have hAA : A * A = 1 := by
    have h := pow_orderOf_eq_one A
    rwa [hA, pow_two] at h
  have two : ∀ x : P, x + x = 0 := CharTwo.add_self_eq_zero
  obtain ⟨p, q, r, s, hdet, rfl⟩ : ∃ p q r s, ∃ h : (!![p, q; r, s] : Matrix _ _ P).det = 1,
      A = ⟨!![p, q; r, s], h⟩ := by
    refine ⟨A.1 0 0, A.1 0 1, A.1 1 0, A.1 1 1, ?_, ?_⟩
    · rw [← Matrix.eta_fin_two]; exact A.2
    · exact Subtype.ext (Matrix.eta_fin_two A.1)
  have hdet' : p * s - q * r = 1 := by simpa [det_fin_two_of] using hdet
  have hm : (!![p, q; r, s] : Matrix _ _ P) * !![p, q; r, s] = 1 := congrArg Subtype.val hAA
  rw [Matrix.mul_fin_two, Matrix.one_fin_two] at hm
  have h00 : p * p + q * r = 1 := congrFun (congrFun hm 0) 0
  have h01 : p * q + q * s = 0 := congrFun (congrFun hm 0) 1
  have h10 : r * p + s * r = 0 := congrFun (congrFun hm 1) 0
  -- a conjugating matrix `M` with `A * M = M * u(1)`
  have fin : ∀ M : Matrix.SpecialLinearGroup (Fin 2) P,
      (!![p, q; r, s] : Matrix _ _ P) * M.1 = M.1 * !![1, 1; 0, 1] →
      IsConj (uHom (Multiplicative.ofAdd 1)) ⟨!![p, q; r, s], hdet⟩ := by
    intro M hM
    refine isConj_iff.mpr ⟨M, mul_inv_eq_iff_eq_mul.mpr (Subtype.ext ?_)⟩
    exact hM.symm
  by_cases hr : r = 0
  · subst hr
    have hp : p = 1 := sq_inj (by simpa using h00)
    subst hp
    have hs : s = 1 := by simpa using hdet'
    subst hs
    have hq : q ≠ 0 := by
      rintro rfl; exact hA1 (Subtype.ext Matrix.one_fin_two.symm)
    obtain ⟨l, hl⟩ := hsq q⁻¹
    refine fin ⟨!![l * q, 0; 0, l], ?_⟩ ?_
    · rw [det_fin_two_of]
      calc l * q * l - 0 * 0 = l * l * q := by ring
        _ = 1 := by rw [hl, inv_mul_cancel₀ hq]
    · simp [mul_comm]
  · have hps : p = s := by
      have h1 : r * (p + s) = 0 := by linear_combination h10
      have h2 := (mul_eq_zero.mp h1).resolve_left hr
      linear_combination h2 - two s
    subst hps
    obtain ⟨l, hl⟩ := hsq r⁻¹
    refine fin ⟨!![l * (p + 1), l; l * r, 0], ?_⟩ ?_
    · rw [det_fin_two_of]
      have h1 : l * l * r = 1 := by rw [hl, inv_mul_cancel₀ hr]
      linear_combination h1 - two (l * l * r)
    · rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
      have e00 : p * (l * (p + 1)) + q * (l * r) = l * (p + 1) * 1 + l * 0 := by
        linear_combination l * h00
      have e01 : p * l + q * 0 = l * (p + 1) * 1 + l * 1 := by
        linear_combination -l * two 1
      have e10 : r * (l * (p + 1)) + p * (l * r) = l * r * 1 + 0 * 0 := by
        linear_combination l * r * two p
      have e11 : r * l + p * 0 = l * r * 1 + 0 * 1 := by ring
      rw [e00, e01, e10, e11]

/-- **No involution centralizers `⟨i⟩ × L₂(P)` for perfect fields with more than 4 elements.**
`P` is any perfect field of characteristic 2 with more than 4 elements, finite or infinite. -/
theorem no_group_with_L2_centralizers (hsq : ∀ x : P, ∃ y, y * y = x) (hP : 4 < ENat.card P)
    (G : Type u) [Group G] :
    ¬ ((∃ i : G, orderOf i = 2) ∧ (∀ i j : G, orderOf i = 2 → orderOf j = 2 → IsConj i j) ∧
      ∀ i : G, orderOf i = 2 → Nonempty (Subgroup.centralizer {i} ≃*
        Subgroup.zpowers i × ProjectiveSpecialLinearGroup (Fin 2) P)) := by
  have hperf : commutator (Matrix.SpecialLinearGroup (Fin 2) P) = ⊤ := by
    have h2 : ({0, 1} : Set P).encard < (Set.univ : Set P).encard := by
      refine lt_of_le_of_lt (Set.encard_insert_le _ _) ?_
      rw [Set.encard_singleton, Set.encard_univ]
      exact lt_trans (by norm_num) hP
    obtain ⟨r, -, hr⟩ := Set.not_subset.mp fun h ↦
      absurd h2 (not_lt.mpr (Set.encard_le_encard h))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hr
    exact Matrix.SL2.commutator_eq_top hr.1 fun h ↦ hr.2 (sq_inj (by simpa [pow_two] using h))
  rintro ⟨hi, hconj, hC⟩
  refine no_group_with_centralizers (G := G) (S := Matrix.SpecialLinearGroup (Fin 2) P) hperf SL_center
    (fun A B hA hB ↦ (conj_u hsq A hA).symm.trans (conj_u hsq B hB)) uHom.range ?_ ?_
    ⟨hi, hconj, fun i hi ↦ ⟨(hC i hi).some.trans ((MulEquiv.refl _).prodCongr pslEquiv)⟩⟩
  · rintro _ ⟨t, rfl⟩
    rw [← map_mul, ← map_one uHom]
    exact congrArg uHom (CharTwo.add_self_eq_zero t.toAdd)
  · rw [MonoidHom.coe_range, uHom_injective.encard_range]
    exact hP

end Field

/-! ### Problem 18.59 -/

/-- A field is locally finite when every finite subset generates a finite subfield. -/
def IsLocallyFiniteField (P : Type v) [Field P] : Prop :=
  ∀ s : Finset P, Finite (Subfield.closure (s : Set P))

lemma exists_sqrt {P : Type v} [Field P] [CharP P 2] (hP : IsLocallyFiniteField P) (x : P) :
    ∃ y, y * y = x := by
  let K := Subfield.closure (({x} : Finset P) : Set P)
  have : Finite K := hP {x}
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective (frobenius_inj K 2)
    ⟨x, Subfield.subset_closure (by simp)⟩
  exact ⟨y, by simpa [frobenius_def, pow_two] using congrArg Subtype.val hy⟩

/-- **Kourovka Notebook 18.59: the answer is no.**  There is no group `G` such that
* `G` is periodic (every element has a positive power equal to 1),
* `G` contains an involution,
* all involutions of `G` are conjugate, and
* for every involution `i` there is an infinite locally finite field `P` of characteristic 2 with
  `C(i) ≅ ⟨i⟩ × L₂(P)`.

The field may depend on `i`, which is the weakest reading of the hypothesis; the version with one
field for all involutions is the special case in which `P` does not vary. -/
theorem kourovka_18_59 :
    ¬ ∃ (G : Type u) (_ : Group G),
      (∀ g : G, ∃ n : ℕ, 0 < n ∧ g ^ n = 1) ∧
      (∃ i : G, orderOf i = 2) ∧
      (∀ i j : G, orderOf i = 2 → orderOf j = 2 → ∃ g : G, g * i * g⁻¹ = j) ∧
      ∀ i : G, orderOf i = 2 →
        ∃ (P : Type v) (_ : Field P), CharP P 2 ∧ Infinite P ∧ IsLocallyFiniteField P ∧
          Nonempty (Subgroup.centralizer {i} ≃*
            Subgroup.zpowers i × ProjectiveSpecialLinearGroup (Fin 2) P) := by
  rintro ⟨G, _, -, ⟨a, ha⟩, hconj, hC⟩
  obtain ⟨P, _, _, _, hP, ⟨e⟩⟩ := hC a ha
  have hconj' : ∀ i j : G, orderOf i = 2 → orderOf j = 2 → IsConj i j := fun i j hi hj ↦
    isConj_iff.mpr (hconj i j hi hj)
  refine no_group_with_L2_centralizers (P := P) (exists_sqrt hP)
    (by rw [ENat.card_eq_top_of_infinite]; exact ENat.natCast_lt_top 4) G
    ⟨⟨a, ha⟩, hconj', fun i hi ↦ ?_⟩
  -- carry the isomorphism at `a` over to `i` by conjugation
  obtain ⟨g, hg⟩ := hconj a i ha hi
  have key : ∀ x : G, x ∈ Subgroup.centralizer {i} ↔ g⁻¹ * x * g ∈ Subgroup.centralizer {a} := by
    intro x
    rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff, ← hg]
    constructor
    · intro h
      calc g⁻¹ * x * g * a = g⁻¹ * (x * (g * a * g⁻¹)) * g := by group
        _ = g⁻¹ * (g * a * g⁻¹ * x) * g := by rw [h]
        _ = a * (g⁻¹ * x * g) := by group
    · intro h
      calc x * (g * a * g⁻¹) = g * (g⁻¹ * x * g * a) * g⁻¹ := by group
        _ = g * (a * (g⁻¹ * x * g)) * g⁻¹ := by rw [h]
        _ = g * a * g⁻¹ * x := by group
  let c : Subgroup.centralizer {i} ≃* Subgroup.centralizer {a} :=
    { toFun := fun x ↦ ⟨g⁻¹ * x * g, (key x).mp x.2⟩
      invFun := fun x ↦ ⟨g * x * g⁻¹, (key _).mpr (by simp [mul_assoc])⟩
      left_inv := fun x ↦ Subtype.ext (by simp [mul_assoc])
      right_inv := fun x ↦ Subtype.ext (by simp [mul_assoc])
      map_mul' := fun x y ↦ Subtype.ext (by simp [mul_assoc]) }
  have hz : Nat.card (Subgroup.zpowers a) = Nat.card (Subgroup.zpowers i) := by
    rw [Nat.card_zpowers, Nat.card_zpowers, ha, hi]
  exact ⟨(c.trans e).trans ((mulEquivOfCyclicCardEq hz).prodCongr (MulEquiv.refl _))⟩

/-- The class of fields in the question is not empty: an algebraic closure of the field with two
elements is infinite, locally finite and of characteristic 2. -/
theorem exists_infinite_locallyFiniteField :
    ∃ (P : Type) (_ : Field P), CharP P 2 ∧ Infinite P ∧ IsLocallyFiniteField P := by
  refine ⟨AlgebraicClosure (ZMod 2), inferInstance, inferInstance, IsAlgClosed.instInfinite, ?_⟩
  intro s
  let F := IntermediateField.adjoin (ZMod 2) (s : Set (AlgebraicClosure (ZMod 2)))
  have hfd : FiniteDimensional (ZMod 2) F :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  have : Finite F := Module.finite_of_finite (ZMod 2)
  have hle : Subfield.closure (s : Set (AlgebraicClosure (ZMod 2))) ≤ F.toSubfield :=
    Subfield.closure_le.mpr (IntermediateField.subset_adjoin _ _)
  exact Finite.of_injective (fun x ↦ (⟨x.1, hle x.2⟩ : F.toSubfield))
    fun x y h ↦ Subtype.ext (congrArg (fun z : F.toSubfield ↦ z.1) h)

end Kourovka1859
