module

public import Mathlib

@[expose] public section

/-!
# Kourovka Notebook, Problem 18.60 (D. V. Lytkina): no such group exists

> 18.60. Let `V` be an infinite countable elementary abelian additive 2-group. Does `Aut V` contain
> a subgroup `G` such that
> (a) `G` is transitive on the set of non-zero elements of `V`, and
> (b) if `H` is the stabilizer in `G` of a non-zero element `v ∈ V`, then `V = ⟨v⟩ ⊕ V_v`, where
> `V_v` is `H`-invariant, `H` is isomorphic to the multiplicative group `P*` of a locally finite
> field `P` of characteristic `2`, and the action `H` on `V_v` is similar to the action of `P*` on
> `P` by multiplication?
> Conjecture: such a group `G` does not exist.

`kourovka_18_60` proves the conjecture. Condition (b) is only assumed for *one* non-zero `v`, so the
theorem covers both readings of the question ("some `v`" and "every `v`").

`no_transitive_group_of_card_gt_eight` is the stronger linear statement: it holds for every
elementary abelian 2-group with more than 8 elements, countable or not, and needs only that the
stabilizer of `v` preserves a complement of `⟨v⟩` and is transitive on its non-zero elements. This is
Theorem 1 of K. Muliarchyk's 2026 preprint. The proof below is a variant that transports one
functional along `G`, so it does not need the uniqueness of the invariant complement.

`example_of_card_four` shows that the definitions are not vacuous: with 4 elements such a group
exists.
-/

namespace Kourovka1860

universe u v

/-! In this version of Mathlib the group `AddAut V` of automorphisms of an additive group is written
additively: `g + h` is the composition `x ↦ g (h x)`, `-g` is the inverse map and `0` is the identity.
So a subgroup of `Aut V` is an `AddSubgroup (AddAut V)`, and `P*` appears as `Additive Pˣ`. -/

variable {V : Type u} [AddCommGroup V]

/-- A field is locally finite if every finite subset generates a finite subfield. -/
def IsLocallyFiniteField (P : Type v) [Field P] : Prop :=
  ∀ s : Set P, s.Finite → ((Subfield.closure s : Subfield P) : Set P).Finite

/-- Condition (a): `G` is transitive on the non-zero elements of `V`. -/
def TransitiveOnNonzero (G : AddSubgroup (AddAut V)) : Prop :=
  ∀ a b : V, a ≠ 0 → b ≠ 0 → ∃ g ∈ G, g a = b

/-- The stabilizer `H` of `v` in `G`. -/
def stab (G : AddSubgroup (AddAut V)) (v : V) : AddSubgroup (AddAut V) where
  carrier := {g | g ∈ G ∧ g v = v}
  zero_mem' := ⟨G.zero_mem, rfl⟩
  add_mem' := by
    rintro a b ⟨ha, hav⟩ ⟨hb, hbv⟩
    exact ⟨G.add_mem ha hb, by rw [AddAut.add_apply, hbv, hav]⟩
  neg_mem' := by
    rintro a ⟨ha, hav⟩
    refine ⟨G.neg_mem ha, ?_⟩
    conv_lhs => rw [← hav]
    exact AddAut.neg_apply_self V a v

/-- Condition (b) at the element `v` with the field `P`. Here `compl` is `V_v`,
`ψ : H ≃ P*` is an isomorphism of groups and `θ : V_v ≃ P` is the similarity of the two actions. The
map `θ` is any bijection; it is not assumed to be additive. -/
structure FieldLike (G : AddSubgroup (AddAut V)) (v : V) (P : Type v) [Field P] where
  compl : AddSubgroup V
  isCompl : IsCompl (AddSubgroup.zmultiples v) compl
  invariant : ∀ h : stab G v, ∀ w ∈ compl, (h : AddAut V) w ∈ compl
  ψ : stab G v ≃+ Additive Pˣ
  θ : compl ≃ P
  similar : ∀ (h : stab G v) (w : compl),
    θ ⟨(h : AddAut V) w, invariant h w w.2⟩ = ((ψ h).toMul : P) * θ w

/-! ### Two elementary facts -/

omit [AddCommGroup V] in
lemma exists_notMem_of_card {n : ℕ} (hV : (n : ℕ∞) < ENat.card V) (s : Finset V)
    (hs : s.card ≤ n) : ∃ a : V, a ∉ s := by
  by_contra hcon
  push Not at hcon
  have h1 : (Set.univ : Set V) ⊆ (s : Set V) := fun a _ => hcon a
  have h2 : ENat.card V ≤ (s.card : ℕ∞) := by
    rw [← Set.encard_univ, ← Set.encard_coe_eq_coe_finsetCard]
    exact Set.encard_le_encard h1
  exact absurd (lt_of_lt_of_le hV (h2.trans (by exact_mod_cast hs))) (lt_irrefl _)

lemma mem_zmultiples_iff_of_two (h2 : ∀ x : V, x + x = 0) {v x : V} :
    x ∈ AddSubgroup.zmultiples v ↔ x = 0 ∨ x = v := by
  constructor
  · intro hx
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · left
      rw [mul_comm, mul_zsmul, two_zsmul, h2, zsmul_zero]
    · right
      rw [add_zsmul, one_zsmul, mul_comm, mul_zsmul, two_zsmul, h2, zsmul_zero, zero_add]
  · rintro (rfl | rfl)
    · exact AddSubgroup.zero_mem _
    · exact AddSubgroup.mem_zmultiples _

/-- A complement of `⟨v⟩` is the kernel of a functional with value `1` at `v`. -/
lemma exists_functional (h2 : ∀ x : V, x + x = 0) {v : V} (hv : v ≠ 0) {W : AddSubgroup V}
    (hW : IsCompl (AddSubgroup.zmultiples v) W) :
    ∃ l : V → ZMod 2, (∀ a b, l (a + b) = l a + l b) ∧ l v = 1 ∧ (∀ a, l a = 0 ↔ a ∈ W) := by
  classical
  have hvW : v ∉ W := fun h =>
    hv ((AddSubgroup.disjoint_def.mp hW.disjoint) (AddSubgroup.mem_zmultiples v) h)
  have hout : ∀ a, a ∉ W → v + a ∈ W := by
    intro a ha
    have : a ∈ AddSubgroup.zmultiples v ⊔ W := by
      rw [hW.sup_eq_top]; exact AddSubgroup.mem_top a
    obtain ⟨c, hc, w, hw, rfl⟩ := AddSubgroup.mem_sup.mp this
    rcases (mem_zmultiples_iff_of_two h2).mp hc with rfl | rfl
    · rw [zero_add] at ha; exact absurd hw ha
    · rw [← add_assoc, h2, zero_add]; exact hw
  refine ⟨fun a => if a ∈ W then 0 else 1, ?_, by simp [hvW], by intro a; simp⟩
  intro a b
  by_cases ha : a ∈ W <;> by_cases hb : b ∈ W
  · simp [ha, hb, W.add_mem ha hb]
  · have : a + b ∉ W := fun h => hb ((W.add_mem_cancel_left ha).mp h)
    simp [ha, hb, this]
  · have : a + b ∉ W := fun h => ha ((W.add_mem_cancel_right hb).mp h)
    simp [ha, hb, this]
  · have h1 := W.add_mem (hout a ha) (hout b hb)
    have : a + b ∈ W := by
      rwa [add_add_add_comm, h2, zero_add] at h1
    simp only [ha, hb, this, ite_true, ite_false]
    decide

lemma zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

/-! ### The linear theorem -/

/-- **Linear obstruction.** Let `V` be an elementary abelian 2-group with more than 8 elements.
No subgroup `G` of `Aut V` is transitive on the non-zero elements and has, for some `v ≠ 0`, a
stabilizer that preserves a complement `W` of `⟨v⟩` and is transitive on `W ∖ {0}`. -/
theorem no_transitive_group_of_card_gt_eight (h2 : ∀ x : V, x + x = 0)
    (hV : (8 : ℕ∞) < ENat.card V) (G : AddSubgroup (AddAut V)) (hG : TransitiveOnNonzero G)
    {o : V} (ho : o ≠ 0) (W : AddSubgroup V) (hW : IsCompl (AddSubgroup.zmultiples o) W)
    (hinv : ∀ h ∈ G, h o = o → ∀ w ∈ W, h w ∈ W)
    (htr : ∀ a ∈ W, ∀ b ∈ W, a ≠ 0 → b ≠ 0 → ∃ h ∈ G, h o = o ∧ h a = b) : False := by
  classical
  obtain ⟨l, ladd, lo, lker⟩ := exists_functional h2 ho hW
  -- the stabilizer of `o` preserves `l`
  have linv : ∀ h ∈ G, h o = o → ∀ a, l (h a) = l a := by
    intro h hh hho a
    have hho' : (-h) o = o := by
      conv_lhs => rw [← hho]
      exact AddAut.neg_apply_self V h o
    have hiff : h a ∈ W ↔ a ∈ W := by
      refine ⟨fun hm => ?_, hinv h hh hho a⟩
      have := hinv (-h) (neg_mem hh) hho' _ hm
      rwa [AddAut.neg_apply_self] at this
    rcases zmod_two_cases (l a) with h0 | h1
    · rw [h0]; exact (lker _).mpr (hiff.mpr ((lker _).mp h0))
    · rcases zmod_two_cases (l (h a)) with h0' | h1'
      · have := (lker _).mpr (hiff.mp ((lker _).mp h0'))
        rw [h1] at this; exact absurd this one_ne_zero
      · rw [h1, h1']
  -- `t v` moves `o` to `v`, and `f v` is the functional `l` transported to `v`
  have ht : ∀ v : V, ∃ g : AddAut V, v ≠ 0 → g ∈ G ∧ g o = v := by
    intro v
    by_cases hv : v = 0
    · exact ⟨0, fun h => absurd hv h⟩
    · obtain ⟨g, hg, hgv⟩ := hG o v ho hv
      exact ⟨g, fun _ => ⟨hg, hgv⟩⟩
  choose t ht using ht
  obtain ⟨f, hf⟩ : ∃ f : V → V → ZMod 2, ∀ v w, f v w = l ((-t v) w) :=
    ⟨fun v w => l ((-t v) w), fun _ _ => rfl⟩
  have tinv : ∀ v, v ≠ 0 → (-t v) v = o := by
    intro v hv
    conv_lhs => rw [← (ht v hv).2]
    rw [(ht v hv).2]
    have := AddAut.neg_apply_self V (t v) o
    rwa [(ht v hv).2] at this
  have fadd : ∀ v a b, f v (a + b) = f v a + f v b := by
    intro v a b; rw [hf, hf, hf, map_add, ladd]
  have fself : ∀ v, v ≠ 0 → f v v = 1 := by
    intro v hv; rw [hf, tinv v hv, lo]
  have finv : ∀ g ∈ G, ∀ v, v ≠ 0 → ∀ w, f (g v) (g w) = f v w := by
    intro g hg v hv w
    have hgv : g v ≠ 0 := fun h => hv ((map_eq_zero_iff g g.injective).mp h)
    have hk : (-t (g v) + g + t v) ∈ G :=
      add_mem (add_mem (neg_mem (ht _ hgv).1) hg) (ht v hv).1
    have hko : (-t (g v) + g + t v) o = o := by
      rw [AddAut.add_apply, AddAut.add_apply, (ht v hv).2, tinv _ hgv]
    have := linv _ hk hko ((-t v) w)
    rw [AddAut.add_apply, AddAut.add_apply, AddAut.apply_neg_self] at this
    rw [hf, hf, this]
  -- `G` has at most two orbits on pairs of distinct non-zero elements
  have pair : ∀ v w v' w', v ≠ 0 → w ≠ 0 → v ≠ w → v' ≠ 0 → w' ≠ 0 → v' ≠ w' →
      f v w = f v' w' → ∃ k ∈ G, k v = v' ∧ k w = w' := by
    intro v w v' w' hv hw hvw hv' hw' hvw' hfe
    have key : ∀ x y : V, x ≠ 0 → x ≠ o → y ≠ 0 → y ≠ o → l x = l y →
        ∃ h ∈ G, h o = o ∧ h x = y := by
      intro x y hx hxo hy hyo hxy
      rcases zmod_two_cases (l x) with h0 | h1
      · exact htr x ((lker x).mp h0) y ((lker y).mp (hxy ▸ h0)) hx hy
      · have hx' : o + x ∈ W := (lker _).mp (by rw [ladd, lo, h1]; decide)
        have hy' : o + y ∈ W := (lker _).mp (by rw [ladd, lo, ← hxy, h1]; decide)
        have hne : ∀ z, z ≠ o → o + z ≠ 0 := by
          intro z hz h
          apply hz
          have h3 : o + (o + z) = z := by rw [← add_assoc, h2, zero_add]
          rw [h, add_zero] at h3
          exact h3.symm
        obtain ⟨h, hh, hho, hhx⟩ := htr _ hx' _ hy' (hne x hxo) (hne y hyo)
        refine ⟨h, hh, hho, ?_⟩
        rw [map_add, hho] at hhx
        exact add_left_cancel hhx
    have hpull : ∀ v w, v ≠ 0 → w ≠ 0 → v ≠ w → (-t v) w ≠ 0 ∧ (-t v) w ≠ o := by
      intro v w hv hw hvw
      refine ⟨fun h => hw ((map_eq_zero_iff _ (-t v).injective).mp h), fun h => hvw ?_⟩
      rw [← tinv v hv] at h
      exact ((-t v).injective h).symm
    obtain ⟨h, hh, hho, hhx⟩ := key _ _ (hpull v w hv hw hvw).1 (hpull v w hv hw hvw).2
      (hpull v' w' hv' hw' hvw').1 (hpull v' w' hv' hw' hvw').2 (by rw [← hf, ← hf, hfe])
    refine ⟨t v' + h + -t v, add_mem (add_mem (ht v' hv').1 hh) (neg_mem (ht v hv).1), ?_, ?_⟩
    · rw [AddAut.add_apply, AddAut.add_apply, tinv v hv, hho, (ht v' hv').2]
    · rw [AddAut.add_apply, AddAut.add_apply, hhx, AddAut.apply_neg_self]
  -- if one pair is symmetric, then every pair is
  have dich : ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → f a b = f b a →
      ∀ v w, v ≠ 0 → w ≠ 0 → v ≠ w → f v w = f w v := by
    intro a b ha hb hab hsym
    have step : ∀ v w, v ≠ 0 → w ≠ 0 → v ≠ w → f v w = f a b → f w v = f a b := by
      intro v w hv hw hvw h
      obtain ⟨k, hk, hkv, hkw⟩ := pair v w a b hv hw hvw ha hb hab h
      rw [← finv k hk w hw v, hkv, hkw, hsym]
    intro v w hv hw hvw
    by_cases h1 : f v w = f a b
    · rw [h1, step v w hv hw hvw h1]
    · by_cases h3 : f w v = f a b
      · exact absurd (step w v hw hv hvw.symm h3) h1
      · have : ∀ c d e : ZMod 2, c ≠ e → d ≠ e → c = d := by decide
        exact this _ _ _ h1 h3
  -- two independent elements `x`, `y`
  have pick := fun s hs => exists_notMem_of_card (V := V) (n := 8) hV s hs
  have cancel : ∀ a b : V, a + (a + b) = b := by
    intro a b; rw [← add_assoc, h2, zero_add]
  have hsum : ∀ a b : V, a ≠ b → a + b ≠ 0 := by
    intro a b hab h
    have := cancel a b
    rw [h, add_zero] at this
    exact hab this
  obtain ⟨x, hx⟩ := pick {0} (by simp)
  have hx0 : x ≠ 0 := by simpa using hx
  obtain ⟨y, hy⟩ := pick {0, x} (Finset.card_le_two.trans (by norm_num))
  obtain ⟨hy0, hyx⟩ : y ≠ 0 ∧ y ≠ x := by simpa using hy
  have hs0 : x + y ≠ 0 := hsum x y hyx.symm
  have hsx : x + y ≠ x := by simpa using hy0
  have hsy : x + y ≠ y := by simpa using hx0
  by_cases hsym : f x y = f y x
  · -- symmetric case: `f` is bilinear, so `f (x + y) (x + y) = f x x + f y y = 0`, but it must be `1`
    have S := dich x y hx0 hy0 hyx.symm hsym
    have e1 := fself _ hs0
    rw [fadd, S _ _ hs0 hx0 hsx, S _ _ hs0 hy0 hsy, fadd, fadd, fself x hx0, fself y hy0,
      S y x hy0 hx0 hyx] at e1
    revert e1
    generalize f x y = c
    revert c
    decide
  · -- the other case: `f (x + y) + f x + f y` is linear and equal to `1` off `{0, x, y, x + y}`
    have A : ∀ v w, v ≠ 0 → w ≠ 0 → v ≠ w → f v w = 1 + f w v := by
      intro v w hv hw hvw
      have hne : f v w ≠ f w v := fun h => hsym (dich v w hv hw hvw h x y hx0 hy0 hyx.symm)
      revert hne
      generalize f v w = c
      generalize f w v = d
      revert c d
      decide
    have L : ∀ z, z ≠ 0 → z ≠ x → z ≠ y → z ≠ x + y → f (x + y) z + f x z + f y z = 1 := by
      intro z hz hzx hzy hzs
      rw [A _ z hs0 hz hzs.symm, A x z hx0 hz hzx.symm, A y z hy0 hz hzy.symm, fadd]
      generalize f z x = c
      generalize f z y = d
      revert c d
      decide
    obtain ⟨z, hz⟩ := pick {0, x, y, x + y} (Finset.card_le_four.trans (by norm_num))
    obtain ⟨hz0, hzx, hzy, hzs⟩ : z ≠ 0 ∧ z ≠ x ∧ z ≠ y ∧ z ≠ x + y := by simpa using hz
    obtain ⟨w, hw⟩ := pick ({0, x, y, x + y} ∪ {z, z + x, z + y, z + (x + y)})
      ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_le_four Finset.card_le_four))
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    obtain ⟨⟨hw0, hwx, hwy, hws⟩, hwz, hwzx, hwzy, hwzs⟩ := hw
    have hzw : ∀ a, w ≠ z + a → z + w ≠ a := by
      intro a hne h
      apply hne
      rw [← h, cancel]
    have e1 := L z hz0 hzx hzy hzs
    have e2 := L w hw0 hwx hwy hws
    have e3 := L (z + w) (hsum z w (Ne.symm hwz)) (hzw x hwzx) (hzw y hwzy) (hzw _ hwzs)
    rw [fadd, fadd, fadd] at e3
    revert e1 e2 e3
    generalize f (x + y) z = a
    generalize f (x + y) w = b
    generalize f x z = c
    generalize f x w = d
    generalize f y z = e
    generalize f y w = g
    revert a b c d e g
    decide

/-! ### The field-like action -/

/-- The field-like condition makes the stabilizer transitive on `V_v ∖ {0}`. -/
lemma FieldLike.transitive (h2 : ∀ x : V, x + x = 0) (hV : (8 : ℕ∞) < ENat.card V)
    {G : AddSubgroup (AddAut V)} {o : V} {P : Type v} [Field P] (D : FieldLike G o P) :
    ∀ a ∈ D.compl, ∀ b ∈ D.compl, a ≠ 0 → b ≠ 0 → ∃ h ∈ G, h o = o ∧ h a = b := by
  classical
  have hθ0 : D.θ 0 = 0 := by
    by_contra hne
    -- every unit of `P` is `1`, so `P = {0, 1}` and `V` has at most four elements
    have hu : ∀ u : Pˣ, u = 1 := by
      intro u
      have h1 := D.similar (D.ψ.symm (Additive.ofMul u)) 0
      have h0 : (⟨(D.ψ.symm (Additive.ofMul u) : AddAut V) (0 : D.compl), D.invariant _ _ (0 : D.compl).2⟩ :
          D.compl) = 0 := Subtype.ext (by simp)
      rw [h0, AddEquiv.apply_symm_apply, toMul_ofMul] at h1
      exact Units.ext (mul_right_cancel₀ hne (by rw [← h1, Units.val_one, one_mul]))
    have hP : ∀ p : P, p = 0 ∨ p = 1 := by
      intro p
      by_cases hp : p = 0
      · exact Or.inl hp
      · right
        have := congrArg Units.val (hu (Units.mk0 p hp))
        simpa using this
    let p : V := D.θ.symm 0
    let q : V := D.θ.symm 1
    have hc : ∀ c : D.compl, (c : V) = p ∨ (c : V) = q := by
      intro c
      rcases hP (D.θ c) with h | h
      · left; exact congrArg Subtype.val (D.θ.eq_symm_apply.mpr h)
      · right; exact congrArg Subtype.val (D.θ.eq_symm_apply.mpr h)
    obtain ⟨y, hy⟩ := exists_notMem_of_card (V := V) (n := 8) hV {p, q, o + p, o + q}
      (Finset.card_le_four.trans (by norm_num))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    have : y ∈ AddSubgroup.zmultiples o ⊔ D.compl := by
      rw [D.isCompl.sup_eq_top]; exact AddSubgroup.mem_top y
    obtain ⟨c, hcm, w, hw, rfl⟩ := AddSubgroup.mem_sup.mp this
    rcases (mem_zmultiples_iff_of_two h2).mp hcm with rfl | rfl <;>
      rcases hc ⟨w, hw⟩ with h | h <;> simp_all
  intro a ha b hb ha0 hb0
  have hne : ∀ c (hc : c ∈ D.compl), c ≠ 0 → D.θ ⟨c, hc⟩ ≠ 0 := by
    intro c hc hc0 h
    have := D.θ.injective (h.trans hθ0.symm)
    exact hc0 (congrArg Subtype.val this)
  let u : Pˣ := Units.mk0 (D.θ ⟨b, hb⟩ / D.θ ⟨a, ha⟩) (div_ne_zero (hne b hb hb0) (hne a ha ha0))
  let h := D.ψ.symm (Additive.ofMul u)
  refine ⟨(h : AddAut V), h.2.1, h.2.2, ?_⟩
  have h1 := D.similar h ⟨a, ha⟩
  rw [show D.ψ h = Additive.ofMul u from D.ψ.apply_symm_apply _, toMul_ofMul] at h1
  rw [show (u : P) = D.θ ⟨b, hb⟩ / D.θ ⟨a, ha⟩ from rfl, div_mul_cancel₀ _ (hne a ha ha0)] at h1
  exact congrArg Subtype.val (D.θ.injective h1)

/-- No group as in Problem 18.60 exists in `Aut V` for any elementary abelian 2-group `V` with more
than 8 elements. The field `P` need not be locally finite or of characteristic 2. -/
theorem no_fieldLike_group_of_card_gt_eight (h2 : ∀ x : V, x + x = 0)
    (hV : (8 : ℕ∞) < ENat.card V) (G : AddSubgroup (AddAut V)) (hG : TransitiveOnNonzero G)
    {o : V} (ho : o ≠ 0) (P : Type v) [Field P] : IsEmpty (FieldLike G o P) :=
  ⟨fun D => no_transitive_group_of_card_gt_eight h2 hV G hG ho D.compl D.isCompl
    (fun h hh hho w hw => D.invariant ⟨h, hh, hho⟩ w hw) (D.transitive h2 hV)⟩

/-- **Kourovka Problem 18.60, the conjecture is true.** For an infinite countable elementary abelian
2-group `V` there is no subgroup `G` of `Aut V` with (a) and (b), even if (b) is only asked for one
non-zero element `o`. -/
theorem kourovka_18_60 (V : Type u) [AddCommGroup V] [Countable V] [Infinite V]
    (h2 : ∀ x : V, x + x = 0) :
    ¬ ∃ G : AddSubgroup (AddAut V), TransitiveOnNonzero G ∧
      ∃ o : V, o ≠ 0 ∧ ∃ (P : Type v) (_ : Field P),
        CharP P 2 ∧ IsLocallyFiniteField P ∧ Nonempty (FieldLike G o P) := by
  rintro ⟨G, hG, o, ho, P, _, -, -, ⟨D⟩⟩
  have hV : (8 : ℕ∞) < ENat.card V := by
    rw [ENat.card_eq_top_of_infinite]; exact ENat.natCast_lt_top 8
  exact (no_fieldLike_group_of_card_gt_eight h2 hV G hG ho P).false D

/-- The same with (b) asked for every non-zero element, as a corollary. -/
theorem kourovka_18_60_forall (V : Type u) [AddCommGroup V] [Countable V] [Infinite V]
    (h2 : ∀ x : V, x + x = 0) :
    ¬ ∃ G : AddSubgroup (AddAut V), TransitiveOnNonzero G ∧
      ∀ o : V, o ≠ 0 → ∃ (P : Type v) (_ : Field P),
        CharP P 2 ∧ IsLocallyFiniteField P ∧ Nonempty (FieldLike G o P) := by
  rintro ⟨G, hG, h⟩
  obtain ⟨o, ho⟩ := exists_ne (0 : V)
  exact kourovka_18_60 V h2 ⟨G, hG, o, ho, h o ho⟩

/-! ### The definitions are not vacuous -/

/-- The map `(a, b) ↦ (b, a + b)`, multiplication by a generator of `F_4^*`. -/
def sigma : AddAut (ZMod 2 × ZMod 2) where
  toFun x := (x.2, x.1 + x.2)
  invFun x := (x.1 + x.2, x.1)
  left_inv := by decide
  right_inv := by decide
  map_add' := by decide

/-- The automorphisms that commute with `sigma`. -/
def centralizerSigma : AddSubgroup (AddAut (ZMod 2 × ZMod 2)) where
  carrier := {g | ∀ x, g (sigma x) = sigma (g x)}
  zero_mem' := fun _ => rfl
  add_mem' := by
    intro a b ha hb x
    rw [AddAut.add_apply, AddAut.add_apply, hb, ha]
  neg_mem' := by
    intro a ha x
    apply a.injective
    rw [ha, AddAut.apply_neg_self, AddAut.apply_neg_self]

/-- With 4 elements in place of infinitely many, a group with (a) and (b) for every `o ≠ 0` exists.
(There is one with 8 elements too; that case was only checked by computer, outside Lean.) -/
theorem example_of_card_four :
    ∃ G : AddSubgroup (AddAut (ZMod 2 × ZMod 2)), TransitiveOnNonzero G ∧
      ∀ o : ZMod 2 × ZMod 2, o ≠ 0 →
        CharP (ZMod 2) 2 ∧ IsLocallyFiniteField (ZMod 2) ∧ Nonempty (FieldLike G o (ZMod 2)) := by
  have hs : sigma ∈ centralizerSigma := fun _ => rfl
  refine ⟨centralizerSigma, ?_, ?_⟩
  · intro a b ha hb
    have : ∀ a b : ZMod 2 × ZMod 2, a ≠ 0 → b ≠ 0 →
        b = a ∨ b = sigma a ∨ b = sigma (sigma a) := by decide
    rcases this a b ha hb with rfl | rfl | rfl
    · exact ⟨0, AddSubgroup.zero_mem _, rfl⟩
    · exact ⟨sigma, hs, rfl⟩
    · exact ⟨sigma + sigma, AddSubgroup.add_mem _ hs hs, rfl⟩
  · intro o ho
    refine ⟨inferInstance, fun s _ => Set.toFinite _, ⟨?_⟩⟩
    have h2 : ∀ x : ZMod 2 × ZMod 2, x + x = 0 := by decide
    have hcov : ∀ o x : ZMod 2 × ZMod 2, o ≠ 0 →
        x = 0 ∨ x = o ∨ x = sigma o ∨ x = sigma (sigma o) := by decide
    -- the stabilizer is trivial
    have htriv : ∀ h : stab centralizerSigma o, h = 0 := by
      rintro ⟨h, hh, hho⟩
      apply Subtype.ext
      apply AddEquiv.ext
      intro x
      change h x = x
      have e1 : h (sigma o) = sigma o := by rw [hh o, hho]
      rcases hcov o x ho with rfl | rfl | rfl | rfl
      · exact map_zero h
      · exact hho
      · exact e1
      · rw [hh (sigma o), e1]
    have hso : sigma o ≠ 0 := fun h => ho ((map_eq_zero_iff sigma sigma.injective).mp h)
    have hmem : ∀ x : AddSubgroup.zmultiples (sigma o), x = 0 ∨ (x : ZMod 2 × ZMod 2) = sigma o := by
      intro x
      rcases (mem_zmultiples_iff_of_two h2).mp x.2 with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr h
    refine
      { compl := AddSubgroup.zmultiples (sigma o)
        isCompl := ?_
        invariant := fun h w hw => by rw [htriv h]; exact hw
        ψ :=
          { toFun := fun _ => 0
            invFun := fun _ => 0
            left_inv := fun h => (htriv h).symm
            right_inv := fun u => by
              have : ∀ u : (ZMod 2)ˣ, 1 = u := by decide
              exact this u.toMul
            map_add' := fun _ _ => (add_zero _).symm }
        θ :=
          { toFun := fun x => if x = 0 then 0 else 1
            invFun := fun p => if p = 0 then 0 else ⟨sigma o, AddSubgroup.mem_zmultiples _⟩
            left_inv := ?_
            right_inv := ?_ }
        similar := ?_ }
    · refine IsCompl.of_eq ?_ ?_
      · rw [eq_bot_iff]
        rintro x ⟨hx1, hx2⟩
        have hx1' := (mem_zmultiples_iff_of_two h2).mp hx1
        have hx2' := (mem_zmultiples_iff_of_two h2).mp hx2
        have : ∀ o x : ZMod 2 × ZMod 2, o ≠ 0 → (x = 0 ∨ x = o) → (x = 0 ∨ x = sigma o) →
            x = 0 := by decide
        exact this o x ho hx1' hx2'
      · rw [eq_top_iff]
        intro x _
        have h1 : o ∈ AddSubgroup.zmultiples o ⊔ AddSubgroup.zmultiples (sigma o) :=
          AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples _)
        have h3 : sigma o ∈ AddSubgroup.zmultiples o ⊔ AddSubgroup.zmultiples (sigma o) :=
          AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)
        have h4 : ∀ o : ZMod 2 × ZMod 2, sigma (sigma o) = o + sigma o := by decide
        rcases hcov o x ho with rfl | rfl | rfl | rfl
        · exact AddSubgroup.zero_mem _
        · exact h1
        · exact h3
        · rw [h4]; exact AddSubgroup.add_mem _ h1 h3
    · intro x
      rcases hmem x with rfl | hx
      · simp
      · have hx0 : x ≠ 0 := fun h => hso (by rw [← hx, h]; rfl)
        simp only [hx0, ite_false, one_ne_zero]
        exact Subtype.ext hx.symm
    · intro p
      rcases zmod_two_cases p with rfl | rfl
      · simp
      · have : (⟨sigma o, AddSubgroup.mem_zmultiples _⟩ : AddSubgroup.zmultiples (sigma o)) ≠ 0 :=
          fun h => hso (congrArg Subtype.val h)
        simp [this]
    · intro h w
      obtain rfl := htriv h
      have h1 : ((((0 : Additive (ZMod 2)ˣ)).toMul : (ZMod 2)ˣ) : ZMod 2) = 1 := rfl
      change _ = ((((0 : Additive (ZMod 2)ˣ)).toMul : (ZMod 2)ˣ) : ZMod 2) * _
      rw [h1, one_mul]
      rfl

end Kourovka1860
