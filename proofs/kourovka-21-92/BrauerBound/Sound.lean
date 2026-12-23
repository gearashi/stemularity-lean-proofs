module

public import BrauerBound.Code

@[expose] public section

/-!
# What the codes and Boolean checks mean

`Act f g`: the map `f` on scaled points is the permutation `g`.  `G` is any subgroup of
`Equiv.Perm (Fin 42)` in which an element is determined by the images of the five base points.
-/

namespace BrauerBound

/-- Permutations of the 42 points (21 points and 21 lines of the projective plane over `𝔽₄`). -/
abbrev V := Equiv.Perm (Fin 42)

/-- The coded map `f` is the permutation `g`. -/
def Act (f : ℕ → ℕ) (g : V) : Prop := ∀ x : Fin 42, f (9 * (x : ℕ)) = 9 * (g x : ℕ)

theorem Act.comp {f f' : ℕ → ℕ} {g g' : V} (h : Act f g) (h' : Act f' g') :
    Act (fun x => f (f' x)) (g * g') := by
  intro x; change f (f' (9 * x)) = _; rw [h' x, h]; rfl

theorem Act.id : Act (fun x => x) 1 := fun _ => rfl

theorem Act.unique {f : ℕ → ℕ} {g g' : V} (h : Act f g) (h' : Act f g') : g = g' := by
  ext x; have := (h x).symm.trans (h' x); omega

theorem Act.congr {f f' : ℕ → ℕ} {g : V} (h : Act f g) (e : ∀ x : Fin 42, f' (9 * x) = f (9 * x)) :
    Act f' g := fun x => (e x).trans (h x)

theorem cond_and {a b : Bool} : cond a b false = true ↔ a = true ∧ b = true := by
  cases a <;> simp

theorem cond_or {a b : Bool} : cond a true b = true ↔ a = true ∨ b = true := by
  cases a <;> simp

theorem cond_not {a b : Bool} : cond a false b = true ↔ a = false ∧ b = true := by
  cases a <;> simp

theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by cases n <;> rfl

theorem allB_iff {f : ℕ → Bool} {n : ℕ} : allB f n = true ↔ ∀ q < n, f q = true := by
  induction n with
  | zero => simp [allB]
  | succ n ih =>
    change cond (f n) (allB f n) false = true ↔ _
    rw [cond_and, ih]
    constructor
    · rintro ⟨h1, h2⟩ q hq
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq with h | h
      · exact h2 q h
      · exact h ▸ h1
    · exact fun h => ⟨h n (Nat.lt_succ_self n), fun q hq => h q (Nat.lt_succ_of_lt hq)⟩

theorem nth_nil {α : Type} (d : α) (i : ℕ) : nth d [] i = d := rfl
theorem nth_zero {α : Type} (d a : α) (l : List α) : nth d (a :: l) 0 = a := rfl
theorem nth_succ {α : Type} (d a : α) (l : List α) (i : ℕ) :
    nth d (a :: l) (i + 1) = nth d l i := rfl

theorem len_eq {α : Type} (l : List α) : len l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg Nat.succ ih

theorem allL_iff {α : Type} (d : α) {l : List α} {f : ℕ → α → Bool} {s : ℕ} :
    allL l f s = true ↔ ∀ i < l.length, f (s + i) (nth d l i) = true := by
  induction l generalizing s with
  | nil => simp [allL]
  | cons a l ih =>
    change cond (f s a) (allL l f (s + 1)) false = true ↔ _
    rw [cond_and, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      cases i with
      | zero => exact h1
      | succ i =>
        rw [nth_succ, show s + (i + 1) = s + 1 + i by omega]
        exact h2 i (by simpa using hi)
    · intro h
      refine ⟨h 0 (by simp), fun i hi => ?_⟩
      have := h (i + 1) (by simpa using hi)
      rwa [nth_succ, show s + (i + 1) = s + 1 + i by omega] at this

theorem mem_iff_nth {α : Type} (d : α) {l : List α} {a : α} :
    a ∈ l ↔ ∃ i < l.length, nth d l i = a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.mem_cons, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨0, by simp, h.symm⟩
      · exact ⟨i + 1, by simpa using hi, h⟩
    · rintro ⟨i, hi, h⟩
      cases i with
      | zero => exact Or.inl h.symm
      | succ i => exact Or.inr ⟨i, by simpa using hi, h⟩

theorem eq42_iff {f g : ℕ → ℕ} : eq42 f g = true ↔ ∀ x : Fin 42, f (9 * x) = g (9 * x) := by
  unfold eq42
  rw [allB_iff]
  exact ⟨fun h x => Nat.eq_of_beq_eq_true (h x x.2),
    fun h q hq => by have := h ⟨q, hq⟩; simpa using this⟩

theorem Act.of_eq42 {f f' : ℕ → ℕ} {g : V} (h : Act f g) (e : eq42 f' f = true) : Act f' g :=
  h.congr (eq42_iff.mp e)

/-- An element of `G` is determined by the images of the points 5, 1, 0, 10, 3. -/
def Base (G : Subgroup V) : Prop :=
  ∀ g ∈ G, g 5 = 5 → g 1 = 1 → g 0 = 0 → g 10 = 10 → g 3 = 3 → g = 1

theorem eq5_iff {G : Subgroup V} (hG : Base G) {f f' : ℕ → ℕ} {g g' : V} (hg : g ∈ G) (hg' : g' ∈ G)
    (h : Act f g) (h' : Act f' g') : eq5 f f' = true ↔ g = g' := by
  unfold eq5
  simp only [cond_and, Nat.beq_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have key : ∀ x : Fin 42, f (9 * x) = f' (9 * x) → (g'⁻¹ * g) x = x := by
      intro x hx
      rw [h x, h' x] at hx
      have : g x = g' x := by ext; omega
      simp [this]
    have := hG (g'⁻¹ * g) (G.mul_mem (G.inv_mem hg') hg) (key 5 h1) (key 1 h2) (key 0 h3) (key 10 h4)
      (key 3 h5)
    exact (inv_mul_eq_one.mp this).symm
  · rintro rfl
    have e : ∀ x : Fin 42, f (9 * x) = f' (9 * x) := fun x => (h x).trans (h' x).symm
    exact ⟨e 5, e 1, e 0, e 10, e 3⟩

end BrauerBound

/-!
# Soundness of the checks, part 1: tables, large subgroups, one node
-/

namespace BrauerBound

open Subgroup

/-- A nonempty set of a finite group closed under left multiplication by generators is everything
generated. -/
theorem mem_of_gens {Γ : Type*} [Group Γ] [Finite Γ] {S U : Set Γ} (h1 : (1 : Γ) ∈ U)
    (h : ∀ s ∈ S, ∀ u ∈ U, s * u ∈ U) {g : Γ} (hg : g ∈ closure S) : g ∈ U := by
  have key : ∀ g ∈ closure S, ∀ u ∈ U, g * u ∈ U := by
    intro g hg
    induction hg using closure_induction with
    | mem x hx => exact h x hx
    | one => intro u hu; simpa using hu
    | mul x y _ _ hx hy => intro u hu; rw [mul_assoc]; exact hx _ (hy _ hu)
    | inv x _ hx =>
      have hp : ∀ n : ℕ, ∀ u ∈ U, x ^ n * u ∈ U := by
        intro n
        induction n with
        | zero => intro u hu; simpa using hu
        | succ n ih => intro u hu; rw [pow_succ, mul_assoc]; exact ih _ (hx _ hu)
      intro u hu
      have hx' : x⁻¹ = x ^ (orderOf x - 1) := by
        rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one]
      rw [hx']; exact hp _ u hu
  simpa using key g hg 1 h1

variable (G : Subgroup V)

/-- Entry `i` of the table `P` is an element of `G`. -/
def Good (P i : ℕ) : Prop := ∃ g ∈ G, Act (at' P i) g

open Classical in
/-- The element of `G` stored as entry `i` of the table `P`. -/
noncomputable def el (P i : ℕ) : V := if h : Good G P i then h.choose else 1

variable {G}

theorem el_mem (P i : ℕ) : el G P i ∈ G := by
  unfold el; split
  · next h => exact h.choose_spec.1
  · exact G.one_mem

theorem Good.act {P i : ℕ} (h : Good G P i) : Act (at' P i) (el G P i) := by
  unfold el; rw [dite_eq_left h]; exact h.choose_spec.2

theorem el_eq {P i : ℕ} {g : V} (hg : g ∈ G) (h : Act (at' P i) g) : el G P i = g :=
  (Good.act ⟨g, hg, h⟩).unique h

theorem evb_good {f0 f1 : ℕ → ℕ} {a b : V} (ha : a ∈ G) (hb : b ∈ G) (h0 : Act f0 a)
    (h1 : Act f1 b) (fuel w : ℕ) : ∃ g ∈ G, Act (evb f0 f1 fuel w) g := by
  induction fuel generalizing w with
  | zero => exact ⟨1, G.one_mem, Act.id⟩
  | succ n ih =>
    obtain ⟨g, hg, hga⟩ := ih (Nat.div w 2)
    by_cases h : Nat.beq w 1 = true
    · refine ⟨1, G.one_mem, Act.id.congr fun x => ?_⟩
      change cond (Nat.beq w 1) _ _ = _
      rw [h]; rfl
    · by_cases h' : Nat.beq (Nat.mod w 2) 0 = true
      · refine ⟨g * a, G.mul_mem hg ha, (hga.comp h0).congr fun x => ?_⟩
        change cond (Nat.beq w 1) _ (evb f0 f1 n (Nat.div w 2) (cond _ _ _)) = _
        rw [Bool.not_eq_true] at h
        rw [h, h']; rfl
      · refine ⟨g * b, G.mul_mem hg hb, (hga.comp h1).congr fun x => ?_⟩
        change cond (Nat.beq w 1) _ (evb f0 f1 n (Nat.div w 2) (cond _ _ _)) = _
        rw [Bool.not_eq_true] at h h'
        rw [h, h']; rfl

/-- What `chkU` gives. -/
def UOK (G : Subgroup V) (UU : ℕ) : Prop := ∀ i < 128, Good G UU i

theorem UOK.of_chk {cA cB UU UW : ℕ} {a b : V} (ha : a ∈ G) (hb : b ∈ G) (h0 : Act (at' cA 0) a)
    (h1 : Act (at' cB 0) b) (h : chkU cA cB UU UW = true) : UOK G UU := by
  intro i hi
  obtain ⟨g, hg, hga⟩ := evb_good ha hb h0 h1 24 (dig 24 16777215 UW i)
  exact ⟨g, hg, hga.of_eq42 (allB_iff.mp h i hi)⟩

theorem land_lt (e : ℕ) : Nat.land e 127 < 128 := by
  have : Nat.land e 127 = e &&& 127 := rfl
  rw [this, show (127 : ℕ) = 2 ^ 7 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by norm_num)

theorem up_good {UU : ℕ} (hU : UOK G UU) (e : ℕ) : ∃ g ∈ G, Act (up UU e) g :=
  ⟨_, G.mul_mem (el_mem _ _) (G.mul_mem (el_mem _ _) (G.mul_mem (el_mem _ _) (el_mem _ _))),
    ((hU _ (land_lt _)).act).comp (((hU _ (land_lt _)).act).comp
      (((hU _ (land_lt _)).act).comp ((hU _ (land_lt _)).act)))⟩

variable (G) in
/-- The group generated by the entries of `E` at the positions in `mg`. -/
def X (E : ℕ) (mg : List ℕ) : Subgroup V := closure {g | ∃ j ∈ mg, g = el G E j}

theorem X_le (E : ℕ) (mg : List ℕ) : X G E mg ≤ G :=
  (closure_le _).mpr (by rintro _ ⟨j, _, rfl⟩; exact el_mem _ _)

variable (G) in
/-- What the checks of a large subgroup give. -/
structure TopOK (t : Top) : Prop where
  good : ∀ m < t.nE, Good G t.E m
  one : el G t.E 0 = 1
  mem : ∀ m < t.nE, el G t.E m ∈ X G t.E t.mg
  tgood : ∀ i < t.nT1, Good G t.T1 i
  tone : el G t.T1 0 = 1
  cover : ∀ g ∈ G, ∃ i < t.nT1, ∃ m ∈ X G t.E t.mg, g = el G t.T1 i * m
  npos : 0 < t.nE
  tpos : 0 < t.nT1

theorem TopOK.of_chk (hG : Base G) {cA cB UU : ℕ} {a b : V} (ha : a ∈ G) (hb : b ∈ G)
    (h0 : Act (at' cA 0) a) (h1 : Act (at' cB 0) b) (hcl : G = closure {a, b}) (hU : UOK G UU)
    {t : Top} (hmg : ∀ i < t.gu.length, i + 1 ∈ t.mg)
    (c1 : chkTop1 UU t = true) (c2 : chkTop2 UU t = true) (c3 : chkTop3 cA cB t = true) :
    TopOK G t := by
  unfold chkTop1 at c1
  unfold chkTop2 at c2
  simp only [cond_and, len_eq, allB_iff, allL_iff 0, cond_or, force_eq, Nat.blt_eq, Nat.ble_eq] at c1 c2
  obtain ⟨c10, c11, c12⟩ := c1
  obtain ⟨c20, c21, c22, c23⟩ := c2
  have g0 : Act (at' t.E 0) 1 := Act.id.of_eq42 c10
  have hgen : ∀ i < t.gu.length, Good G t.E (i + 1) := by
    intro i hi
    obtain ⟨g, hg, hga⟩ := up_good hU (nth 0 t.gu i)
    have := c11 i hi
    rw [Nat.zero_add] at this
    exact ⟨g, hg, hga.of_eq42 this⟩
  have key : ∀ m < t.nE, Good G t.E m ∧ el G t.E m ∈ X G t.E t.mg := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      rcases c12 m hm with h | ⟨h2, h3, h4⟩
      · cases m with
        | zero => exact ⟨⟨1, G.one_mem, g0⟩, by rw [el_eq G.one_mem g0]; exact one_mem _⟩
        | succ i =>
          have hi : i < t.gu.length := h
          exact ⟨hgen i hi, subset_closure ⟨i + 1, hmg i hi, rfl⟩⟩
      · obtain ⟨p1, p2⟩ := ih _ h2 (h2.trans hm)
        have q1 := hgen _ h3
        have hc := (q1.act.comp p1.act).of_eq42 h4
        have hm' := G.mul_mem (el_mem (G := G) t.E (Nat.shiftRight (dig 16 65535 t.bfs m) 11 + 1))
          (el_mem (G := G) t.E (Nat.land (dig 16 65535 t.bfs m) 2047))
        refine ⟨⟨_, hm', hc⟩, ?_⟩
        rw [el_eq hm' hc]
        exact mul_mem (subset_closure ⟨_, hmg _ h3, rfl⟩) p2
  have tg : ∀ i < t.nT1, Good G t.T1 i := by
    intro i hi
    obtain ⟨g, hg, hga⟩ := up_good hU (dig 28 268435455 t.tu i)
    exact ⟨g, hg, hga.of_eq42 (c23 i hi)⟩
  have t1 : el G t.T1 0 = 1 := (eq5_iff hG (el_mem _ _) G.one_mem (tg 0 c22).act Act.id).mp c20
  refine ⟨fun m hm => (key m hm).1, el_eq G.one_mem g0, fun m hm => (key m hm).2, tg, t1, ?_,
    by omega, c22⟩
  have clo : ∀ (s c : ℕ) (x : V), x ∈ G → Act (at' c 0) x → ∀ i < t.nT1, cloOK t s c i = true →
      ∃ i' < t.nT1, ∃ m ∈ X G t.E t.mg, x * el G t.T1 i = el G t.T1 i' * m := by
    intro s c x hx hxa i hi hc
    unfold cloOK at hc
    simp only [cond_and, force_eq, Nat.blt_eq] at hc
    obtain ⟨d1, d2, d3⟩ := hc
    refine ⟨_, d1, _, (key _ d2).2, ?_⟩
    exact (eq5_iff hG (G.mul_mem hx (el_mem _ _)) (G.mul_mem (el_mem _ _) (el_mem _ _))
      (hxa.comp (tg i hi).act) ((tg _ d1).act.comp (key _ d2).1.act)).mp d3
  have c3' : ∀ i < t.nT1, cloOK t 0 cA i = true ∧ cloOK t 1 cB i = true := by
    intro i hi; have := allB_iff.mp c3 i hi; rwa [cond_and] at this
  intro g hg
  rw [hcl] at hg
  refine mem_of_gens (S := {a, b})
    (U := {g | ∃ i < t.nT1, ∃ m ∈ X G t.E t.mg, g = el G t.T1 i * m}) ?_ ?_ hg
  · exact ⟨0, c22, 1, one_mem _, by rw [t1, one_mul]⟩
  · rintro s hs _ ⟨i, hi, m, hm, rfl⟩
    rcases hs with rfl | rfl
    · obtain ⟨i', hi', m', hm', e⟩ := clo 0 cA _ ha h0 i hi (c3' i hi).1
      exact ⟨i', hi', m' * m, mul_mem hm' hm, by rw [← mul_assoc, e, mul_assoc]⟩
    · obtain ⟨i', hi', m', hm', e⟩ := clo 1 cB _ hb h1 i hi (c3' i hi).2
      exact ⟨i', hi', m' * m, mul_mem hm' hm, by rw [← mul_assoc, e, mul_assoc]⟩

variable (G) in
/-- The subgroup generated by a list of codes. -/
def Kn (gc : List ℕ) : Subgroup V := closure {g | ∃ c ∈ gc, g = el G c 0}

theorem Kn_le (gc : List ℕ) : Kn G gc ≤ G :=
  (closure_le _).mpr (by rintro _ ⟨j, _, rfl⟩; exact el_mem _ _)

variable (G) in
/-- What `chkA` gives. -/
structure AOK (gc : List ℕ) (nd : Node) : Prop where
  gen : ∀ a < nd.ng, Act (ek nd (a + 1)) (el G (nth 0 gc a) 0)
  mem : ∀ k, ∃ g ∈ Kn G gc, Act (ek nd k) g
  all : ∀ g ∈ Kn G gc, ∃ k < nd.n, Act (ek nd k) g
  leng : gc.length = nd.ng
  codes : ∀ c ∈ gc, Good G c 0

theorem AOK.of_chk (hG : Base G) {gc : List ℕ} {nd : Node} (ht : TopOK G nd.top)
    (c : chkA gc nd = true) : AOK G gc nd := by
  unfold chkA at c
  simp only [cond_and, len_eq, allB_iff, allL_iff 0, cond_or, force_eq, Nat.blt_eq, Nat.ble_eq,
    Nat.beq_eq] at c
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := c
  have e0 : Act (ek nd 0) 1 := by
    have := (ht.good 0 ht.npos).act
    rw [ht.one] at this
    unfold ek; rw [c0]; exact this
  have ea : ∀ k < nd.n, Act (ek nd k) (el G nd.top.E (ix nd.el k)) := fun k hk => (ht.good _ (c4 k hk)).act
  have g1 : ∀ a < nd.ng, Good G (nth 0 gc a) 0 := by
    intro a ha
    have h := c5 a (c2 ▸ ha)
    rw [Nat.zero_add] at h
    have h' := ea (a + 1) (by omega)
    refine ⟨_, el_mem nd.top.E (ix nd.el (a + 1)), h'.congr fun x => (eq42_iff.mp h x).symm⟩
  have g2 : ∀ a < nd.ng, Act (ek nd (a + 1)) (el G (nth 0 gc a) 0) := by
    intro a ha
    have h := c5 a (c2 ▸ ha)
    rw [Nat.zero_add] at h
    exact (g1 a ha).act.of_eq42 h
  have g3 : ∀ a < nd.ng, el G (nth 0 gc a) 0 ∈ Kn G gc := fun a ha =>
    subset_closure ⟨_, (mem_iff_nth 0).mpr ⟨a, c2 ▸ ha, rfl⟩, rfl⟩
  have key : ∀ k < nd.n, ∃ g ∈ Kn G gc, Act (ek nd k) g := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      rcases c6 m hm with h | ⟨h2, h3, h4⟩
      · cases m with
        | zero => exact ⟨1, one_mem _, e0⟩
        | succ i => exact ⟨_, g3 i h, g2 i h⟩
      · obtain ⟨g, hg, hga⟩ := ih _ h2 (h2.trans hm)
        refine ⟨_, mul_mem (g3 _ h3) hg, ?_⟩
        have := (eq5_iff hG (el_mem _ _) (G.mul_mem (el_mem _ _) (Kn_le _ hg)) (ea m hm)
          ((g2 _ h3).comp hga)).mp h4
        rw [← this]; exact ea m hm
  refine ⟨g2, ?_, ?_, c2, ?_⟩
  · intro k
    by_cases hk : k < nd.n
    · exact key k hk
    · refine ⟨1, one_mem _, e0.congr fun x => ?_⟩
      have : ix nd.el k = 0 := by
        unfold ix dig
        have h1 : Nat.shiftRight nd.el (Nat.mul 11 k) = 0 := by
          change nd.el >>> (11 * k) = 0
          have c1' : nd.el >>> (11 * nd.n) = 0 := c1
          rw [show 11 * k = 11 * nd.n + 11 * (k - nd.n) by omega, Nat.shiftRight_add, c1',
            Nat.zero_shiftRight]
        rw [h1]; rfl
      unfold ek; rw [this, c0]
  · intro g hg
    refine mem_of_gens (U := {g | ∃ k < nd.n, Act (ek nd k) g}) ⟨0, by omega, e0⟩ ?_ hg
    rintro _ ⟨c, hc, rfl⟩ u ⟨m, hm, hu⟩
    obtain ⟨a, ha, rfl⟩ := (mem_iff_nth 0).mp hc
    rw [c2] at ha
    obtain ⟨h1, h2⟩ := c7 m hm a ha
    refine ⟨_, h1, ?_⟩
    obtain ⟨u', hu', hua⟩ := key m hm
    obtain ⟨v, hv, hva⟩ := key _ h1
    rw [hu.unique hua]
    rw [(eq5_iff hG (G.mul_mem (el_mem _ _) (Kn_le _ hu')) (Kn_le _ hv) ((g2 a ha).comp hua) hva).mp h2]
    exact hva
  · intro c hc
    obtain ⟨a, ha, rfl⟩ := (mem_iff_nth 0).mp hc
    exact g1 a (c2 ▸ ha)

end BrauerBound

/-!
# Soundness of the checks, part 2: from one subgroup to larger ones
-/

namespace BrauerBound

open Subgroup

variable {G : Subgroup V}

/-- The number of conjugacy classes. -/
noncomputable def kc (H : Subgroup V) : ℕ := Nat.card (ConjClasses H)

theorem kc_le_of_reps {H : Subgroup V} {n : ℕ} (r : ℕ → V) (hr : ∀ c < n, r c ∈ H)
    (h : ∀ x ∈ H, ∃ c < n, ∃ y ∈ H, y * r c = x * y) : kc H ≤ n := by
  classical
  let f : Fin n → ConjClasses H := fun c => ConjClasses.mk ⟨r c, hr c c.2⟩
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨⟨x, hx⟩, rfl⟩ := ConjClasses.mk_surjective q
    obtain ⟨c, hc, y, hy, e⟩ := h x hx
    refine ⟨⟨c, hc⟩, ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨⟨y, hy⟩, ?_⟩)⟩
    ext1
    simp only [coe_mul, coe_inv]
    rw [e, mul_inv_cancel_right]
  simpa [kc] using Nat.card_le_card_of_surjective f hf

theorem kc_map (H : Subgroup V) (z : V) : kc (H.map (MulAut.conj z).toMonoidHom) = kc H := by
  let e : H ≃* H.map (MulAut.conj z).toMonoidHom := (MulAut.conj z).subgroupMap H
  refine (Nat.card_congr (Equiv.ofBijective (ConjClasses.map (e : H →* _)) ⟨?_, ?_⟩)).symm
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

/-- Class bound (large `K`). -/
theorem cls_large (hG : Base G) {gc : List ℕ} {nd : Node} (hA : AOK G gc nd)
    (hs : nd.small = false) (c : chkCls nd = true) : kc (Kn G gc) ≤ 22 := by
  unfold chkCls at c
  rw [hs] at c
  change cond _ _ false = true at c
  simp only [cond_and, allB_iff, force_eq, Nat.blt_eq, Nat.ble_eq] at c
  obtain ⟨c1, c2⟩ := c
  choose e he hea using hA.mem
  refine (kc_le_of_reps (n := nd.nc) (fun i => e (ix nd.crep i)) (fun i _ => he _) ?_).trans c1
  intro x hx
  obtain ⟨m, hm, hma⟩ := hA.all x hx
  obtain ⟨h1, h2⟩ := c2 m hm
  refine ⟨_, h1, e (Nat.shiftRight (dig 16 65535 nd.ccert m) 5), he _, ?_⟩
  exact (eq5_iff hG (G.mul_mem (Kn_le _ (he _)) (Kn_le _ (he _)))
    (G.mul_mem (Kn_le _ hx) (Kn_le _ (he _))) ((hea _).comp (hea _)) (hma.comp (hea _))).mp h2

/-- Size bound (small `K`). -/
theorem cls_small {gc : List ℕ} {nd : Node} (hA : AOK G gc nd)
    (hs : nd.small = true) (c : chkCls nd = true) : Nat.card (Kn G gc) ≤ 22 := by
  unfold chkCls at c
  rw [hs] at c
  have c' : nd.n ≤ 22 := by simpa using c
  choose e he hea using hA.mem
  have hf : Function.Surjective (fun k : Fin nd.n => (⟨e k, he k⟩ : Kn G gc)) := by
    rintro ⟨x, hx⟩
    obtain ⟨k, hk, hka⟩ := hA.all x hx
    exact ⟨⟨k, hk⟩, Subtype.ext ((hea k).unique hka)⟩
  have := Nat.card_le_card_of_surjective _ hf
  rw [Nat.card_fin] at this
  exact this.trans c'

/-- Cosets inside the large subgroup. -/
theorem cov_inner (hG : Base G) {gc : List ℕ} {nd : Node} (ht : TopOK G nd.top) (hA : AOK G gc nd)
    (c : chkCov nd = true) :
    (∀ j < nd.nT2, Good G nd.top.E (ix nd.t2 j)) ∧ el G nd.top.E (ix nd.t2 0) = 1 ∧ 0 < nd.nT2 ∧
    ∀ g ∈ X G nd.top.E nd.mg, ∃ j < nd.nT2, ∃ k ∈ Kn G gc, g = el G nd.top.E (ix nd.t2 j) * k := by
  unfold chkCov at c
  simp only [cond_and, len_eq, allB_iff, allL_iff 0, force_eq, Nat.blt_eq, Nat.beq_eq] at c
  obtain ⟨c0, c1, c2, c3, c4⟩ := c
  have hg : ∀ j < nd.nT2, Good G nd.top.E (ix nd.t2 j) := fun j hj => ht.good _ (c2 j hj)
  have h1 : el G nd.top.E (ix nd.t2 0) = 1 := by rw [c0]; exact ht.one
  refine ⟨hg, h1, c1, ?_⟩
  intro g hgm
  refine mem_of_gens (U := {g | ∃ j < nd.nT2, ∃ k ∈ Kn G gc, g = el G nd.top.E (ix nd.t2 j) * k})
    ⟨0, c1, 1, one_mem _, by rw [h1, one_mul]⟩ ?_ hgm
  rintro _ ⟨m, hm, rfl⟩ _ ⟨j, hj, k, hk, rfl⟩
  obtain ⟨a, ha, rfl⟩ := (mem_iff_nth 0).mp hm
  obtain ⟨d1, d2⟩ := c4 j hj a ha
  have d3 := c3 a ha
  obtain ⟨u, hu, hua⟩ := hA.mem (Nat.shiftRight (dig 24 16777215 nd.clo2
    ((j.mul nd.mg.length).add (0 + a))) 11)
  refine ⟨_, d1, u * k, mul_mem hu hk, ?_⟩
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  exact (eq5_iff hG (G.mul_mem (el_mem _ _) (el_mem _ _)) (G.mul_mem (el_mem _ _) (Kn_le _ hu))
    ((ht.good _ d3).act.comp (hg j hj).act) ((hg _ d1).act.comp hua)).mp d2

/-- Coset representative number `q`. -/
noncomputable def tg (G : Subgroup V) (nd : Node) (q : ℕ) : V :=
  el G nd.top.T1 (q / nd.nT2) * el G nd.top.E (ix nd.t2 (q % nd.nT2))

theorem tg_mem (nd : Node) (q : ℕ) : tg G nd q ∈ G := G.mul_mem (el_mem _ _) (el_mem _ _)

theorem tq_act (hG : Base G) {gc : List ℕ} {nd : Node} (ht : TopOK G nd.top) (hA : AOK G gc nd)
    (c : chkCov nd = true) (hq : nd.nq = nd.nT1 * nd.nT2) (hle : nd.nT1 ≤ nd.top.nT1)
    {q : ℕ} (h : q < nd.nq) : Act (tq nd q) (tg G nd q) := by
  obtain ⟨h1, _, h3, _⟩ := cov_inner hG ht hA c
  have h4 : q / nd.nT2 < nd.nT1 := by rw [Nat.div_lt_iff_lt_mul h3]; omega
  exact (ht.tgood (q / nd.nT2) (by omega)).act.comp (h1 _ (Nat.mod_lt _ h3)).act

theorem tg_zero (hG : Base G) {gc : List ℕ} {nd : Node} (ht : TopOK G nd.top) (hA : AOK G gc nd)
    (c : chkCov nd = true) : tg G nd 0 = 1 := by
  obtain ⟨_, h2, _, _⟩ := cov_inner hG ht hA c
  unfold tg
  rw [Nat.zero_div, Nat.zero_mod, ht.tone, h2, one_mul]

/-- Cosets of `K` in `G` (large `K`). -/
theorem cover_large (hG : Base G) {gc : List ℕ} {nd : Node} (ht : TopOK G nd.top) (hA : AOK G gc nd)
    (c : chkCov nd = true) (hq : nd.nq = nd.nT1 * nd.nT2) (hT : nd.nT1 = nd.top.nT1)
    (hmg : nd.mg = nd.top.mg) : ∀ g ∈ G, ∃ q < nd.nq, ∃ k ∈ Kn G gc, g = tg G nd q * k := by
  intro g hg
  obtain ⟨h1, _, h3, h4⟩ := cov_inner hG ht hA c
  obtain ⟨i, hi, m, hm, rfl⟩ := ht.cover g hg
  rw [← hmg] at hm
  obtain ⟨j, hj, k, hk, rfl⟩ := h4 m hm
  refine ⟨i * nd.nT2 + j, ?_, k, hk, ?_⟩
  · rw [hq]; rw [← hT] at hi
    calc i * nd.nT2 + j < i * nd.nT2 + nd.nT2 := by omega
      _ = (i + 1) * nd.nT2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hi
  · unfold tg
    rw [mul_comm i, Nat.mul_add_div h3, Nat.div_eq_of_lt hj, add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hj, mul_assoc]

/-- Cosets of `K` in the group generated by `mg` (small `K`). -/
theorem cover_small (hG : Base G) {gc : List ℕ} {nd : Node} (ht : TopOK G nd.top) (hA : AOK G gc nd)
    (c : chkCov nd = true) (hq : nd.nq = nd.nT1 * nd.nT2) (hT : nd.nT1 = 1) :
    ∀ g ∈ X G nd.top.E nd.mg, ∃ q < nd.nq, ∃ k ∈ Kn G gc, g = tg G nd q * k := by
  intro g hg
  obtain ⟨h1, _, h3, h4⟩ := cov_inner hG ht hA c
  obtain ⟨j, hj, k, hk, rfl⟩ := h4 g hg
  refine ⟨j, by rw [hq, hT, one_mul]; exact hj, k, hk, ?_⟩
  unfold tg
  rw [Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, ht.tone, one_mul]

theorem evw_good {K : Subgroup V} {k : ℕ → ℕ → ℕ} {r : ℕ → ℕ} {x : V}
    (hk : ∀ i, ∃ g ∈ K, Act (k i) g) (hx : x ∈ K) (hr : Act r x) (fuel w : ℕ) :
    ∃ g ∈ K, Act (evw k r fuel w) g := by
  induction fuel generalizing w with
  | zero => exact ⟨1, one_mem _, Act.id⟩
  | succ n ih =>
    obtain ⟨u, hu, hua⟩ := hk (Nat.pred (Nat.mod w 4096))
    by_cases h : Nat.beq (Nat.div w 4096) 0 = true
    · refine ⟨u, hu, hua.congr fun y => ?_⟩
      change cond (Nat.beq (Nat.div w 4096) 0) _ _ = _
      rw [h]; rfl
    · obtain ⟨g, hg, hga⟩ := ih (Nat.div w 4096)
      refine ⟨g * (x * u), mul_mem hg (mul_mem hx hu), (hga.comp (hr.comp hua)).congr fun y => ?_⟩
      change cond (Nat.beq (Nat.div w 4096) 0) _ (evw k r n (Nat.div w 4096) _) = _
      rw [Bool.not_eq_true] at h
      rw [h]; rfl

end BrauerBound

/-!
# Soundness of the checks, part 3: the claim for one subgroup from the claims for larger ones
-/

namespace BrauerBound

open Subgroup

variable {G : Subgroup V}

variable (G) in
/-- Conjugation by `z` sends the centraliser of `h` into itself. -/
def Pres (h z : V) : Prop := ∀ x, Commute x h → Commute (z⁻¹ * x * z) h

theorem Pres.mul {h y z : V} (hy : Pres h y) (hz : Pres h z) : Pres h (y * z) := by
  intro x hx
  have := hz _ (hy x hx)
  simpa [mul_assoc] using this

theorem hOK_pres (hG : Base G) {f fy : ℕ → ℕ} {h y : V} (hh : h ∈ G) (hy : y ∈ G) (ha : Act f h)
    (hya : Act fy y) (c : hOK f fy = true) : Pres h y := by
  unfold hOK at c
  rw [cond_or] at c
  intro x hx
  rcases c with c | c
  · have e : y * h = h * y := (eq5_iff hG (G.mul_mem hy hh) (G.mul_mem hh hy) (hya.comp ha)
      (ha.comp hya)).mp c
    have h1 : Commute y h := e
    exact ((h1.inv_left).mul_left hx).mul_left h1
  · have e : y * h = h * (h * y) := (eq5_iff hG (G.mul_mem hy hh) (G.mul_mem hh (G.mul_mem hh hy))
      (hya.comp ha) (ha.comp (ha.comp hya))).mp c
    have h2 : Commute x (h * h) := hx.mul_right hx
    have e2 : h = y⁻¹ * (h * h) * y := by rw [mul_assoc, mul_assoc, ← e]; simp
    change y⁻¹ * x * y * h = h * (y⁻¹ * x * y)
    rw [e2]
    have h3 : x * (h * h) = h * h * x := h2
    calc y⁻¹ * x * y * (y⁻¹ * (h * h) * y) = y⁻¹ * (x * (h * h)) * y := by group
      _ = y⁻¹ * (h * h * x) * y := by rw [h3]
      _ = _ := by group

variable (G) in
/-- The outcome of adding one element to `K` (node `i`) inside a subgroup `H`. -/
def Out (GC : List (List ℕ)) (HC : List ℕ) (i : ℕ) (small : Bool) (H : Subgroup V) : Prop :=
  (∃ w ∈ H, w ^ 5 = 1 ∧ w ≠ 1) ∨
  ∃ j < i, ∃ z ∈ G, (∀ g ∈ Kn G (nth [] GC j), z * g * z⁻¹ ∈ H) ∧
    (nth 0 HC j = 0 ∨ (small = true ∧ nth 0 HC j = nth 0 HC i ∧ Pres (el G (nth 0 HC i) 0) z))

theorem np_step (hG : Base G) {UU : ℕ} (hU : UOK G UU) {gc : List ℕ} {nd : Node} {hc : ℕ}
    (hA : AOK G gc nd) (hhc : nd.small = true → Good G hc 0) (c : chkNP UU hc nd = true)
    {m : ℕ} (hm : m < nd.nn) :
    ∃ y ∈ G, Act (at' nd.NP m) y ∧ (∀ g ∈ Kn G gc, y * g * y⁻¹ ∈ Kn G gc) ∧
      (nd.small = true → Pres (el G hc 0) y) := by
  have c' := allB_iff.mp c m hm
  simp only [cond_and, allB_iff] at c'
  obtain ⟨c1, c2, c3⟩ := c'
  obtain ⟨y, hy, hya0⟩ := up_good hU (dig 28 268435455 nd.npu m)
  have hya := hya0.of_eq42 c1
  refine ⟨y, hy, hya, ?_, ?_⟩
  · intro g hg
    have hle : Kn G gc ≤ (Kn G gc).comap (MulAut.conj y).toMonoidHom := by
      refine (closure_le _).mpr ?_
      rintro _ ⟨c, hc, rfl⟩
      obtain ⟨a, ha, rfl⟩ := (mem_iff_nth 0).mp hc
      rw [hA.leng] at ha
      obtain ⟨k, hk, hka⟩ := hA.mem (dig 11 2047 nd.npk (Nat.add (Nat.mul m nd.ng) a))
      have := (eq5_iff hG (G.mul_mem hy (el_mem _ _)) (G.mul_mem (Kn_le _ hk) hy)
        (hya.comp (hA.gen a ha)) (hka.comp hya)).mp (c2 a ha)
      change y * el G (nth 0 gc a) 0 * y⁻¹ ∈ Kn G gc
      rw [this, mul_inv_cancel_right]; exact hk
    exact hle hg
  · intro hs
    rw [hs] at c3
    exact hOK_pres hG (el_mem _ _) hy (hhc hs).act hya c3

/-- One step: a coset representative outside `K` in a subgroup `H` containing `K`. -/
theorem step (hG : Base G) {UU : ℕ} (hU : UOK G UU) {GC : List (List ℕ)} {HC : List ℕ} {i : ℕ}
    {nd : Node} (ht : TopOK G nd.top) (hA : AOK G (nth [] GC i) nd)
    (hprev : ∀ j < i, ∀ c ∈ nth [] GC j, Good G c 0)
    (hhc : nd.small = true → Good G (nth 0 HC i) 0)
    (cv : chkCov nd = true) (cc : chkCos nd = true) (cn : chkNP UU (nth 0 HC i) nd = true)
    (cr : chkRep UU GC HC i nd = true)
    {H : Subgroup V} (hKH : Kn G (nth [] GC i) ≤ H) {q : ℕ} (hq : q < nd.nq)
    (htH : tg G nd q ∈ H) (htK : tg G nd q ∉ Kn G (nth [] GC i)) : Out G GC HC i nd.small H := by
  unfold chkCos at cc
  simp only [cond_and, allB_iff, Nat.ble_eq, Nat.beq_eq] at cc
  obtain ⟨cc1, cc2, _, cc4⟩ := cc
  unfold chkRep at cr
  simp only [cond_and, len_eq, Nat.beq_eq, allL_iff []] at cr
  obtain ⟨cr1, cr2⟩ := cr
  have tqa : ∀ {q : ℕ}, q < nd.nq → Act (tq nd q) (tg G nd q) := fun h => tq_act hG ht hA cv cc1 cc2 h
  have c := cc4 q hq
  unfold cosOK at c
  simp only [cond_and, force_eq, Nat.blt_eq] at c
  obtain ⟨c1, c2, c3⟩ := c
  set r := dig 36 68719476735 nd.cos q
  obtain ⟨y, hy, hya, hyK, hyP⟩ := np_step hG hU hA hhc cn c2
  obtain ⟨k2, hk2, hk2a⟩ := hA.mem (Nat.shiftRight r 25)
  obtain ⟨k0, hk0, hk0a⟩ := hA.mem (Nat.land (Nat.shiftRight r 14) 2047)
  have rr := cr2 _ (cr1 ▸ c1)
  rw [Nat.zero_add] at rr
  set l := nth [] nd.reps (Nat.land r 255)
  unfold repOK at rr
  rw [force_eq, cond_and] at rr
  obtain ⟨rq, rr⟩ := rr
  rw [Nat.blt_eq] at rq
  set q' := dig 16 65535 nd.rq (Nat.land r 255)
  have e : tg G nd q * (y * k2) = y * (k0 * tg G nd q') :=
    (eq5_iff hG (G.mul_mem (tg_mem _ _) (G.mul_mem hy (Kn_le _ hk2)))
      (G.mul_mem hy (G.mul_mem (Kn_le _ hk0) (tg_mem _ _)))
      ((tqa hq).comp (hya.comp hk2a)) (hya.comp (hk0a.comp (tqa rq)))).mp c3
  set t' := tg G nd q'
  have e' : y * t' * y⁻¹ = (y * k0⁻¹ * y⁻¹) * tg G nd q * (y * k2 * y⁻¹) := by
    calc y * t' * y⁻¹ = (y * k0⁻¹ * y⁻¹) * (y * (k0 * t')) * y⁻¹ := by group
      _ = _ := by rw [← e]; group
  -- the conjugate subgroup
  let H' : Subgroup V := H.comap (MulAut.conj y).toMonoidHom
  have hKH' : Kn G (nth [] GC i) ≤ H' := fun g hg => hKH (hyK g hg)
  have ht' : t' ∈ H' := by
    change y * t' * y⁻¹ ∈ H
    rw [e']
    exact H.mul_mem (H.mul_mem (hKH (hyK _ (inv_mem hk0))) htH) (hKH (hyK _ hk2))
  have hk : ∀ i', ∃ g ∈ H', Act (ek nd i') g := fun i' => by
    obtain ⟨g, hg, hga⟩ := hA.mem i'
    exact ⟨g, hKH' hg, hga⟩
  have hH' : ∀ {g}, g ∈ H' → g ∈ H' ∧ y * g * y⁻¹ ∈ H := fun hg => ⟨hg, hg⟩
  have hGG : ∀ i', ∃ g ∈ H' ⊓ G, Act (ek nd i') g := fun i' => by
    obtain ⟨g, hg, hga⟩ := hA.mem i'
    exact ⟨g, ⟨hKH' hg, Kn_le _ hg⟩, hga⟩
  have wd := fun w => evw_good (K := H' ⊓ G) hGG (x := t') ⟨ht', tg_mem _ _⟩ (tqa rq) 12 w
  rcases hkind : nth 0 l 0 with _ | _ | j
  · exfalso
    rw [hkind] at rr
    obtain ⟨k, hk, hka⟩ := hA.mem (nth 0 l 1)
    have h1 : t' = k := (eq5_iff hG (tg_mem _ _) (Kn_le _ hk) (tqa rq) hka).mp rr
    apply htK
    have : tg G nd q = y * (k0 * t' * k2⁻¹) * y⁻¹ := by
      calc tg G nd q = tg G nd q * (y * k2) * k2⁻¹ * y⁻¹ := by group
        _ = _ := by rw [e]; group
    rw [this, h1]
    exact hyK _ (mul_mem (mul_mem hk0 hk) (inv_mem hk2))
  · left
    rw [hkind] at rr
    replace rr : cond (eq5 (evw (ek nd) (tq nd q') 12 (nth 0 l 1)) (fun x => x)) false
        (eq5 (fun x => evw (ek nd) (tq nd q') 12 (nth 0 l 1) (evw (ek nd) (tq nd q') 12 (nth 0 l 1)
          (evw (ek nd) (tq nd q') 12 (nth 0 l 1) (evw (ek nd) (tq nd q') 12 (nth 0 l 1)
          (evw (ek nd) (tq nd q') 12 (nth 0 l 1) x))))) (fun x => x)) = true := rr
    rw [cond_not] at rr
    obtain ⟨r1, r2⟩ := rr
    obtain ⟨w, hw, hwa⟩ := wd (nth 0 l 1)
    have w5 : w * (w * (w * (w * w))) = 1 :=
      (eq5_iff hG (G.mul_mem hw.2 (G.mul_mem hw.2 (G.mul_mem hw.2 (G.mul_mem hw.2 hw.2)))) G.one_mem
        (hwa.comp (hwa.comp (hwa.comp (hwa.comp hwa)))) Act.id).mp r2
    have w1 : w ≠ 1 := by
      intro h
      rw [(eq5_iff hG hw.2 G.one_mem hwa Act.id).mpr h] at r1
      exact Bool.noConfusion r1
    refine ⟨y * w * y⁻¹, hw.1, ?_, ?_⟩
    · rw [conj_pow]
      have : w ^ 5 = 1 := by rw [← w5]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      rw [this]; group
    · intro h
      exact w1 (by simpa using h)
  · right
    rw [hkind] at rr
    replace rr : cond (Nat.blt j i)
        (cond (allL (nth [] GC j) (fun a c =>
            eq5 (fun x => evw (ek nd) (tq nd q') 12 (nth 0 l (Nat.succ (Nat.succ a))) (up UU (nth 0 l 1) x))
              (fun x => up UU (nth 0 l 1) (at' c 0 x))) 0)
          (cond nd.small (cond (Nat.beq (nth 0 HC j) 0) true
            (cond (Nat.beq (nth 0 HC j) (nth 0 HC i))
              (hOK (at' (nth 0 HC i) 0) (up UU (nth 0 l 1))) false))
            (Nat.beq (nth 0 HC j) 0)) false) false = true := rr
    rw [cond_and, cond_and, allL_iff 0, Nat.blt_eq] at rr
    obtain ⟨r1, r2, r3⟩ := rr
    obtain ⟨u, hu, hua⟩ := up_good hU (nth 0 l 1)
    refine ⟨j, r1, y * u, G.mul_mem hy hu, ?_, ?_⟩
    · have hle : Kn G (nth [] GC j) ≤ H'.comap (MulAut.conj u).toMonoidHom := by
        refine (closure_le _).mpr ?_
        rintro _ ⟨c, hc, rfl⟩
        have hgood := hprev j r1 c hc
        obtain ⟨a, ha, rfl⟩ := (mem_iff_nth 0).mp hc
        have h1 := r2 a ha
        rw [Nat.zero_add] at h1
        obtain ⟨w, hw, hwa⟩ := wd (nth 0 l (Nat.succ (Nat.succ a)))
        have h2 := (eq5_iff hG (G.mul_mem hw.2 hu) (G.mul_mem hu (el_mem _ _)) (hwa.comp hua)
          (hua.comp hgood.act)).mp h1
        change u * el G (nth 0 (nth [] GC j) a) 0 * u⁻¹ ∈ H'
        rw [← h2, mul_inv_cancel_right]; exact hw.1
      intro g hg
      have : y * (u * g * u⁻¹) * y⁻¹ ∈ H := hle hg
      have e3 : y * u * g * (y * u)⁻¹ = y * (u * g * u⁻¹) * y⁻¹ := by group
      rw [e3]; exact this
    · cases hs : nd.small with
      | false =>
        rw [hs] at r3
        exact Or.inl (Nat.eq_of_beq_eq_true r3)
      | true =>
        rw [hs] at r3
        change cond _ true _ = true at r3
        rw [cond_or, cond_and, Nat.beq_eq, Nat.beq_eq] at r3
        rcases r3 with r3 | ⟨r3, r4⟩
        · exact Or.inl r3
        · exact Or.inr ⟨rfl, r3, (hyP hs).mul (hOK_pres hG (el_mem _ _) hu (hhc hs).act hua r4)⟩

variable (G) in
/-- The claim for node `j`: every subgroup of `G` of order prime to 5 that contains it (and, for a
small node, meets the centraliser of its element in at least 23 elements) has at most 22 classes. -/
def Claim (GC : List (List ℕ)) (HC : List ℕ) (j : ℕ) : Prop :=
  (∀ c ∈ nth [] GC j, Good G c 0) ∧
  ∀ H ≤ G, ¬ 5 ∣ Nat.card H → Kn G (nth [] GC j) ≤ H →
    (nth 0 HC j = 0 ∨ 23 ≤ Nat.card (H ⊓ centralizer {el G (nth 0 HC j) 0} : Subgroup V)) →
    kc H ≤ 22

theorem claim_of_node (hG : Base G) {UU : ℕ} (hU : UOK G UU) {GC : List (List ℕ)} {HC : List ℕ}
    {i : ℕ} {nd : Node} (ht : TopOK G nd.top) (hc : chkNode UU GC HC i nd = true)
    (hprev : ∀ j < i, Claim G GC HC j)
    (hs : (nd.small = false ∧ nd.mg = nd.top.mg ∧ nth 0 HC i = 0) ∨
      (nd.small = true ∧ Good G (nth 0 HC i) 0 ∧ nth 0 HC i ≠ 0 ∧
        ∀ g ∈ G, Commute g (el G (nth 0 HC i) 0) → g ∈ X G nd.top.E nd.mg)) :
    Claim G GC HC i := by
  unfold chkNode at hc
  simp only [cond_and] at hc
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
  have hA := AOK.of_chk hG ht c1
  refine ⟨hA.codes, fun H hHG h5 hKH hcard => ?_⟩
  have hhc : nd.small = true → Good G (nth 0 HC i) 0 := by
    intro h
    rcases hs with ⟨h', _⟩ | ⟨_, h', _⟩
    · rw [h] at h'; exact Bool.noConfusion h'
    · exact h'
  have cc := c4
  unfold chkCos at cc
  simp only [cond_and, allB_iff, Nat.ble_eq, Nat.beq_eq] at cc
  obtain ⟨cc1, cc2, cc3, _⟩ := cc
  -- finish from an element of `H` outside `K` that lies in a covered coset
  have fin : ∀ g ∈ H, g ∉ Kn G (nth [] GC i) →
      (∃ q < nd.nq, ∃ k ∈ Kn G (nth [] GC i), g = tg G nd q * k) → kc H ≤ 22 := by
    rintro g hg hgK ⟨q, hq, k, hk, rfl⟩
    have h1 : tg G nd q ∈ H := by
      have := H.mul_mem hg (H.inv_mem (hKH hk)); rwa [mul_inv_cancel_right] at this
    have h2 : tg G nd q ∉ Kn G (nth [] GC i) := fun h => hgK (mul_mem h hk)
    rcases step hG hU ht hA (fun j hj => (hprev j hj).1) hhc c3 c4 c5 c6 hKH hq h1 h2 with
      ⟨w, hw, hw5, hw1⟩ | ⟨j, hj, z, hz, hzK, hzs⟩
    · have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
      exact absurd ((orderOf_eq_prime hw5 hw1 ▸ (H.orderOf_dvd_natCard hw) :)) h5
    · let H1 : Subgroup V := H.map (MulAut.conj z⁻¹).toMonoidHom
      have hH1 : ∀ x, z * x * z⁻¹ ∈ H → x ∈ H1 := fun x hx =>
        ⟨z * x * z⁻¹, hx, by simp [mul_assoc]⟩
      rw [← kc_map H z⁻¹]
      have hcardH1 : Nat.card H1 = Nat.card H :=
        (Nat.card_congr ((MulAut.conj z⁻¹).subgroupMap H).toEquiv).symm
      refine (hprev j hj).2 H1 ?_ ?_ (fun x hx => hH1 x (hzK x hx)) ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact G.mul_mem (G.mul_mem (G.inv_mem hz) (hHG hx)) (G.inv_mem (G.inv_mem hz))
      · rw [hcardH1]; exact h5
      · rcases hzs with h | ⟨hsm, hHC, hP⟩
        · exact Or.inl h
        · right
          rw [hHC]
          have h23 : 23 ≤ Nat.card (H ⊓ centralizer {el G (nth 0 HC i) 0} : Subgroup V) := by
            rcases hcard with h | h
            · rcases hs with ⟨h', _⟩ | ⟨_, _, h', _⟩
              · rw [hsm] at h'; exact Bool.noConfusion h'
              · exact absurd h h'
            · exact h
          refine h23.trans ?_
          refine Nat.card_le_card_of_injective
            (fun x : (H ⊓ centralizer {el G (nth 0 HC i) 0} : Subgroup V) =>
              (⟨z⁻¹ * x * z, hH1 _ (by simpa [mul_assoc] using x.2.1), ?_⟩ :
                (H1 ⊓ centralizer {el G (nth 0 HC i) 0} : Subgroup V))) ?_
          · refine mem_centralizer_singleton_iff.mpr ?_
            have hx : Commute (x : V) (el G (nth 0 HC i) 0) :=
              (mem_centralizer_singleton_iff.mp x.2.2)
            exact (hP _ hx)
          · intro x x' hxx
            have := congrArg Subtype.val hxx
            ext1
            simpa using this
  rcases hs with ⟨hs1, hs2, _⟩ | ⟨hs1, hs2, hs3, hs4⟩
  · by_cases hle : H ≤ Kn G (nth [] GC i)
    · rw [le_antisymm hle hKH]; exact cls_large hG hA hs1 c2
    · obtain ⟨g, hg, hgK⟩ := IsConcreteLE.not_le_iff_exists.mp hle
      rw [hs1] at cc3
      exact fin g hg hgK (cover_large hG ht hA c3 cc1 (Nat.eq_of_beq_eq_true cc3) hs2 g (hHG hg))
  · have h23 : 23 ≤ Nat.card (H ⊓ centralizer {el G (nth 0 HC i) 0} : Subgroup V) := by
      rcases hcard with h | h
      · exact absurd h hs3
      · exact h
    by_cases hle : H ⊓ centralizer {el G (nth 0 HC i) 0} ≤ Kn G (nth [] GC i)
    · have h1 := Subgroup.card_le_of_le hle
      have h2 := cls_small hA hs1 c2
      omega
    · obtain ⟨g, hg, hgK⟩ := IsConcreteLE.not_le_iff_exists.mp hle
      rw [hs1] at cc3
      refine fin g hg.1 hgK (cover_small hG ht hA c3 cc1 (Nat.eq_of_beq_eq_true cc3) g
        (hs4 g (hHG hg.1) ?_))
      exact mem_centralizer_singleton_iff.mp hg.2

end BrauerBound

/-!
# Soundness of the checks, part 4: centralisers, Sylow subgroups, and how to use the claims
-/

namespace BrauerBound

open Subgroup

variable {G : Subgroup V}

/-- What `chkH` gives: the centraliser of `h` lies in `K`, and `h` is not conjugate to `h * h`. -/
theorem centr_of_chkH (hG : Base G) {UU : ℕ} (hU : UOK G UU) {gc : List ℕ} {nd : Node} {h hu : ℕ}
    {o3 : Bool} {mgf : List ℕ} (ht : TopOK G nd.top) (hA : AOK G gc nd) (cv : chkCov nd = true)
    (hq : nd.nq = nd.nT1 * nd.nT2) (hT : nd.nT1 = nd.top.nT1) (hmg : nd.mg = nd.top.mg)
    (c : chkH UU h hu o3 mgf nd = true) :
    Good G h 0 ∧ (∀ g ∈ G, Commute g (el G h 0) → g ∈ Kn G gc) ∧ Kn G gc ≤ X G nd.top.E mgf ∧
      (o3 = true → el G h 0 ≠ 1 → ∀ g ∈ G, g * el G h 0 ≠ el G h 0 * (el G h 0 * g)) := by
  unfold chkH at c
  simp only [cond_and, cond_or, cond_not, allB_iff, allL_iff 0, Nat.beq_eq, len_eq] at c
  obtain ⟨c1, c2, c3, c4⟩ := c
  obtain ⟨h', hh', hha'⟩ := up_good hU hu
  have hgood : Good G h 0 := ⟨h', hh', hha'.of_eq42 c1⟩
  have ha := hgood.act
  set x := el G h 0 with hx
  have hxG : x ∈ G := el_mem _ _
  -- the generators of `K`
  have hgen : ∀ a < nd.ng, Commute (el G (nth 0 gc a) 0) x ∧
      el G (nth 0 gc a) 0 = el G nd.top.E (nth 0 mgf a) := by
    intro a hlt
    obtain ⟨d1, d2⟩ := c2 a (c3 ▸ hlt)
    rw [Nat.zero_add] at d1
    have h1 := hA.gen a hlt
    have h2 : Act (at' nd.top.E (nth 0 mgf a)) (el G (nth 0 gc a) 0) := by
      rw [d1]; exact h1
    exact ⟨(eq5_iff hG (G.mul_mem (el_mem _ _) hxG) (G.mul_mem hxG (el_mem _ _)) (h2.comp ha)
      (ha.comp h2)).mp d2, (el_eq (el_mem _ _) h2).symm⟩
  have hcomm : ∀ k ∈ Kn G gc, Commute k x := by
    intro k hk
    have hle : Kn G gc ≤ centralizer {x} := by
      refine (closure_le _).mpr ?_
      rintro _ ⟨c, hc, rfl⟩
      obtain ⟨a, ha, rfl⟩ := (mem_iff_nth 0).mp hc
      exact mem_centralizer_singleton_iff.mpr (hgen a (hA.leng ▸ ha)).1
    exact mem_centralizer_singleton_iff.mp (hle hk)
  have tqa : ∀ {q : ℕ}, q < nd.nq → Act (tq nd q) (tg G nd q) := fun h =>
    tq_act hG ht hA cv hq hT.le h
  refine ⟨hgood, ?_, ?_, ?_⟩
  · intro g hg hgx
    obtain ⟨q, hq', k, hk, rfl⟩ := cover_large hG ht hA cv hq hT hmg g hg
    have e : tg G nd q * x = x * tg G nd q := by
      have h1 : tg G nd q * k * x = x * (tg G nd q * k) := hgx
      have h2 : k * x = x * k := hcomm k hk
      rw [mul_assoc, h2, ← mul_assoc, ← mul_assoc] at h1
      exact mul_right_cancel h1
    rcases c4 q hq' with h0 | ⟨h0, _⟩
    · rw [h0, tg_zero hG ht hA cv, one_mul]; exact hk
    · rw [(eq5_iff hG (G.mul_mem (tg_mem _ _) hxG) (G.mul_mem hxG (tg_mem _ _)) ((tqa hq').comp ha)
        (ha.comp (tqa hq'))).mpr e] at h0
      exact Bool.noConfusion h0
  · refine (closure_le _).mpr ?_
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (mem_iff_nth 0).mp hc
    rw [hA.leng] at ha
    exact subset_closure ⟨_, (mem_iff_nth 0).mpr ⟨a, c3.symm ▸ ha, rfl⟩, (hgen a ha).2⟩
  · intro ho hne g hg hgx
    obtain ⟨q, hq', k, hk, rfl⟩ := cover_large hG ht hA cv hq hT hmg g hg
    have e : tg G nd q * x = x * (x * tg G nd q) := by
      have h2 : k * x = x * k := hcomm k hk
      rw [mul_assoc, h2, ← mul_assoc, ← mul_assoc, ← mul_assoc] at hgx
      rw [mul_right_cancel hgx, mul_assoc]
    rcases c4 q hq' with h0 | ⟨_, h0⟩
    · rw [h0, tg_zero hG ht hA cv] at e
      exact hne (by simpa using e)
    · rw [ho] at h0
      replace h0 := (cond_not.mp h0).1
      rw [(eq5_iff hG (G.mul_mem (tg_mem _ _) hxG) (G.mul_mem hxG (G.mul_mem hxG (tg_mem _ _)))
        ((tqa hq').comp ha) (ha.comp (ha.comp (tqa hq')))).mpr e] at h0
      exact Bool.noConfusion h0

/-- the listed elements are pairwise different -/
def chkDis (nd : Node) : Bool :=
  allB (fun m => allB (fun k => cond (eq5 (ek nd m) (ek nd k)) false true) m) nd.n

theorem card_le_n {gc : List ℕ} {nd : Node} (hA : AOK G gc nd) : Nat.card (Kn G gc) ≤ nd.n := by
  choose e he hea using hA.mem
  have hf : Function.Surjective (fun k : Fin nd.n => (⟨e k, he k⟩ : Kn G gc)) := by
    rintro ⟨x, hx⟩
    obtain ⟨k, hk, hka⟩ := hA.all x hx
    exact ⟨⟨k, hk⟩, Subtype.ext ((hea k).unique hka)⟩
  simpa using Nat.card_le_card_of_surjective _ hf

theorem card_eq_n (hG : Base G) {gc : List ℕ} {nd : Node} (hA : AOK G gc nd)
    (c : chkDis nd = true) : Nat.card (Kn G gc) = nd.n := by
  refine le_antisymm (card_le_n hA) ?_
  choose e he hea using hA.mem
  have key : ∀ m < nd.n, ∀ k < m, e m ≠ e k := by
    intro m hm k hk h
    have := (cond_not.mp (allB_iff.mp (allB_iff.mp c m hm) k hk)).1
    rw [(eq5_iff hG (Kn_le _ (he m)) (Kn_le _ (he k)) (hea m) (hea k)).mpr h] at this
    exact Bool.noConfusion this
  have hf : Function.Injective (fun k : Fin nd.n => (⟨e k, he k⟩ : Kn G gc)) := by
    intro m k h
    have h' : e m = e k := congrArg Subtype.val h
    rcases lt_trichotomy (m : ℕ) k with h1 | h1 | h1
    · exact absurd h'.symm (key k k.2 m h1)
    · exact Fin.ext h1
    · exact absurd h' (key m m.2 k h1)
  simpa using Nat.card_le_card_of_injective _ hf

theorem card_G_le (hG : Base G) {gc : List ℕ} {nd : Node} (ht : TopOK G nd.top) (hA : AOK G gc nd)
    (cv : chkCov nd = true) (hq : nd.nq = nd.nT1 * nd.nT2) (hT : nd.nT1 = nd.top.nT1)
    (hmg : nd.mg = nd.top.mg) : Nat.card G ≤ nd.nq * nd.n := by
  have hf : Function.Surjective (fun x : Fin nd.nq × Kn G gc =>
      (⟨tg G nd x.1 * x.2, G.mul_mem (tg_mem _ _) (Kn_le _ x.2.2)⟩ : G)) := by
    rintro ⟨g, hg⟩
    obtain ⟨q, hq', k, hk, rfl⟩ := cover_large hG ht hA cv hq hT hmg g hg
    exact ⟨(⟨q, hq'⟩, ⟨k, hk⟩), rfl⟩
  have := Nat.card_le_card_of_surjective _ hf
  rw [Nat.card_prod, Nat.card_fin] at this
  exact this.trans (Nat.mul_le_mul_left _ (card_le_n hA))

/-- Every element of order `p` of `G` is conjugate into a Sylow subgroup `P`. -/
theorem conj_into_sylow {p : ℕ} [Fact p.Prime] {P : Subgroup V} (hPG : P ≤ G) {n : ℕ}
    (hcard : Nat.card P = p ^ n) (hn : ¬ p ^ (n + 1) ∣ Nat.card G) {y : V} (hy : y ∈ G)
    (hyp : y ^ p = 1) : ∃ g ∈ G, g * y * g⁻¹ ∈ P := by
  have hc : Nat.card (P.subgroupOf G) = p ^ n := by
    rw [← hcard]; exact Nat.card_congr (subgroupOfEquivOfLe hPG).toEquiv
  have hi : ¬ p ∣ (P.subgroupOf G).index := by
    intro h
    apply hn
    rw [← (P.subgroupOf G).card_mul_index, hc, pow_succ]
    exact Nat.mul_dvd_mul_left _ h
  let S : Sylow p G := (IsPGroup.of_card hc).toSylow hi
  let y' : G := ⟨y, hy⟩
  have hy' : IsPGroup p (zpowers y') := by
    have h1 : orderOf y' ∣ p ^ 1 := by
      rw [pow_one]; exact orderOf_dvd_of_pow_eq_one (Subtype.ext hyp)
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Fact.out).mp h1
    exact IsPGroup.of_card (n := k) (by rw [Nat.card_zpowers, hk])
  obtain ⟨Q, hQ⟩ := hy'.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Q S
  refine ⟨g, g.2, ?_⟩
  have h1 : MulAut.conj g • y' ∈ (g • Q : Sylow p G) :=
    Subgroup.smul_mem_pointwise_smul _ _ _ (hQ (mem_zpowers y'))
  rw [hg] at h1
  exact h1

/-- some entry satisfies `f` -/
def anyL (l : List ℕ) (f : ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a _ ih => cond (f a) true ih) l

theorem anyL_iff {l : List ℕ} {f : ℕ → Bool} : anyL l f = true ↔ ∃ a ∈ l, f a = true := by
  induction l with
  | nil => simp [anyL]
  | cons a l ih =>
    change cond (f a) true (anyL l f) = true ↔ _
    rw [cond_or, ih]; simp

/-- every element `y ≠ 1` with `y ^ p = 1` of `K` satisfies `y u = u h` or `y y u = u h` for some
`h` in the list, with a given `u` -/
def chkSyl (UU p cu : ℕ) (hs : List ℕ) (nd : Node) : Bool :=
  allB (fun m => cond (eq5 (ek nd m) (fun x => x)) true
    (cond (eq5 (fun x => (ek nd m)^[p] x) (fun x => x))
      (anyL hs fun h => cond (eq5 (fun x => ek nd m (up UU (dig 28 268435455 cu m) x))
          (fun x => up UU (dig 28 268435455 cu m) (at' h 0 x))) true
        (eq5 (fun x => ek nd m (ek nd m (up UU (dig 28 268435455 cu m) x)))
          (fun x => up UU (dig 28 268435455 cu m) (at' h 0 x)))) true)) nd.n

theorem Act.iterate {f : ℕ → ℕ} {g : V} (h : Act f g) (n : ℕ) : Act (f^[n]) (g ^ n) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    rw [pow_succ']
    exact (Act.comp h ih).congr fun x => Function.iterate_succ_apply' f n _

theorem syl_of_chk (hG : Base G) {UU : ℕ} (hU : UOK G UU) {gc : List ℕ} {nd : Node}
    (hA : AOK G gc nd) {p cu : ℕ} {hs : List ℕ} (hgood : ∀ h ∈ hs, Good G h 0)
    (c : chkSyl UU p cu hs nd = true) {y : V} (hy : y ∈ Kn G gc) (h1 : y ≠ 1) (hp : y ^ p = 1) :
    ∃ h ∈ hs, ∃ u ∈ G, y * u = u * el G h 0 ∨ y * (y * u) = u * el G h 0 := by
  obtain ⟨m, hm, hma⟩ := hA.all y hy
  have hyG := Kn_le _ hy
  have c' := allB_iff.mp c m hm
  rw [cond_or] at c'
  rcases c' with c' | c'
  · exact absurd ((eq5_iff hG hyG G.one_mem hma Act.id).mp c') h1
  rw [(eq5_iff hG (G.pow_mem hyG p) G.one_mem (hma.iterate p) Act.id).mpr hp] at c'
  replace c' : anyL hs _ = true := c'
  rw [anyL_iff] at c'
  obtain ⟨h, hh, c'⟩ := c'
  obtain ⟨u, hu, hua⟩ := up_good hU (dig 28 268435455 cu m)
  have ha := (hgood h hh).act
  refine ⟨h, hh, u, hu, ?_⟩
  rw [cond_or] at c'
  rcases c' with c' | c'
  · exact Or.inl ((eq5_iff hG (G.mul_mem hyG hu) (G.mul_mem hu (el_mem _ _)) (hma.comp hua)
      (hua.comp ha)).mp c')
  · exact Or.inr ((eq5_iff hG (G.mul_mem hyG (G.mul_mem hyG hu)) (G.mul_mem hu (el_mem _ _))
      (hma.comp (hma.comp hua)) (hua.comp ha)).mp c')

/-- A group with at least 23 classes has an element `x ≠ 1` commuting with at least 23 elements. -/
theorem exists_big_centralizer {H : Subgroup V} (h : 23 ≤ kc H) :
    ∃ x ∈ H, x ≠ 1 ∧ 23 ≤ Nat.card (H ⊓ centralizer {x} : Subgroup V) := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 := card_comm_eq_card_conjClasses_mul_card H
  let _ : Fintype H := Fintype.ofFinite H
  have h2 : Nat.card {p : H × H // Commute p.1 p.2} =
      ∑ x : H, Nat.card {y : H // Commute x y} := by
    rw [← Nat.card_sigma]
    exact Nat.card_congr
      { toFun := fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
        invFun := fun p => ⟨(p.1, p.2.1), p.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have h3 : ∀ x : H, x ∈ Finset.univ.erase (1 : H) → Nat.card {y : H // Commute x y} ≤ 22 := by
    intro x hx
    have hx1 : (x : V) ≠ 1 := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
    refine le_trans ?_ (Nat.le_of_lt_succ (hcon x x.2 hx1))
    refine Nat.card_le_card_of_injective (fun y : {y : H // Commute x y} =>
      (⟨(y : H), (y : H).2, mem_centralizer_singleton_iff.mpr ?_⟩ :
        (H ⊓ centralizer {(x : V)} : Subgroup V))) ?_
    · exact (congrArg Subtype.val y.2.symm.eq :)
    · intro y y' hy
      exact Subtype.ext (Subtype.ext (congrArg (fun t : (H ⊓ centralizer {(x : V)} : Subgroup V) => (t : V)) hy))
  have h4 : Nat.card {y : H // Commute 1 y} ≤ Nat.card H :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  have h5 := Finset.sum_le_card_nsmul _ _ _ h3
  rw [h2, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : H))] at h1
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← Nat.card_eq_fintype_card,
    smul_eq_mul] at h5
  have h6 : 23 * Nat.card H ≤ Nat.card (ConjClasses H) * Nat.card H := Nat.mul_le_mul_right _ h
  have h7 : 0 < Nat.card H := Nat.card_pos
  omega

/-- The same with an element of prime order. -/
theorem exists_prime_centralizer {H : Subgroup V} (h : 23 ≤ kc H) :
    ∃ x ∈ H, (orderOf x).Prime ∧ 23 ≤ Nat.card (H ⊓ centralizer {x} : Subgroup V) := by
  obtain ⟨x, hx, hx1, hc⟩ := exists_big_centralizer h
  obtain ⟨l, hl, hd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hx1)
  have ho : orderOf (x ^ (orderOf x / l)) = l := orderOf_pow_orderOf_div (orderOf_pos x).ne' hd
  refine ⟨x ^ (orderOf x / l), H.pow_mem hx _, ho.symm ▸ hl, hc.trans (Subgroup.card_le_of_le ?_)⟩
  refine inf_le_inf_left _ fun y hy => mem_centralizer_singleton_iff.mpr ?_
  have hy' : Commute y x := mem_centralizer_singleton_iff.mp hy
  exact hy'.pow_right _

/-- Using the claim for a subgroup generated by one element. -/
theorem use_claim {GC : List (List ℕ)} {HC : List ℕ} {j c : ℕ} (hcl : Claim G GC HC j)
    (h1 : nth [] GC j = [c]) (h2 : nth 0 HC j = c) {H : Subgroup V} (hH : H ≤ G)
    (h5 : ¬ 5 ∣ Nat.card H) {y z : V} (hz : z ∈ G) (hy : y ∈ H) (hyz : y = z * el G c 0 * z⁻¹)
    (h23 : 23 ≤ Nat.card (H ⊓ centralizer {y} : Subgroup V)) : kc H ≤ 22 := by
  let H1 : Subgroup V := H.map (MulAut.conj z⁻¹).toMonoidHom
  have hH1 : ∀ x, z * x * z⁻¹ ∈ H → x ∈ H1 := fun x hx => ⟨z * x * z⁻¹, hx, by simp [mul_assoc]⟩
  rw [← kc_map H z⁻¹]
  have hcardH1 : Nat.card H1 = Nat.card H :=
    (Nat.card_congr ((MulAut.conj z⁻¹).subgroupMap H).toEquiv).symm
  refine hcl.2 H1 ?_ (hcardH1.symm ▸ h5) ?_ (Or.inr (h23.trans ?_))
  · rintro _ ⟨x, hx, rfl⟩
    exact G.mul_mem (G.mul_mem (G.inv_mem hz) (hH hx)) (G.inv_mem (G.inv_mem hz))
  · rw [h1]
    refine (closure_le _).mpr ?_
    rintro _ ⟨c', hc', rfl⟩
    rw [List.mem_singleton.mp hc']
    exact hH1 _ (hyz ▸ hy)
  · rw [h2]
    refine Nat.card_le_card_of_injective
      (fun x : (H ⊓ centralizer {y} : Subgroup V) =>
        (⟨z⁻¹ * x * z, hH1 _ (by simpa [mul_assoc] using x.2.1), ?_⟩ :
          (H1 ⊓ centralizer {el G c 0} : Subgroup V))) ?_
    · refine mem_centralizer_singleton_iff.mpr ?_
      have hx0 : (x : V) * y = y * x := mem_centralizer_singleton_iff.mp x.2.2
      have hx : (x : V) * (z * el G c 0 * z⁻¹) = z * el G c 0 * z⁻¹ * x := hyz ▸ hx0
      calc z⁻¹ * (x : V) * z * el G c 0 = z⁻¹ * (x * (z * el G c 0 * z⁻¹)) * z := by group
        _ = z⁻¹ * (z * el G c 0 * z⁻¹ * x) * z := by rw [hx]
        _ = _ := by group
    · intro x x' hxx
      have := congrArg Subtype.val hxx
      ext1
      simpa using this

theorem ext_claims {C : ℕ → Prop} {i : ℕ} (h : ∀ j < i, C j) (h' : C i) : ∀ j < i + 1, C j := by
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h1 | h1
  · exact h j h1
  · exact h1 ▸ h'

end BrauerBound
