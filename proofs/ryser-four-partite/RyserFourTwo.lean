module

public import Mathlib

@[expose] public section

/-!
# Every 4-partite 4-uniform hypergraph with matching number 2 has a vertex cover of at most 6 vertices

This file follows the argument of P. White, "Tuza's Ryser-conjecture claim for four-partite
hypergraphs with matching number two" (arXiv:2609.14281v1). The projection lemma (Lemma 2.2 there)
together with Kőnig's theorem also gives the intersecting case (Gyárfás, Tuza), so nothing is
assumed. The three cases of Step 5 are handled by one counting argument.

An edge is a choice of one vertex in each of the four classes. In the general lemmas the edges form
an arbitrary type `ε` with four coordinate maps `a b c d`.
-/

set_option autoImplicit false

namespace RyserFourTwo

open Finset

/-- Kőnig's theorem for the pairs `(p e, q e)`, `e ∈ G`: a cover of size at most `n`, or `n + 1`
edges with different `p`-values and different `q`-values. Proved from Hall's theorem. -/
theorem konig {ε X Y : Type*} (G : Finset ε) (p : ε → X) (q : ε → Y) (n : ℕ) :
    (∃ (S : Finset X) (T : Finset Y), S.card + T.card ≤ n ∧ ∀ e ∈ G, p e ∈ S ∨ q e ∈ T) ∨
    (∃ M ⊆ G, M.card = n + 1 ∧ Set.InjOn p (M : Set ε) ∧ Set.InjOn q (M : Set ε)) := by
  classical
  by_cases hC : ∃ (S : Finset X) (T : Finset Y),
      S.card + T.card ≤ n ∧ ∀ e ∈ G, p e ∈ S ∨ q e ∈ T
  · exact Or.inl hC
  right
  push Not at hC
  let A : Finset X := G.image p
  let N : X → Finset Y := fun x => (G.filter (fun e => p e = x)).image q
  have key : ∀ S ⊆ A, n + 1 ≤ (A \ S).card + (S.biUnion N).card := by
    intro S _
    by_contra hlt
    obtain ⟨e, he, h1, h2⟩ := hC (A \ S) (S.biUnion N) (by omega)
    have hpA : p e ∈ A := mem_image_of_mem p he
    have hpS : p e ∈ S := by
      by_contra hn
      exact h1 (mem_sdiff.2 ⟨hpA, hn⟩)
    exact h2 (mem_biUnion.2 ⟨p e, hpS, mem_image.2 ⟨e, mem_filter.2 ⟨he, rfl⟩, rfl⟩⟩)
  have hA : n + 1 ≤ A.card := by simpa using key ∅ (empty_subset _)
  let t : A → Finset (Y ⊕ Fin (A.card - (n + 1))) := fun x => (N x).disjSum univ
  obtain ⟨f, finj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 (by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
    · simp
    have hsub : ((s.map (Function.Embedding.subtype _)).biUnion N).disjSum univ ⊆ s.biUnion t := by
      intro z hz
      rcases mem_disjSum.1 hz with ⟨y, hy, rfl⟩ | ⟨i, _, rfl⟩
      · obtain ⟨x, hx, hyx⟩ := mem_biUnion.1 hy
        obtain ⟨x', hx', rfl⟩ := mem_map.1 hx
        exact mem_biUnion.2 ⟨x', hx', inl_mem_disjSum.2 hyx⟩
      · exact mem_biUnion.2 ⟨x0, hx0, inr_mem_disjSum.2 (mem_univ _)⟩
    have hS : s.map (Function.Embedding.subtype _) ⊆ A := by
      intro x hx
      obtain ⟨x', _, rfl⟩ := mem_map.1 hx
      exact x'.2
    have h1 := card_le_card hsub
    have h2 := key _ hS
    rw [card_sdiff_of_subset hS, card_map] at h2
    have h3 := card_le_card hS
    rw [card_map] at h3
    rw [card_disjSum, card_univ, Fintype.card_fin] at h1
    omega)
  let B : Finset A := univ.filter (fun x => (f x).isLeft)
  have hB : n + 1 ≤ B.card := by
    have h1 : (univ.filter (fun x : A => ¬ (f x).isLeft)).card ≤ A.card - (n + 1) := by
      have hs : (univ.filter (fun x : A => ¬ (f x).isLeft)).image f ⊆
          (univ : Finset (Fin (A.card - (n + 1)))).map Function.Embedding.inr := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
        have hx' := (mem_filter.1 hx).2
        rcases h : f x with y | i
        · simp [h] at hx'
        · exact mem_map.2 ⟨i, mem_univ _, rfl⟩
      have := card_le_card hs
      rwa [card_image_of_injective _ finj, card_map, card_univ, Fintype.card_fin] at this
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset A)) (fun x => (f x).isLeft)
    have h3 : (univ : Finset A).card = A.card := by simp
    have h4 : B.card = (univ.filter (fun x : A => (f x).isLeft)).card := rfl
    omega
  have hg : ∀ x ∈ B, ∃ e ∈ G, p e = x ∧ f x = Sum.inl (q e) := by
    intro x hx
    have hl := (mem_filter.1 hx).2
    have hfx := hf x
    rcases h : f x with y | i
    · rw [h] at hfx
      obtain ⟨e, he, rfl⟩ := mem_image.1 (inl_mem_disjSum.1 hfx)
      exact ⟨e, (mem_filter.1 he).1, (mem_filter.1 he).2, rfl⟩
    · simp [h] at hl
  have : Nonempty ε := let ⟨e, _⟩ := hC ∅ ∅ (by simp); ⟨e⟩
  choose! g hg1 hg2 hg3 using hg
  obtain ⟨B', hB', hcard⟩ := exists_subset_card_eq hB
  refine ⟨B'.image g, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨x, hx, rfl⟩ := mem_image.1 he
    exact hg1 x (hB' hx)
  · rw [card_image_of_injOn, hcard]
    intro x hx y hy hxy
    apply Subtype.ext
    rw [← hg2 x (hB' hx), ← hg2 y (hB' hy), hxy]
  · intro e he e' he' h
    obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_coe.1 he)
    obtain ⟨y, hy, rfl⟩ := mem_image.1 (mem_coe.1 he')
    rw [hg2 x (hB' hx), hg2 y (hB' hy)] at h
    rw [Subtype.ext h]
  · intro e he e' he' h
    obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_coe.1 he)
    obtain ⟨y, hy, rfl⟩ := mem_image.1 (mem_coe.1 he')
    have : f x = f y := by rw [hg3 x (hB' hx), hg3 y (hB' hy), h]
    rw [finj this]

/-- Pairs that pairwise agree in a coordinate all agree in one fixed coordinate. -/
theorem star {ε C D : Type*} [Nonempty ε] (P : ε → Prop) (c : ε → C) (d : ε → D)
    (h : ∀ e f, P e → P f → c e = c f ∨ d e = d f) :
    (∃ x, ∀ e, P e → c e = x) ∨ (∃ y, ∀ e, P e → d e = y) := by
  by_cases hne : ∃ e, P e
  · obtain ⟨e0, h0⟩ := hne
    by_cases hx : ∀ e, P e → c e = c e0
    · exact Or.inl ⟨_, hx⟩
    · push Not at hx
      obtain ⟨q, hq, hqc⟩ := hx
      have hqd : d q = d e0 := (h q e0 hq h0).resolve_left hqc
      refine Or.inr ⟨d e0, fun r hr => ?_⟩
      by_contra hrd
      have h1 : c r = c e0 := (h r e0 hr h0).resolve_right hrd
      rcases h r q hr hq with h2 | h2
      · exact hqc (h2 ▸ h1)
      · exact hrd (h2.trans hqd)
  · push Not at hne
    exact Or.inl ⟨c (Classical.arbitrary ε), fun e he => absurd he (hne e)⟩

section
variable {ε A B C D : Type*} (a : ε → A) (b : ε → B) (c : ε → C) (d : ε → D)

/-- Two edges meet when they agree in some class. -/
def Meet (e f : ε) : Prop := a e = a f ∨ b e = b f ∨ c e = c f ∨ d e = d f

/-- `F` has a cover by at most `k` vertices, given class by class. -/
def Cov (F : Finset ε) (k : ℕ) : Prop :=
  ∃ (SA : Finset A) (SB : Finset B) (SC : Finset C) (SD : Finset D),
    SA.card + SB.card + SC.card + SD.card ≤ k ∧
    ∀ e ∈ F, a e ∈ SA ∨ b e ∈ SB ∨ c e ∈ SC ∨ d e ∈ SD

variable {a b c d}

/-- Two edges that avoid `x` in the third class, each meeting the four edges `m i`, cannot differ in
both of the last two classes. -/
theorem avoid_pair {m : Fin 4 → ε} (ha : Function.Injective (a ∘ m))
    (hb : Function.Injective (b ∘ m)) {e f : ε}
    (he : ∀ i, a e = a (m i) ∨ b e = b (m i) ∨ d e = d (m i))
    (hf : ∀ i, a f = a (m i) ∨ b f = b (m i) ∨ d f = d (m i))
    (hd : d e ≠ d f) : a e ≠ a f ∧ b e ≠ b f := by
  have ha' : ∀ i j, i ≠ j → a (m i) ≠ a (m j) := fun i j hij h => hij (ha h)
  have hb' : ∀ i j, i ≠ j → b (m i) ≠ b (m j) := fun i j hij h => hij (hb h)
  have a01 := ha' 0 1 (by decide)
  have a02 := ha' 0 2 (by decide)
  have a03 := ha' 0 3 (by decide)
  have a12 := ha' 1 2 (by decide)
  have a13 := ha' 1 3 (by decide)
  have a23 := ha' 2 3 (by decide)
  have b01 := hb' 0 1 (by decide)
  have b02 := hb' 0 2 (by decide)
  have b03 := hb' 0 3 (by decide)
  have b12 := hb' 1 2 (by decide)
  have b13 := hb' 1 3 (by decide)
  have b23 := hb' 2 3 (by decide)
  have e0 := he 0
  have e1 := he 1
  have e2 := he 2
  have e3 := he 3
  have f0 := hf 0
  have f1 := hf 1
  have f2 := hf 2
  have f3 := hf 3
  clear he hf ha hb ha' hb'
  constructor <;> intro h <;> grind

/-- White, Lemma 2.2, when the four given edges share the vertex `x` of the third class. -/
theorem projection_star {F : Finset ε} (hI : ∀ e ∈ F, ∀ f ∈ F, Meet a b c d e f)
    {m : Fin 4 → ε} (hm : ∀ i, m i ∈ F) (ha : Function.Injective (a ∘ m))
    (hb : Function.Injective (b ∘ m)) {x : C} (hx : ∀ i, c (m i) = x) :
    ∃ (SC : Finset C) (SD : Finset D), SC.card + SD.card ≤ 2 ∧
      ∀ e ∈ F, c e ∈ SC ∨ d e ∈ SD := by
  classical
  have : Nonempty ε := ⟨m 0⟩
  have hav : ∀ e, (e ∈ F ∧ c e ≠ x) → ∀ i, a e = a (m i) ∨ b e = b (m i) ∨ d e = d (m i) := by
    rintro e ⟨he, hc⟩ i
    rcases hI e he (m i) (hm i) with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact absurd (h.trans (hx i)) hc
    · exact Or.inr (Or.inr h)
  rcases star (fun e => e ∈ F ∧ c e ≠ x) c d (by
    intro e f he hf
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := avoid_pair ha hb (hav e he) (hav f hf) hcon.2
    rcases hI e he.1 f hf.1 with h | h | h | h
    · exact h1 h
    · exact h2 h
    · exact hcon.1 h
    · exact hcon.2 h) with ⟨z, hz⟩ | ⟨z, hz⟩
  · refine ⟨{x, z}, ∅, by simpa using card_le_two, fun e he => Or.inl ?_⟩
    by_cases h : c e = x
    · simp [h]
    · simp [hz e ⟨he, h⟩]
  · refine ⟨{x}, {z}, by simp, fun e he => ?_⟩
    by_cases h : c e = x
    · simp [h]
    · simp [hz e ⟨he, h⟩]

/-- White, Lemma 2.2: an intersecting family with four edges that are pairwise different in the
first class and in the second class has a cover by two vertices of the other two classes. -/
theorem projection {F : Finset ε} (hI : ∀ e ∈ F, ∀ f ∈ F, Meet a b c d e f)
    {m : Fin 4 → ε} (hm : ∀ i, m i ∈ F) (ha : Function.Injective (a ∘ m))
    (hb : Function.Injective (b ∘ m)) :
    ∃ (SC : Finset C) (SD : Finset D), SC.card + SD.card ≤ 2 ∧
      ∀ e ∈ F, c e ∈ SC ∨ d e ∈ SD := by
  rcases star (fun _ : Fin 4 => True) (c ∘ m) (d ∘ m) (by
    intro i j _ _
    by_cases hij : i = j
    · exact Or.inl (by rw [hij])
    rcases hI (m i) (hm i) (m j) (hm j) with h | h | h | h
    · exact absurd (ha h) hij
    · exact absurd (hb h) hij
    · exact Or.inl h
    · exact Or.inr h) with ⟨x, hx⟩ | ⟨y, hy⟩
  · exact projection_star hI hm ha hb (fun i => hx i trivial)
  · obtain ⟨SD, SC, hcard, hcov⟩ := projection_star (a := a) (b := b) (c := d) (d := c)
      (F := F) (by
        intro e he f hf
        rcases hI e he f hf with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr (Or.inl h))) hm ha hb (fun i => hy i trivial)
    exact ⟨SC, SD, by omega, fun e he => (hcov e he).symm⟩

/-- The same with the four edges given as a set. -/
theorem projection_finset {F M : Finset ε} (hI : ∀ e ∈ F, ∀ f ∈ F, Meet a b c d e f)
    (hM : M ⊆ F) (h4 : 4 ≤ M.card) (ha : Set.InjOn a (M : Set ε)) (hb : Set.InjOn b (M : Set ε)) :
    ∃ (SC : Finset C) (SD : Finset D), SC.card + SD.card ≤ 2 ∧
      ∀ e ∈ F, c e ∈ SC ∨ d e ∈ SD := by
  obtain ⟨M', hM', hcard⟩ := exists_subset_card_eq h4
  let φ := M'.equivFinOfCardEq hcard
  refine projection hI (m := fun i => (φ.symm i : ε)) (fun i => hM (hM' (φ.symm i).2)) ?_ ?_
  · intro i j h
    exact φ.symm.injective (Subtype.ext (ha (hM' (φ.symm i).2) (hM' (φ.symm j).2) h))
  · intro i j h
    exact φ.symm.injective (Subtype.ext (hb (hM' (φ.symm i).2) (hM' (φ.symm j).2) h))

/-- The intersecting case (Gyárfás, Tuza): a cover by three vertices. -/
theorem intersecting {F : Finset ε} (hI : ∀ e ∈ F, ∀ f ∈ F, Meet a b c d e f) :
    Cov a b c d F 3 := by
  rcases konig F a b 3 with ⟨S, T, hc, h⟩ | ⟨M, hM, h4, ha, hb⟩
  · exact ⟨S, T, ∅, ∅, by simpa using hc, fun e he => (h e he).imp_right Or.inl⟩
  · obtain ⟨SC, SD, hc, h⟩ := projection_finset hI hM h4.ge ha hb
    exact ⟨∅, ∅, SC, SD, by simp only [card_empty]; omega, fun e he => Or.inr (Or.inr (h e he))⟩

/-- White, Theorem 1.1: if no three edges are pairwise disjoint, six vertices cover all edges. -/
theorem cover_six {H : Finset ε}
    (hν : ∀ e ∈ H, ∀ f ∈ H, ∀ g ∈ H, Meet a b c d e f ∨ Meet a b c d e g ∨ Meet a b c d f g) :
    Cov a b c d H 6 := by
  classical
  -- Kőnig on the first two classes: a cover of size six, or seven edges `M`
  rcases konig H a b 6 with ⟨S, T, hc, h⟩ | ⟨M, hMH, h7, hMa, hMb⟩
  · exact ⟨S, T, ∅, ∅, by simpa using hc, fun e he => (h e he).imp_right Or.inl⟩
  -- Steps 1 and 3: an edge disjoint from four members of `M` gives a cover of size six
  by_cases h3 : ∃ e ∈ H, 4 ≤ (M.filter (fun m => ¬ Meet a b c d e m)).card
  · obtain ⟨e, he, h4⟩ := h3
    obtain ⟨SC, SD, hc, h⟩ := projection_finset (a := a) (b := b) (c := c) (d := d)
      (F := H.filter (fun f => ¬ Meet a b c d e f))
      (M := M.filter (fun m => ¬ Meet a b c d e m))
      (by
        intro f hf g hg
        rcases hν e he f (mem_filter.1 hf).1 g (mem_filter.1 hg).1 with h | h | h
        · exact absurd h (mem_filter.1 hf).2
        · exact absurd h (mem_filter.1 hg).2
        · exact h)
      (filter_subset_filter _ hMH) h4
      (hMa.mono (by exact_mod_cast filter_subset _ _))
      (hMb.mono (by exact_mod_cast filter_subset _ _))
    refine ⟨{a e}, {b e}, insert (c e) SC, insert (d e) SD, ?_, fun f hf => ?_⟩
    · have := card_insert_le (c e) SC
      have := card_insert_le (d e) SD
      simp only [card_singleton]
      omega
    · by_cases hm : Meet a b c d e f
      · rcases hm with h | h | h | h
        · exact Or.inl (by simp [h])
        · exact Or.inr (Or.inl (by simp [h]))
        · exact Or.inr (Or.inr (Or.inl (by simp [h])))
        · exact Or.inr (Or.inr (Or.inr (by simp [h])))
      · rcases h f (mem_filter.2 ⟨hf, hm⟩) with h | h
        · exact Or.inr (Or.inr (Or.inl (mem_insert_of_mem h)))
        · exact Or.inr (Or.inr (Or.inr (mem_insert_of_mem h)))
  push Not at h3
  -- (3): every edge agrees with at least two members of `M` in the third or fourth class
  have h2 : ∀ e ∈ H, 2 ≤ (M.filter (fun m => c m = c e ∨ d m = d e)).card := by
    intro e he
    have h4 := h3 e he
    have hA : (M.filter (fun m => a m = a e)).card ≤ 1 := card_le_one.2 (by
      intro x hx y hy
      rw [mem_filter] at hx hy
      exact hMa hx.1 hy.1 (hx.2.trans hy.2.symm))
    have hB : (M.filter (fun m => b m = b e)).card ≤ 1 := card_le_one.2 (by
      intro x hx y hy
      rw [mem_filter] at hx hy
      exact hMb hx.1 hy.1 (hx.2.trans hy.2.symm))
    have hsub : M ⊆ M.filter (fun m => ¬ Meet a b c d e m) ∪ (M.filter (fun m => a m = a e) ∪
        (M.filter (fun m => b m = b e) ∪ M.filter (fun m => c m = c e ∨ d m = d e))) := by
      intro m hm
      by_cases hmeet : Meet a b c d e m
      · rcases hmeet with h | h | h | h <;> simp [hm, h.symm]
      · simp [hm, hmeet]
    have h5 := card_le_card hsub
    have h6 := card_union_le (M.filter (fun m => ¬ Meet a b c d e m))
      (M.filter (fun m => a m = a e) ∪
        (M.filter (fun m => b m = b e) ∪ M.filter (fun m => c m = c e ∨ d m = d e)))
    have h8 := card_union_le (M.filter (fun m => a m = a e))
        (M.filter (fun m => b m = b e) ∪ M.filter (fun m => c m = c e ∨ d m = d e))
    have h9 := card_union_le (M.filter (fun m => b m = b e))
      (M.filter (fun m => c m = c e ∨ d m = d e))
    omega
  -- Step 4: two vertices of the last two classes meet all members of `M`
  obtain ⟨S, T, hST, hcovM⟩ : ∃ (S : Finset C) (T : Finset D),
      S.card + T.card ≤ 2 ∧ ∀ m ∈ M, c m ∈ S ∨ d m ∈ T := by
    rcases konig M c d 2 with h | ⟨L, hL, hL3, hLc, hLd⟩
    · exact h
    exfalso
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 hL3
    have hx : x ∈ ({x, y, z} : Finset ε) := by simp
    have hy : y ∈ ({x, y, z} : Finset ε) := by simp
    have hz : z ∈ ({x, y, z} : Finset ε) := by simp
    have hdis : ∀ e ∈ ({x, y, z} : Finset ε), ∀ f ∈ ({x, y, z} : Finset ε), e ≠ f →
        ¬ Meet a b c d e f := by
      intro e he f hf hne h
      rcases h with h | h | h | h
      · exact hne (hMa (hL he) (hL hf) h)
      · exact hne (hMb (hL he) (hL hf) h)
      · exact hne (hLc he hf h)
      · exact hne (hLd he hf h)
    rcases hν x (hMH (hL hx)) y (hMH (hL hy)) z (hMH (hL hz)) with h | h | h
    · exact hdis x hx y hy hxy h
    · exact hdis x hx z hz hxz h
    · exact hdis y hy z hz hyz h
  -- Step 5: the edges avoiding `S` and `T` have a cover by three vertices
  rcases konig (H.filter (fun e => c e ∉ S ∧ d e ∉ T)) c d 3 with
    ⟨S', T', hc, h⟩ | ⟨Q, hQ, hQ4, hQc, hQd⟩
  · refine ⟨∅, ∅, S ∪ S', T ∪ T', ?_, fun e he => ?_⟩
    · have := card_union_le S S'
      have := card_union_le T T'
      simp only [card_empty]
      omega
    · by_cases hS : c e ∈ S
      · exact Or.inr (Or.inr (Or.inl (mem_union_left _ hS)))
      by_cases hT : d e ∈ T
      · exact Or.inr (Or.inr (Or.inr (mem_union_left _ hT)))
      rcases h e (mem_filter.2 ⟨he, hS, hT⟩) with h | h
      · exact Or.inr (Or.inr (Or.inl (mem_union_right _ h)))
      · exact Or.inr (Or.inr (Or.inr (mem_union_right _ h)))
  exfalso
  have hdisj : (Q : Set ε).PairwiseDisjoint
      (fun e => M.filter (fun m => c m = c e ∨ d m = d e)) := by
    intro e he f hf hne
    rw [Function.onFun, disjoint_left]
    intro m hm1 hm2
    rw [mem_filter] at hm1 hm2
    have he' := (mem_filter.1 (hQ he)).2
    have hf' := (mem_filter.1 (hQ hf)).2
    rcases hm1.2 with h1 | h1 <;> rcases hm2.2 with h2 | h2
    · exact hne (hQc he hf (h1.symm.trans h2))
    · rcases hcovM m hm1.1 with h | h
      · exact he'.1 (h1 ▸ h)
      · exact hf'.2 (h2 ▸ h)
    · rcases hcovM m hm1.1 with h | h
      · exact hf'.1 (h2 ▸ h)
      · exact he'.2 (h1 ▸ h)
    · exact hne (hQd he hf (h1.symm.trans h2))
  have hsum : 2 * Q.card ≤ (Q.biUnion (fun e => M.filter (fun m => c m = c e ∨ d m = d e))).card := by
    rw [card_biUnion hdisj, mul_comm, ← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ (fun e he => h2 e (mem_filter.1 (hQ he)).1)
  have hle : (Q.biUnion (fun e => M.filter (fun m => c m = c e ∨ d m = d e))).card ≤ M.card :=
    card_le_card (biUnion_subset.2 (fun e _ => filter_subset _ _))
  omega

end

/-! ## The statement with `ν(H)` and `τ(H)` -/

/-- An edge of a 4-partite 4-uniform hypergraph with classes `V 0, V 1, V 2, V 3`. -/
abbrev Edge (V : Fin 4 → Type*) : Type _ := (i : Fin 4) → V i

/-- `M` is a matching: different members differ in every class. -/
def IsMatching {V : Fin 4 → Type*} (M : Finset (Edge V)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ i, e i ≠ f i

/-- `K` is a vertex cover of `H`: every edge has a vertex in `K`. -/
def IsCover {V : Fin 4 → Type*} (H : Finset (Edge V)) (K : Finset (Σ i, V i)) : Prop :=
  ∀ e ∈ H, ∃ i, (⟨i, e i⟩ : Σ i, V i) ∈ K

/-- **Ryser's bound for `r = 4`, `ν = 2`.** If the largest matching of `H` has two edges, then some
vertex cover of `H` has at most six vertices. -/
theorem ryser_four_two {V : Fin 4 → Type*} (H : Finset (Edge V))
    (hν : IsGreatest {n | ∃ M ⊆ H, IsMatching M ∧ M.card = n} 2) :
    ∃ K : Finset (Σ i, V i), IsCover H K ∧ K.card ≤ 6 := by
  classical
  obtain ⟨SA, SB, SC, SD, hcard, hcov⟩ := cover_six (a := fun e : Edge V => e 0)
    (b := fun e : Edge V => e 1) (c := fun e : Edge V => e 2) (d := fun e : Edge V => e 3)
    (H := H) (by
      intro e he f hf g hg
      by_contra hcon
      simp only [Meet, not_or] at hcon
      obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩, ⟨h9, h10, h11, h12⟩⟩ := hcon
      have hef : ∀ i, e i ≠ f i := by intro i; fin_cases i <;> assumption
      have heg : ∀ i, e i ≠ g i := by intro i; fin_cases i <;> assumption
      have hfg : ∀ i, f i ≠ g i := by intro i; fin_cases i <;> assumption
      have h3 : 3 ≤ 2 := hν.2 ⟨{e, f, g}, by simp [insert_subset_iff, he, hf, hg], by
        intro x hx y hy hxy i
        simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hef i
        · exact heg i
        · exact (hef i).symm
        · exact absurd rfl hxy
        · exact hfg i
        · exact (heg i).symm
        · exact (hfg i).symm
        · exact absurd rfl hxy, by
        rw [card_eq_three]
        exact ⟨e, f, g, fun h => hef 0 (congrFun h 0), fun h => heg 0 (congrFun h 0),
          fun h => hfg 0 (congrFun h 0), rfl⟩⟩
      omega)
  refine ⟨SA.image (fun v => ⟨0, v⟩) ∪ (SB.image (fun v => ⟨1, v⟩) ∪
    (SC.image (fun v => ⟨2, v⟩) ∪ SD.image (fun v => ⟨3, v⟩))), ?_, ?_⟩
  · intro e he
    rcases hcov e he with h | h | h | h
    · exact ⟨0, mem_union_left _ (mem_image_of_mem _ h)⟩
    · exact ⟨1, mem_union_right _ (mem_union_left _ (mem_image_of_mem _ h))⟩
    · exact ⟨2, mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ h)))⟩
    · exact ⟨3, mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ h)))⟩
  · refine (card_union_le _ _).trans ?_
    have h1 := card_union_le (SB.image (fun v => (⟨1, v⟩ : Σ i, V i)))
      (SC.image (fun v => (⟨2, v⟩ : Σ i, V i)) ∪ SD.image (fun v => (⟨3, v⟩ : Σ i, V i)))
    have h2 := card_union_le (SC.image (fun v => (⟨2, v⟩ : Σ i, V i)))
      (SD.image (fun v => (⟨3, v⟩ : Σ i, V i)))
    have h3 := card_image_le (s := SA) (f := fun v => (⟨0, v⟩ : Σ i, V i))
    have h4 := card_image_le (s := SB) (f := fun v => (⟨1, v⟩ : Σ i, V i))
    have h5 := card_image_le (s := SC) (f := fun v => (⟨2, v⟩ : Σ i, V i))
    have h6 := card_image_le (s := SD) (f := fun v => (⟨3, v⟩ : Σ i, V i))
    omega

end RyserFourTwo

#print axioms RyserFourTwo.ryser_four_two
