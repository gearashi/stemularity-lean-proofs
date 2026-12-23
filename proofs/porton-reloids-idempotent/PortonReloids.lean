module

public import Mathlib

@[expose] public section

/-!
# Porton's question: is `S(S(f)) = S(f)` for every endoreloid `f`?  No.

Source of the question: V. Porton, *Algebraic General Topology, Volume 1*, draft of 6 June 2015,
Conjecture 11.37 (1), p. 151 (also Open Problem Garden, 10 April 2008, and SciLag P-181201.18).

The definitions below are the ones in the book (page numbers are those of the 260-page PDF).

* Definition 7.1, p. 121: a reloid from `A` to `B` is a filter on `A × B`; an endoreloid on `U`
  (Definition 11.1, p. 147) is therefore a filter on `U × U`. Filters are as in Definition 4.79,
  p. 62; the improper filter is allowed (Obvious 4.92, p. 63).
* Definition 7.8, p. 121, with the order of filters of Section 4.3.3, p. 63: `f ⊑ g` iff the filter
  of `f` contains the filter of `g`. This is Mathlib's `f ≤ g`, so Porton's joins `⊔` are `⨆` and his
  meets `⊓` are `⨅` (compare Proposition 4.185, p. 77: the join of filters is their intersection).
* Definition 7.11, p. 121: `g ∘ f = ⨅ {↑(G ∘ F) | F ∈ f, G ∈ g}`, where `↑` is the principal reloid.
* Definition 11.6, p. 147: `S(f) = f⁰ ⊔ f ⊔ f² ⊔ …`, where `f⁰` is the identity reloid.
* Definition 11.18, p. 149: `S*(f) = ⨅ {↑S(F) | F ∈ f}`.

Main results.

* `not_S_idempotent`: the negation of Conjecture 11.37 (1).
* `forall_S_S_eq_iff_finite`: on a set `U`, the identity holds for all endoreloids iff `U` is finite.
* `S_S_eq_iff`: for each `f`, `S(S(f)) = S(f)` iff `S(f) ∘ S(f) = S(f)` (Conjecture 11.38 (1)).
* `S_comp_Sstar`, `Sstar_comp_S`, `Sstar_comp_Sstar`: Conjecture 11.38 (2) and (3) are true.
* `Counterexample.*`: the explicit counterexample with vertices `s`, `t`, `n 0, n 1, …`.
-/

open Filter Set

namespace Porton

universe u

variable {U : Type u}

/-- An endoreloid on `U` is a filter on `U × U`. -/
abbrev Endoreloid (U : Type u) := Filter (U × U)

/-- Composition of binary relations, `F` acting first. -/
def relComp (G F : Set (U × U)) : Set (U × U) :=
  {p | ∃ y, (p.1, y) ∈ F ∧ (y, p.2) ∈ G}

/-- The identity relation. -/
def idRel (U : Type u) : Set (U × U) := {p | p.1 = p.2}

/-- Composition of reloids (Definition 7.11). -/
def comp (g f : Endoreloid U) : Endoreloid U := ⨅ F ∈ f, ⨅ G ∈ g, 𝓟 (relComp G F)

/-- Powers: `f⁰` is the identity reloid and `fⁿ⁺¹ = f ∘ fⁿ`. -/
def pow (f : Endoreloid U) : ℕ → Endoreloid U
  | 0 => 𝓟 (idRel U)
  | n + 1 => comp f (pow f n)

/-- `S(f) = f⁰ ⊔ f ⊔ f² ⊔ …` (Definition 11.6). -/
def S (f : Endoreloid U) : Endoreloid U := ⨆ n, pow f n

/-- `S₁(f) = f ⊔ f² ⊔ …` (Definition 11.5). -/
def S₁ (f : Endoreloid U) : Endoreloid U := ⨆ n, pow f (n + 1)

/-- `S(F)` for a binary relation `F`: the pairs joined by a path of any finite length. -/
def relS (F : Set (U × U)) : Set (U × U) :=
  {p | Relation.ReflTransGen (fun x y => (x, y) ∈ F) p.1 p.2}

/-- The connectivity reloid `S*(f)` (Definition 11.18). -/
def Sstar (f : Endoreloid U) : Endoreloid U := ⨅ F ∈ f, 𝓟 (relS F)

/-! ### Members of compositions, powers and `S` -/

theorem relComp_mono {G G' F F' : Set (U × U)} (hG : G ⊆ G') (hF : F ⊆ F') :
    relComp G F ⊆ relComp G' F' :=
  fun _ ⟨y, h₁, h₂⟩ => ⟨y, hF h₁, hG h₂⟩

/-- The compositions `G ∘ F` of members form a base of `g ∘ f`. -/
theorem mem_comp {g f : Endoreloid U} {K : Set (U × U)} :
    K ∈ comp g f ↔ ∃ F ∈ f, ∃ G ∈ g, relComp G F ⊆ K := by
  constructor
  · intro hK
    let h : Filter (U × U) :=
      { sets := {K | ∃ F ∈ f, ∃ G ∈ g, relComp G F ⊆ K}
        univ_sets := ⟨univ, univ_mem, univ, univ_mem, subset_univ _⟩
        sets_of_superset := fun ⟨F, hF, G, hG, h⟩ hs => ⟨F, hF, G, hG, h.trans hs⟩
        inter_sets := fun ⟨F, hF, G, hG, h⟩ ⟨F', hF', G', hG', h'⟩ =>
          ⟨F ∩ F', inter_mem hF hF', G ∩ G', inter_mem hG hG', subset_inter
            ((relComp_mono inter_subset_left inter_subset_left).trans h)
            ((relComp_mono inter_subset_right inter_subset_right).trans h')⟩ }
    have hle : h ≤ comp g f :=
      le_iInf₂ fun F hF => le_iInf₂ fun G hG =>
        le_principal_iff.2 ⟨F, hF, G, hG, Subset.rfl⟩
    exact hle hK
  · rintro ⟨F, hF, G, hG, h⟩
    have h1 : comp g f ≤ 𝓟 (relComp G F) :=
      (iInf₂_le F hF).trans (iInf₂_le G hG)
    exact mem_of_superset (le_principal_iff.1 h1) h

theorem mem_S {f : Endoreloid U} {K : Set (U × U)} : K ∈ S f ↔ ∀ n, K ∈ pow f n := mem_iSup

theorem comp_mono {g g' f f' : Endoreloid U} (hg : g ≤ g') (hf : f ≤ f') :
    comp g f ≤ comp g' f' := by
  intro K hK
  obtain ⟨F, hF, G, hG, h⟩ := mem_comp.1 hK
  exact mem_comp.2 ⟨F, hf hF, G, hg hG, h⟩

theorem comp_one (g : Endoreloid U) : comp g (𝓟 (idRel U)) = g := by
  ext K
  rw [mem_comp]
  constructor
  · rintro ⟨F, hF, G, hG, h⟩
    exact mem_of_superset hG fun p hp => h ⟨p.1, hF rfl, hp⟩
  · intro hK
    refine ⟨idRel U, mem_principal_self _, K, hK, ?_⟩
    rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩
    obtain rfl : x = y := hxy
    exact hyz

theorem one_comp (f : Endoreloid U) : comp (𝓟 (idRel U)) f = f := by
  ext K
  rw [mem_comp]
  constructor
  · rintro ⟨F, hF, G, hG, h⟩
    exact mem_of_superset hF fun p hp => h ⟨p.2, hp, hG rfl⟩
  · intro hK
    refine ⟨K, hK, idRel U, mem_principal_self _, ?_⟩
    rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩
    obtain rfl : y = z := hyz
    exact hxy

theorem pow_one (f : Endoreloid U) : pow f 1 = f := comp_one f

theorem one_le_S (f : Endoreloid U) : 𝓟 (idRel U) ≤ S f := le_iSup (pow f) 0

theorem le_S (f : Endoreloid U) : f ≤ S f :=
  (pow_one f).ge.trans (le_iSup (pow f) 1)

/-- `S(f) ⊑ S(f) ∘ S(f)`. -/
theorem S_le_comp (f : Endoreloid U) : S f ≤ comp (S f) (S f) := by
  simpa only [comp_one] using comp_mono (le_refl (S f)) (one_le_S f)

/-- `S(f) ∘ S(f) ⊑ S(S(f))`. -/
theorem comp_le_S_S (f : Endoreloid U) : comp (S f) (S f) ≤ S (S f) := by
  have h : pow (S f) 2 = comp (S f) (S f) := by
    change comp (S f) (pow (S f) 1) = _
    rw [pow_one]
  exact h ▸ le_iSup (pow (S f)) 2

theorem S_mono {f g : Endoreloid U} (h : f ≤ g) : S f ≤ S g := by
  refine iSup_mono fun m => ?_
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact comp_mono h ih

/-- For each `f`, Conjecture 11.37 (1) and Conjecture 11.38 (1) are the same statement. -/
theorem S_S_eq_iff (f : Endoreloid U) : S (S f) = S f ↔ comp (S f) (S f) = S f := by
  constructor
  · intro h
    exact le_antisymm ((comp_le_S_S f).trans h.le) (S_le_comp f)
  · intro h
    refine le_antisymm (iSup_le fun n => ?_) (le_S _)
    induction n with
    | zero => exact one_le_S f
    | succ n ih => exact (comp_mono le_rfl ih).trans h.le

/-! ### Principal reloids and finite sets: the identity holds -/

theorem S_principal (F : Set (U × U)) : S (𝓟 F) = 𝓟 (relS F) := by
  apply le_antisymm
  · refine iSup_le fun n => le_principal_iff.2 ?_
    induction n with
    | zero =>
      rintro ⟨x, y⟩ hxy
      obtain rfl : x = y := hxy
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      refine mem_comp.2 ⟨_, ih, F, mem_principal_self F, ?_⟩
      rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩
      exact Relation.ReflTransGen.tail hxy hyz
  · intro K hK
    have hK' := mem_S.1 hK
    rintro ⟨x, y⟩ (hxy : Relation.ReflTransGen _ x y)
    suffices h : ∃ n, ∀ M ∈ pow (𝓟 F) n, (x, y) ∈ M by
      obtain ⟨n, hn⟩ := h
      exact hn K (hK' n)
    induction hxy with
    | refl => exact ⟨0, fun M hM => hM rfl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨n + 1, fun M hM => ?_⟩
      obtain ⟨F₁, hF₁, G, hG, h⟩ := mem_comp.1 hM
      exact h ⟨b, hn F₁ hF₁, hG hbc⟩

theorem relS_mono {F F' : Set (U × U)} (h : F ⊆ F') : relS F ⊆ relS F' := by
  rintro ⟨x, y⟩ (hp : Relation.ReflTransGen _ x y)
  change Relation.ReflTransGen _ x y
  induction hp with
  | refl => exact .refl
  | tail _ hbc ih => exact .tail ih (h hbc)

theorem relS_relS (F : Set (U × U)) : relS (relS F) = relS F := by
  ext ⟨x, y⟩
  change Relation.ReflTransGen (Relation.ReflTransGen _) x y ↔ Relation.ReflTransGen _ x y
  rw [Relation.reflTransGen_eq_self]

/-- The identity holds for every principal reloid. -/
theorem S_S_principal (F : Set (U × U)) : S (S (𝓟 F)) = S (𝓟 F) := by
  rw [S_principal, S_principal, relS_relS]

/-- The identity holds for every endoreloid on a finite set. -/
theorem S_S_of_finite [Finite U] (f : Endoreloid U) : S (S f) = S f := by
  have h : f = 𝓟 (⋂₀ f.sets) := by
    apply le_antisymm
    · exact le_principal_iff.2 ((sInter_mem (Set.toFinite _)).2 fun _ h => h)
    · exact fun K hK => sInter_subset_of_mem hK
  rw [h]
  exact S_S_principal _

/-! ### The counterexample -/

namespace Counterexample

/-- The relation `R k`: the edges `s → n 0`, `n i → n (i+1)` for all `i`, and `n i → t` for the
indices `i ≥ k` only. -/
def R (s t : U) (n : ℕ → U) (k : ℕ) : Set (U × U) :=
  {p | p = (s, n 0) ∨ (∃ i, p = (n i, n (i + 1))) ∨ ∃ i, k ≤ i ∧ p = (n i, t)}

/-- The reloid with the decreasing base `R 0 ⊇ R 1 ⊇ …`. -/
def f (s t : U) (n : ℕ → U) : Endoreloid U := ⨅ k, 𝓟 (R s t n k)

/-- The vertex reached from `s` after `m` steps along the infinite path. -/
def at_ (s : U) (n : ℕ → U) : ℕ → U
  | 0 => s
  | m + 1 => n m

variable {s t : U} {n : ℕ → U}

theorem R_anti (s t : U) (n : ℕ → U) : Antitone (R s t n) := by
  rintro k l hkl p (h | h | ⟨i, hi, h⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨i, hkl.trans hi, h⟩)

theorem mem_f {K : Set (U × U)} : K ∈ f s t n ↔ ∃ k, R s t n k ⊆ K := by
  have h := (hasBasis_iInf_principal (directed_of_isDirected_le (R_anti s t n))).mem_iff (t := K)
  simpa [f] using h

theorem step_mem_R (k m : ℕ) : (at_ s n m, at_ s n (m + 1)) ∈ R s t n k := by
  cases m with
  | zero => exact Or.inl rfl
  | succ m => exact Or.inr (Or.inl ⟨m, rfl⟩)

/-- Every member of `fᵐ` contains the pair `(s, at m)`. -/
theorem path_mem (m : ℕ) : ∀ M ∈ pow (f s t n) m, (s, at_ s n m) ∈ M := by
  induction m with
  | zero => exact fun M hM => hM rfl
  | succ m ih =>
    intro M hM
    obtain ⟨F, hF, G, hG, h⟩ := mem_comp.1 hM
    obtain ⟨k, hk⟩ := mem_f.1 hG
    exact h ⟨at_ s n m, ih F hF, hk (step_mem_R k m)⟩

section

variable (hst : s ≠ t) (hs : ∀ i, n i ≠ s) (ht : ∀ i, n i ≠ t) (hn : Function.Injective n)

include hs hn in
/-- For each fixed `m`, some member of `fᵐ` allows only one end point for paths from `s`. -/
theorem only_mem (m : ℕ) : {p : U × U | p.1 = s → p.2 = at_ s n m} ∈ pow (f s t n) m := by
  induction m with
  | zero =>
    rintro ⟨x, y⟩ hxy hx
    obtain rfl : x = y := hxy
    exact hx
  | succ m ih =>
    refine mem_comp.2 ⟨_, ih, R s t n m, mem_f.2 ⟨m, Subset.rfl⟩, ?_⟩
    rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩ hx
    obtain rfl : y = at_ s n m := hxy hx
    cases m with
    | zero =>
      rcases hyz with h | ⟨i, h⟩ | ⟨i, _, h⟩
      · exact (Prod.ext_iff.1 h).2
      · exact absurd (Prod.ext_iff.1 h).1.symm (hs i)
      · exact absurd (Prod.ext_iff.1 h).1.symm (hs i)
    | succ m =>
      rcases hyz with h | ⟨i, h⟩ | ⟨i, hi, h⟩
      · exact absurd (Prod.ext_iff.1 h).1 (hs m)
      · obtain rfl : m = i := hn (Prod.ext_iff.1 h).1
        exact (Prod.ext_iff.1 h).2
      · obtain rfl : m = i := hn (Prod.ext_iff.1 h).1
        omega

/-- The complement of `{(s, t)}` belongs to every power of `f`, hence to `S(f)`. -/
theorem compl_mem_S (hst : s ≠ t) (hs : ∀ i, n i ≠ s) (ht : ∀ i, n i ≠ t)
    (hn : Function.Injective n) : {(s, t)}ᶜ ∈ S (f s t n) := by
  refine mem_S.2 fun m => mem_of_superset (only_mem hs hn m) ?_
  intro p hp h
  obtain rfl : p = (s, t) := h
  have h1 : t = at_ s n m := hp rfl
  cases m with
  | zero => exact hst h1.symm
  | succ m => exact ht m h1.symm

/-- Every member of `S(f) ∘ S(f)` contains `(s, t)`. -/
theorem mem_of_mem_comp {K : Set (U × U)} (hK : K ∈ comp (S (f s t n)) (S (f s t n))) :
    (s, t) ∈ K := by
  obtain ⟨M₁, h₁, M₂, h₂, h⟩ := mem_comp.1 hK
  obtain ⟨k, hk⟩ := mem_f.1 (le_S _ h₂)
  exact h ⟨n k, path_mem (k + 1) M₁ (mem_S.1 h₁ (k + 1)), hk (Or.inr (Or.inr ⟨k, le_rfl, rfl⟩))⟩

include hst hs ht hn

/-- `S(f) ⊏ S(f) ∘ S(f)`, strictly. -/
theorem S_lt_comp : S (f s t n) < comp (S (f s t n)) (S (f s t n)) :=
  lt_of_le_not_ge (S_le_comp _) fun h =>
    mem_of_mem_comp (h (compl_mem_S hst hs ht hn)) rfl

/-- `S(f) ⊏ S(S(f))`, strictly. -/
theorem S_lt_S_S : S (f s t n) < S (S (f s t n)) :=
  (S_lt_comp hst hs ht hn).trans_le (comp_le_S_S _)

omit hst hs ht hn in
/-- Every member of `S₁(f) ∘ S₁(f)` contains `(s, t)`. -/
theorem mem_of_mem_comp₁ {K : Set (U × U)} (hK : K ∈ comp (S₁ (f s t n)) (S₁ (f s t n))) :
    (s, t) ∈ K := by
  obtain ⟨M₁, h₁, M₂, h₂, h⟩ := mem_comp.1 hK
  have h₂' : M₂ ∈ pow (f s t n) 1 := mem_iSup.1 h₂ 0
  rw [pow_one] at h₂'
  obtain ⟨k, hk⟩ := mem_f.1 h₂'
  exact h ⟨n k, path_mem (k + 1) M₁ (mem_iSup.1 h₁ k), hk (Or.inr (Or.inr ⟨k, le_rfl, rfl⟩))⟩

/-- The same example refutes `S₁(f) ∘ S₁(f) ⊑ S₁(f)`, so the identity term plays no role. -/
theorem not_comp_S₁_le : ¬ comp (S₁ (f s t n)) (S₁ (f s t n)) ≤ S₁ (f s t n) := by
  intro h
  have h1 : {(s, t)}ᶜ ∈ S₁ (f s t n) :=
    mem_iSup.2 fun m => mem_S.1 (compl_mem_S hst hs ht hn) (m + 1)
  have h2 : (s, t) ∈ ({(s, t)}ᶜ : Set (U × U)) := mem_of_mem_comp₁ (h h1)
  exact h2 rfl

/-- If the powers start at `n = 1` instead of `n = 0`, idempotence fails for the same `f`. -/
theorem S₁_S₁_ne : S₁ (S₁ (f s t n)) ≠ S₁ (f s t n) := by
  intro h
  have h2 : comp (S₁ (f s t n)) (S₁ (f s t n)) ≤ S₁ (S₁ (f s t n)) := by
    have h3 : pow (S₁ (f s t n)) 2 = comp (S₁ (f s t n)) (S₁ (f s t n)) := by
      change comp (S₁ (f s t n)) (pow (S₁ (f s t n)) 1) = _
      rw [pow_one]
    exact h3 ▸ le_iSup (fun m => pow (S₁ (f s t n)) (m + 1)) 1
  exact not_comp_S₁_le hst hs ht hn (h2.trans h.le)

end

end Counterexample

/-- On every infinite set some endoreloid violates both identities. -/
theorem exists_counterexample (U : Type u) [Infinite U] :
    ∃ f : Endoreloid U, S f < comp (S f) (S f) ∧ S f < S (S f) := by
  let e := Infinite.natEmbedding U
  have hst : e 0 ≠ e 1 := fun h => absurd (e.injective h) (by omega)
  have hs : ∀ i, e (i + 2) ≠ e 0 := fun i h => absurd (e.injective h) (by omega)
  have ht : ∀ i, e (i + 2) ≠ e 1 := fun i h => absurd (e.injective h) (by omega)
  have hn : Function.Injective fun i => e (i + 2) := fun i j h => by
    have := e.injective h
    omega
  exact ⟨Counterexample.f (e 0) (e 1) fun i => e (i + 2),
    Counterexample.S_lt_comp hst hs ht hn, Counterexample.S_lt_S_S hst hs ht hn⟩

/-- **Answer to Porton's question.** Conjecture 11.37 (1) is false. -/
theorem not_S_idempotent : ¬ ∀ (U : Type u) (f : Endoreloid U), S (S f) = S f := by
  intro h
  obtain ⟨f, -, hf⟩ := exists_counterexample (ULift.{u} ℕ)
  exact hf.ne (h _ f).symm

/-- Conjecture 11.38 (1) is false as well. -/
theorem not_comp_S_S : ¬ ∀ (U : Type u) (f : Endoreloid U), comp (S f) (S f) = S f := by
  intro h
  obtain ⟨f, hf, -⟩ := exists_counterexample (ULift.{u} ℕ)
  exact hf.ne (h _ f).symm

/-- The identity holds for all endoreloids on `U` exactly when `U` is finite. -/
theorem forall_S_S_eq_iff_finite (U : Type u) :
    (∀ f : Endoreloid U, S (S f) = S f) ↔ Finite U := by
  constructor
  · intro h
    by_contra hU
    rw [not_finite_iff_infinite] at hU
    obtain ⟨f, -, hf⟩ := exists_counterexample U
    exact hf.ne (h f).symm
  · intro _ f
    exact S_S_of_finite f

/-! ### Comparison with `S*` -/

theorem mem_Sstar {f : Endoreloid U} {K : Set (U × U)} : K ∈ Sstar f ↔ ∃ F ∈ f, relS F ⊆ K := by
  have hb : (Sstar f).HasBasis (fun F => F ∈ f) relS :=
    hasBasis_biInf_principal
      (fun F hF F' hF' => ⟨F ∩ F', inter_mem hF hF', relS_mono inter_subset_left,
        relS_mono inter_subset_right⟩) ⟨univ, univ_mem⟩
  simpa using hb.mem_iff (t := K)

/-- `S(S(f)) ⊑ S*(f)` for every endoreloid. -/
theorem S_S_le_Sstar (f : Endoreloid U) : S (S f) ≤ Sstar f := by
  intro K hK
  obtain ⟨F, hF, h⟩ := mem_Sstar.1 hK
  have h1 : S (S f) ≤ S (S (𝓟 F)) := S_mono (S_mono (le_principal_iff.2 hF))
  rw [S_S_principal, S_principal] at h1
  exact mem_of_superset (le_principal_iff.1 h1) h

theorem S_le_Sstar (f : Endoreloid U) : S f ≤ Sstar f := (le_S _).trans (S_S_le_Sstar f)

/-- Conjecture 11.38 (2) is true: `S*(f) ∘ S*(f) = S*(f)`. -/
theorem Sstar_comp_Sstar (f : Endoreloid U) : comp (Sstar f) (Sstar f) = Sstar f := by
  apply le_antisymm
  · intro K hK
    obtain ⟨F, hF, h⟩ := mem_Sstar.1 hK
    have hT : relS F ∈ Sstar f := mem_Sstar.2 ⟨F, hF, Subset.rfl⟩
    refine mem_comp.2 ⟨_, hT, _, hT, Subset.trans ?_ h⟩
    rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩
    exact Relation.ReflTransGen.trans hxy hyz
  · simpa only [comp_one] using
      comp_mono (le_refl (Sstar f)) ((one_le_S f).trans (S_le_Sstar f))

/-- Conjecture 11.38 (3), first half, is true: `S(f) ∘ S*(f) = S*(f)`. -/
theorem S_comp_Sstar (f : Endoreloid U) : comp (S f) (Sstar f) = Sstar f := by
  apply le_antisymm
  · exact (comp_mono (S_le_Sstar f) le_rfl).trans (Sstar_comp_Sstar f).le
  · simpa only [one_comp] using comp_mono (one_le_S f) (le_refl (Sstar f))

/-- Conjecture 11.38 (3), second half, is true: `S*(f) ∘ S(f) = S*(f)`. -/
theorem Sstar_comp_S (f : Endoreloid U) : comp (Sstar f) (S f) = Sstar f := by
  apply le_antisymm
  · exact (comp_mono le_rfl (S_le_Sstar f)).trans (Sstar_comp_Sstar f).le
  · simpa only [comp_one] using comp_mono (le_refl (Sstar f)) (one_le_S f)

namespace Counterexample

variable {s t : U} {n : ℕ → U}

/-- Composition does not distribute over the infinite join `S(f) = ⨆ fᵐ`: for the counterexample,
`⨆ m, f ∘ fᵐ ≠ f ∘ ⨆ m, fᵐ`. -/
theorem not_distrib (hst : s ≠ t) (hs : ∀ i, n i ≠ s) (ht : ∀ i, n i ≠ t)
    (hn : Function.Injective n) :
    (⨆ m, comp (f s t n) (pow (f s t n) m)) ≠ comp (f s t n) (⨆ m, pow (f s t n) m) := by
  intro h
  have h1 : {(s, t)}ᶜ ∈ ⨆ m, comp (f s t n) (pow (f s t n) m) :=
    mem_iSup.2 fun m => mem_S.1 (compl_mem_S hst hs ht hn) (m + 1)
  rw [h] at h1
  obtain ⟨M₁, h₁, M₂, h₂, hsub⟩ := mem_comp.1 h1
  obtain ⟨k, hk⟩ := mem_f.1 h₂
  have h2 : (s, t) ∈ ({(s, t)}ᶜ : Set (U × U)) :=
    hsub ⟨n k, path_mem (k + 1) M₁ (mem_iSup.1 h₁ (k + 1)), hk (Or.inr (Or.inr ⟨k, le_rfl, rfl⟩))⟩
  exact h2 rfl

/-- The edges that belong to every `R k`. -/
def core (s : U) (n : ℕ → U) : Set (U × U) := {p | p = (s, n 0) ∨ ∃ i, p = (n i, n (i + 1))}

theorem core_subset (k : ℕ) : core s n ⊆ R s t n k := fun _ h => h.imp id Or.inl

/-- Every member of `S(f)` contains all pairs joined by a path of the edges `s → n 0`,
`n i → n (i+1)`. -/
theorem relS_core_subset {M : Set (U × U)} (hM : M ∈ S (f s t n)) : relS (core s n) ⊆ M := by
  have h : 𝓟 (core s n) ≤ f s t n := fun K hK => by
    obtain ⟨k, hk⟩ := mem_f.1 hK
    exact (core_subset k).trans hk
  have h1 := S_mono h
  rw [S_principal] at h1
  exact h1 hM

theorem core_path {x : U} {i j : ℕ} (hij : i ≤ j) (h : (x, n i) ∈ relS (core s n)) :
    (x, n j) ∈ relS (core s n) := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih => exact Relation.ReflTransGen.tail ih (Or.inr ⟨j, rfl⟩)

/-- A path of `R 0` stays on the infinite path, except perhaps for a last step to `t`. -/
theorem relS_R (hst : s ≠ t) (ht : ∀ i, n i ≠ t) {x y : U} (h : (x, y) ∈ relS (R s t n 0)) :
    (x, y) ∈ relS (core s n) ∨ y = t ∧ ∃ i, (x, n i) ∈ relS (core s n) := by
  change Relation.ReflTransGen _ x y at h
  induction h with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    rcases ih with ih | ⟨rfl, -⟩
    · rcases hbc with h | h | ⟨i, -, h⟩
      · exact Or.inl (Relation.ReflTransGen.tail ih (Or.inl h))
      · exact Or.inl (Relation.ReflTransGen.tail ih (Or.inr h))
      · obtain ⟨hb, hc⟩ : b = n i ∧ c = t := Prod.ext_iff.1 h
        exact Or.inr ⟨hc, i, hb ▸ ih⟩
    · rcases hbc with h | ⟨i, h⟩ | ⟨i, -, h⟩
      · exact absurd (Prod.ext_iff.1 h).1.symm hst
      · exact absurd (Prod.ext_iff.1 h).1.symm (ht i)
      · exact absurd (Prod.ext_iff.1 h).1.symm (ht i)

/-- In the counterexample the next step already reaches the connectivity reloid:
`S(f) ∘ S(f) = S(S(f)) = S*(f) = ↑S(R 0)`. -/
theorem comp_eq_Sstar (hst : s ≠ t) (ht : ∀ i, n i ≠ t) :
    comp (S (f s t n)) (S (f s t n)) = 𝓟 (relS (R s t n 0)) ∧
      S (S (f s t n)) = 𝓟 (relS (R s t n 0)) ∧ Sstar (f s t n) = 𝓟 (relS (R s t n 0)) := by
  have h1 : 𝓟 (relS (R s t n 0)) ≤ comp (S (f s t n)) (S (f s t n)) := by
    intro K hK
    obtain ⟨M₁, h₁, M₂, h₂, h⟩ := mem_comp.1 hK
    rintro ⟨x, y⟩ hxy
    rcases relS_R hst ht hxy with hc | ⟨rfl, i, hi⟩
    · exact h ⟨y, relS_core_subset h₁ hc, relS_core_subset h₂ Relation.ReflTransGen.refl⟩
    · obtain ⟨k, hk⟩ := mem_f.1 (le_S _ h₂)
      exact h ⟨n (max i k), relS_core_subset h₁ (core_path (le_max_left i k) hi),
        hk (Or.inr (Or.inr ⟨_, le_max_right i k, rfl⟩))⟩
  have h2 := comp_le_S_S (f s t n)
  have h3 := S_S_le_Sstar (f s t n)
  have h4 : Sstar (f s t n) ≤ 𝓟 (relS (R s t n 0)) :=
    le_principal_iff.2 (mem_Sstar.2 ⟨_, mem_f.2 ⟨0, Subset.rfl⟩, Subset.rfl⟩)
  exact ⟨le_antisymm (h2.trans (h3.trans h4)) h1, le_antisymm (h3.trans h4) (h1.trans h2),
    le_antisymm h4 (h1.trans (h2.trans h3))⟩

end Counterexample

end Porton
