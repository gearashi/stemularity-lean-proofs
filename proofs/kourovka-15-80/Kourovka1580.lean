module

public import Mathlib

@[expose] public section

/-!
# Kourovka Notebook, Problem 15.80 (I. V. Protasov)

"A sequence `{F_n}` of pairwise disjoint finite subsets of a topological group is called
*expansive* if for every open subset `U` there is a number `m` such that `F_n ∩ U ≠ ∅` for all
`n > m`. Suppose that a group `G` can be partitioned into countably many dense subsets. Is it true
that in `G` there exists an expansive sequence?"

The answer is no. The Notebook's examples are not separable. Here the counterexample is countable:
finitely supported `0`-`1` sequences under addition mod 2, where the basic neighbourhoods of zero
are the subgroups of the sequences supported in `A`, for `A` in a free ultrafilter on `ℕ`.

* `no_expansive_of_not_separable`: an expansive sequence forces a countable dense subset (the
  Notebook's obstruction).
* `kourovka_15_80_countable`: a countable Hausdorff abelian topological group with a partition into
  infinitely many dense subsets and without an expansive sequence.
* `kourovka_15_80`: the negation of the question, for Hausdorff topological groups.
* `kourovka_15_80_general`: the negation of the question, for all topological groups.
* `expansive_of_secondCountable`: for second countable spaces the answer is yes.

"Open subset" means nonempty open subset: nothing meets the empty set.
-/

open Set Filter Topology

namespace Kourovka1580

/-- Pairwise disjoint finite sets `F n` such that each nonempty open set meets all but finitely
many of them. -/
def IsExpansive {G : Type*} [TopologicalSpace G] (F : ℕ → Set G) : Prop :=
  (∀ n, (F n).Finite) ∧ (Pairwise fun i j => Disjoint (F i) (F j)) ∧
    ∀ U : Set G, IsOpen U → U.Nonempty → ∃ m : ℕ, ∀ n > m, (F n ∩ U).Nonempty

/-- `G` is the disjoint union of dense sets `P 0, P 1, P 2, …`. -/
def HasCountableDensePartition (G : Type*) [TopologicalSpace G] : Prop :=
  ∃ P : ℕ → Set G, (Pairwise fun i j => Disjoint (P i) (P j)) ∧ (⋃ i, P i) = univ ∧
    ∀ i, Dense (P i)

theorem no_expansive_of_not_separable {G : Type*} [TopologicalSpace G]
    (h : ¬ TopologicalSpace.SeparableSpace G) : ¬ ∃ F : ℕ → Set G, IsExpansive F := by
  rintro ⟨F, hfin, -, hF⟩
  refine h ⟨⋃ n, F n, countable_iUnion fun n => (hfin n).countable, ?_⟩
  refine dense_iff_inter_open.2 fun U hU hne => ?_
  obtain ⟨m, hm⟩ := hF U hU hne
  obtain ⟨x, hx, hxU⟩ := hm (m + 1) (Nat.lt_succ_self m)
  exact ⟨x, hxU, mem_iUnion.2 ⟨m + 1, hx⟩⟩

/-! ### The countable counterexample -/

/-- Finitely supported sequences over `ZMod 2`. -/
def K : Type := ℕ →₀ ZMod 2

noncomputable instance : AddCommGroup K := inferInstanceAs (AddCommGroup (ℕ →₀ ZMod 2))
instance : Countable K := inferInstanceAs (Countable (ℕ →₀ ZMod 2))

/-- The support of an element of `K`. -/
def supp (g : K) : Finset ℕ := Finsupp.support (show ℕ →₀ ZMod 2 from g)

theorem supp_zero : supp 0 = ∅ := Finsupp.support_zero

theorem supp_add (g h : K) : supp (g + h) ⊆ supp g ∪ supp h := Finsupp.support_add

theorem supp_neg (g : K) : supp (-g) = supp g := Finsupp.support_neg _

theorem supp_add_eq {g h : K} (hgh : Disjoint (supp g) (supp h)) :
    supp (g + h) = supp g ∪ supp h := Finsupp.support_add_eq hgh

theorem eq_zero_of_supp {g : K} (h : supp g = ∅) : g = 0 := Finsupp.support_eq_empty.1 h

theorem exists_supp_eq (T : Finset ℕ) : ∃ g : K, supp g = T := by
  refine ⟨Finsupp.indicator T fun _ _ => 1, ?_⟩
  ext i
  simp [supp, Finsupp.indicator_apply]

theorem finite_supp_subset (T : Finset ℕ) : {g : K | supp g ⊆ T}.Finite := by
  have : Function.Injective fun g : {g : K | supp g ⊆ T} =>
      fun i : T => (show ℕ →₀ ZMod 2 from g.1) i := by
    rintro ⟨g, hg⟩ ⟨h, hh⟩ hgh
    refine Subtype.ext (Finsupp.ext fun i => ?_)
    by_cases hi : i ∈ T
    · exact congrFun hgh ⟨i, hi⟩
    · rw [Finsupp.notMem_support_iff.1 fun h' => hi (hg h'),
        Finsupp.notMem_support_iff.1 fun h' => hi (hh h')]
  exact Set.finite_coe_iff.1 (Finite.of_injective _ this)

/-- The elements supported in `A`. -/
def H (A : Set ℕ) : Set K := {g | (supp g : Set ℕ) ⊆ A}

theorem zero_mem_H (A : Set ℕ) : (0 : K) ∈ H A := by simp [H, supp_zero]

/-- The sets `H A`, for `A` in the free ultrafilter, as a basis of neighbourhoods of zero. -/
@[instance_reducible]
noncomputable def basis : AddGroupFilterBasis K where
  sets := {V | ∃ A ∈ hyperfilter ℕ, V = H A}
  nonempty := ⟨H univ, univ, univ_mem, rfl⟩
  inter_sets := by
    rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨H (A ∩ B), ⟨_, inter_mem hA hB, rfl⟩, fun g hg =>
      ⟨fun i hi => (hg hi).1, fun i hi => (hg hi).2⟩⟩
  zero' := by
    rintro _ ⟨A, -, rfl⟩
    exact zero_mem_H A
  add' := by
    rintro _ ⟨A, hA, rfl⟩
    refine ⟨H A, ⟨A, hA, rfl⟩, ?_⟩
    rintro _ ⟨g, hg, h, hh, rfl⟩ i hi
    rcases Finset.mem_union.1 (supp_add g h hi) with h' | h'
    exacts [hg h', hh h']
  neg' := by
    rintro _ ⟨A, hA, rfl⟩
    refine ⟨H A, ⟨A, hA, rfl⟩, fun g hg => ?_⟩
    simpa [H, supp_neg] using hg
  conj' := by
    rintro x _ ⟨A, hA, rfl⟩
    exact ⟨H A, ⟨A, hA, rfl⟩, fun g hg => by simpa using hg⟩

noncomputable instance : TopologicalSpace K := basis.topology
instance : IsTopologicalAddGroup K := basis.isTopologicalAddGroup

theorem H_mem_nhds {A : Set ℕ} (hA : A ∈ hyperfilter ℕ) : H A ∈ 𝓝 (0 : K) :=
  basis.mem_nhds_zero ⟨A, hA, rfl⟩

instance : T2Space K := by
  refine IsTopologicalAddGroup.t2Space_of_zero_sep fun x hx => ?_
  obtain ⟨j, hj⟩ : (supp x).Nonempty :=
    Finset.nonempty_iff_ne_empty.2 fun h => hx (eq_zero_of_supp h)
  refine ⟨H {j}ᶜ, H_mem_nhds (mem_hyperfilter_of_finite_compl (by simp)), fun h => ?_⟩
  exact h hj rfl

theorem infinite_of_mem {A : Set ℕ} (hA : A ∈ hyperfilter ℕ) : A.Infinite :=
  fun hfin => (hfin.compl_mem_hyperfilter : Aᶜ ∈ hyperfilter ℕ) |> fun h =>
    (hyperfilter ℕ).empty_notMem (by simpa using inter_mem hA h)

/-- The parts of the partition: a value read off from the size of the support. -/
def part (k : ℕ) : Set K := {g | (Nat.unpair (supp g).card).1 = k}

theorem dense_part (k : ℕ) : Dense (part k) := by
  intro x
  rw [mem_closure_iff_nhds_basis (basis.nhds_hasBasis x)]
  rintro _ ⟨A, hA, rfl⟩
  have hinf : (A \ (supp x : Set ℕ)).Infinite :=
    (infinite_of_mem hA).sdiff (supp x).finite_toSet
  obtain ⟨T, hTA, hT⟩ := hinf.exists_subset_card_eq (Nat.pair k (supp x).card - (supp x).card)
  obtain ⟨y, rfl⟩ := exists_supp_eq T
  have hdis : Disjoint (supp x) (supp y) :=
    Finset.disjoint_left.2 fun i hi hi' => (hTA hi').2 hi
  refine ⟨x + y, ?_, y, fun i hi => (hTA hi).1, rfl⟩
  have := Nat.right_le_pair k (supp x).card
  have hc : (supp (x + y)).card = Nat.pair k (supp x).card := by
    rw [supp_add_eq hdis, Finset.card_union_of_disjoint hdis, hT]
    omega
  simp [part, hc]

theorem hasCountableDensePartition_K : HasCountableDensePartition K := by
  refine ⟨part, fun i j hij => ?_, ?_, dense_part⟩
  · exact Set.disjoint_left.2 fun g hi hj => hij (hi.symm.trans hj)
  · exact iUnion_eq_univ_iff.2 fun g => ⟨_, rfl⟩

/-- From some point on, all elements of the `F n` leave a given finite set. -/
theorem eventually_avoid {G : Type*} {F : ℕ → Set G}
    (hdis : Pairwise fun i j => Disjoint (F i) (F j)) {S : Set G} (hS : S.Finite) :
    ∃ m : ℕ, ∀ n ≥ m, Disjoint (F n) S := by
  have hfin : (⋃ s ∈ S, {n | s ∈ F n}).Finite := by
    refine hS.biUnion fun s _ => Set.Subsingleton.finite fun i hi j hj => ?_
    by_contra hij
    exact Set.disjoint_left.1 (hdis hij) hi hj
  obtain ⟨m, hm⟩ := hfin.bddAbove
  refine ⟨m + 1, fun n hn => Set.disjoint_left.2 fun g hg hgS => ?_⟩
  have := hm (mem_biUnion hgS (show n ∈ {n | g ∈ F n} from hg))
  omega

theorem no_expansive_K : ¬ ∃ F : ℕ → Set K, IsExpansive F := by
  rintro ⟨F, hfin, hdis, hF⟩
  -- For each `N` some later `F n` has all its elements meeting one block `[N, M)`.
  have step (N : ℕ) : ∃ n M : ℕ, N ≤ n ∧ N < M ∧ ∀ g ∈ F n, ∃ j ∈ supp g, N ≤ j ∧ j < M := by
    obtain ⟨m, hm⟩ := eventually_avoid hdis (finite_supp_subset (Finset.range N))
    let n := max m N
    obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ g ∈ F n, ∀ j ∈ supp g, j < M := by
      have : (⋃ g ∈ F n, (supp g : Set ℕ)).Finite :=
        (hfin n).biUnion fun g _ => (supp g).finite_toSet
      obtain ⟨M, hM⟩ := this.bddAbove
      exact ⟨M + 1, fun g hg j hj => Nat.lt_succ_of_le (hM (mem_biUnion hg hj))⟩
    refine ⟨n, max M (N + 1), le_max_right _ _, by omega, fun g hg => ?_⟩
    have hg' : ¬ supp g ⊆ Finset.range N :=
      Set.disjoint_left.1 (hm n (le_max_left _ _)) hg
    obtain ⟨j, hj, hjN⟩ := Finset.not_subset.1 hg'
    exact ⟨j, hj, by simpa using hjN, lt_max_of_lt_left (hM g hg j hj)⟩
  choose n M hn hM hblock using step
  let a : ℕ → ℕ := fun k => Nat.rec 0 (fun _ N => M N) k
  have ha (k : ℕ) : a (k + 1) = M (a k) := rfl
  have hmono : StrictMono a := strictMono_nat_of_lt_succ fun k => by rw [ha]; exact hM _
  have huniq (k l j : ℕ) (h1 : a k ≤ j) (h2 : j < a (k + 1)) (h3 : a l ≤ j)
      (h4 : j < a (l + 1)) : k = l := by
    have h5 : k < l + 1 := hmono.lt_iff_lt.1 (h1.trans_lt h4)
    have h6 : l < k + 1 := hmono.lt_iff_lt.1 (h3.trans_lt h2)
    omega
  let E : Set ℕ := {j | ∃ k, Even k ∧ a k ≤ j ∧ j < a (k + 1)}
  -- If `A` is in the ultrafilter, it meets blocks of all large indices.
  have key {A : Set ℕ} (hA : A ∈ hyperfilter ℕ) :
      ∃ m, ∀ k > m, ∃ j ∈ A, a k ≤ j ∧ j < a (k + 1) := by
    obtain ⟨m, hm⟩ := hF (interior (H A)) isOpen_interior
      ⟨0, mem_interior_iff_mem_nhds.2 (H_mem_nhds hA)⟩
    refine ⟨m, fun k hk => ?_⟩
    obtain ⟨g, hg, hgA⟩ := hm (n (a k)) (hk.trans_le ((hmono.le_apply).trans (hn _)))
    obtain ⟨j, hj, h1, h2⟩ := hblock (a k) g hg
    exact ⟨j, interior_subset hgA hj, h1, h2⟩
  rcases (hyperfilter ℕ).mem_or_compl_mem E with hE | hE
  · obtain ⟨m, hm⟩ := key hE
    obtain ⟨j, ⟨l, hl, h1, h2⟩, h3, h4⟩ := hm (2 * m + 1) (by omega)
    have := huniq l (2 * m + 1) j h1 h2 h3 h4
    subst this
    exact absurd hl (by simp)
  · obtain ⟨m, hm⟩ := key hE
    obtain ⟨j, hj, h3, h4⟩ := hm (2 * m + 2) (by omega)
    exact hj ⟨2 * m + 2, ⟨m + 1, by ring⟩, h3, h4⟩

/-- A countable Hausdorff abelian topological group, partitioned into infinitely many dense
subsets, without an expansive sequence. -/
theorem kourovka_15_80_countable :
    ∃ (G : Type) (_ : CommGroup G) (_ : TopologicalSpace G), IsTopologicalGroup G ∧ T2Space G ∧
      Countable G ∧ HasCountableDensePartition G ∧ ¬ ∃ F : ℕ → Set G, IsExpansive F :=
  ⟨Multiplicative K, inferInstance, inferInstance, inferInstance,
    inferInstanceAs (T2Space K), inferInstanceAs (Countable K),
    hasCountableDensePartition_K, no_expansive_K⟩

/-- **Kourovka 15.80, answer no** (Hausdorff topological groups). -/
theorem kourovka_15_80 :
    ¬ ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G],
      HasCountableDensePartition G → ∃ F : ℕ → Set G, IsExpansive F := by
  intro h
  obtain ⟨G, _, _, _, _, -, hP, hF⟩ := kourovka_15_80_countable
  exact hF (h G hP)

/-- **Kourovka 15.80, answer no** (all topological groups). -/
theorem kourovka_15_80_general :
    ¬ ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
      HasCountableDensePartition G → ∃ F : ℕ → Set G, IsExpansive F :=
  fun h => kourovka_15_80 fun G _ _ _ _ => h G

/-! ### Second countable spaces: the answer is yes -/

/-- Infinite sets `S 0, S 1, …` have distinct representatives. -/
theorem exists_injective_mem {X : Type*} (S : ℕ → Set X) (hS : ∀ i, (S i).Infinite) :
    ∃ x : ℕ → X, Function.Injective x ∧ ∀ i, x i ∈ S i := by
  classical
  have hex (i : ℕ) (T : Finset X) : ∃ y ∈ S i, y ∉ T := (hS i).exists_notMem_finset T
  choose c hc hcT using hex
  let L : ℕ → Finset X := fun i => Nat.rec ∅ (fun i T => insert (c i T) T) i
  have hL (i : ℕ) : L (i + 1) = insert (c i (L i)) (L i) := rfl
  have hmono : Monotone L := monotone_nat_of_le_succ fun i => by
    rw [hL]; exact Finset.subset_insert _ _
  have hlt {i j : ℕ} (hij : i < j) : c i (L i) ≠ c j (L j) := fun h =>
    hcT j (L j) (h ▸ hmono (Nat.succ_le_of_lt hij) (by rw [hL]; exact Finset.mem_insert_self _ _))
  refine ⟨fun i => c i (L i), fun i j hij => ?_, fun i => hc _ _⟩
  rcases lt_trichotomy i j with h | h | h
  exacts [(hlt h hij).elim, h, (hlt h hij.symm).elim]

/-- For second countable spaces the partition does give an expansive sequence. -/
theorem expansive_of_secondCountable {G : Type*} [TopologicalSpace G] [SecondCountableTopology G]
    (hP : HasCountableDensePartition G) : ∃ F : ℕ → Set G, IsExpansive F := by
  obtain ⟨P, hdis, -, hdense⟩ := hP
  have hinf {U : Set G} (hU : IsOpen U) (hne : U.Nonempty) : U.Infinite := by
    choose x hxU hxP using fun i => dense_iff_inter_open.1 (hdense i) U hU hne
    refine infinite_of_injective_forall_mem (f := x) (fun i j hij => ?_) hxU
    by_contra hne
    exact Set.disjoint_left.1 (hdis hne) (hxP i) (hij ▸ hxP j)
  rcases isEmpty_or_nonempty G with hempty | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ => ∅, fun _ => finite_empty, fun _ _ _ => disjoint_bot_left,
      fun U _ ⟨x, _⟩ => (hempty.false x).elim⟩
  have hB := TopologicalSpace.isBasis_countableBasis G
  obtain ⟨B, hBr⟩ := (TopologicalSpace.countable_countableBasis G).exists_eq_range
    (by obtain ⟨V, hV, -⟩ := hB.exists_subset_of_mem_open (mem_univ x₀) isOpen_univ
        exact ⟨V, hV⟩)
  have hBmem (k : ℕ) : B k ∈ TopologicalSpace.countableBasis G := hBr ▸ mem_range_self k
  obtain ⟨x, hinj, hx⟩ := exists_injective_mem (fun i => B (Nat.unpair i).2) fun i =>
    hinf (hB.isOpen (hBmem _)) (TopologicalSpace.nonempty_of_mem_countableBasis (hBmem _))
  refine ⟨fun n => (fun k => x (Nat.pair n k)) '' Iic n, fun n => (finite_Iic n).image _, ?_, ?_⟩
  · intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨k, -, rfl⟩ ⟨l, -, h⟩
    have := congrArg (fun p => (Nat.unpair p).1) (hinj h)
    simp only [Nat.unpair_pair] at this
    exact hij this.symm
  · rintro U hU ⟨y, hy⟩
    obtain ⟨V, hV, -, hVU⟩ := hB.exists_subset_of_mem_open hy hU
    obtain ⟨k, rfl⟩ := (hBr ▸ hV : V ∈ range B)
    refine ⟨k, fun n hn => ⟨x (Nat.pair n k), ⟨k, le_of_lt hn, rfl⟩, hVU ?_⟩⟩
    simpa using hx (Nat.pair n k)

end Kourovka1580
