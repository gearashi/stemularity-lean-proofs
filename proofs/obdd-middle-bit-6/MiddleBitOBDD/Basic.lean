module

public import Mathlib

@[expose] public section

/-!
# Ordered binary decision diagrams and a level-by-level lower bound

`OBDD ord m` is an ordered binary decision diagram with `m` nonterminal nodes over the variable
set `V`, tested in the order given by `ord`.  The two terminal nodes (sinks) are the values
`Sum.inr false` and `Sum.inr true`; they are not counted in `m`.
-/

namespace MiddleBitOBDD

variable {V : Type} {n m : ℕ}

/-- An ordered binary decision diagram with exactly `m` nonterminal nodes, numbered by `Fin m`.
`ord v` is the position of the variable `v` in the variable order.  An edge goes either to a
nonterminal node (`Sum.inl`) or to one of the two sinks (`Sum.inr`). -/
structure OBDD (ord : V ≃ Fin n) (m : ℕ) where
  /-- the variable tested at a node -/
  var : Fin m → V
  /-- where to go when the tested variable is `0` -/
  lo : Fin m → Fin m ⊕ Bool
  /-- where to go when the tested variable is `1` -/
  hi : Fin m → Fin m ⊕ Bool
  /-- the start node -/
  root : Fin m ⊕ Bool
  /-- along every edge the position of the tested variable strictly increases -/
  ordered : ∀ u w, lo u = Sum.inl w ∨ hi u = Sum.inl w → ord (var u) < ord (var w)

namespace OBDD

variable {ord : V ≃ Fin n}

/-- `B.Eval a t b`: started at `t`, the input `a` is led to the sink `b`. -/
inductive Eval (B : OBDD ord m) (a : V → Bool) : Fin m ⊕ Bool → Bool → Prop
  | sink (b : Bool) : Eval B a (Sum.inr b) b
  | node (u : Fin m) (b : Bool) :
      Eval B a (if a (B.var u) then B.hi u else B.lo u) b → Eval B a (Sum.inl u) b

/-- The diagram computes the Boolean function `f`. -/
def Computes (B : OBDD ord m) (f : (V → Bool) → Bool) : Prop :=
  ∀ a, B.Eval a B.root (f a)

/-- `B.Reach t`: the node or sink `t` can be reached from the root along edges. -/
inductive Reach (B : OBDD ord m) : Fin m ⊕ Bool → Prop
  | root : Reach B B.root
  | lo (u : Fin m) : Reach B (Sum.inl u) → Reach B (B.lo u)
  | hi (u : Fin m) : Reach B (Sum.inl u) → Reach B (B.hi u)

/-- A diagram is reduced if no test is redundant, no two nodes are copies of each other, and
every node is reachable. -/
structure Reduced (B : OBDD ord m) : Prop where
  no_redundant : ∀ u, B.lo u ≠ B.hi u
  no_duplicate : ∀ u w, B.var u = B.var w → B.lo u = B.lo w → B.hi u = B.hi w → u = w
  reachable : ∀ u, B.Reach (Sum.inl u)

/-- `B.Below k t`: `t` is a sink or a node whose variable has position at least `k`. -/
def Below (B : OBDD ord m) (k : ℕ) (t : Fin m ⊕ Bool) : Prop :=
  ∀ u, t = Sum.inl u → k ≤ (ord (B.var u) : ℕ)

theorem Eval.unique {B : OBDD ord m} {a : V → Bool} {t : Fin m ⊕ Bool} {b b' : Bool}
    (h : B.Eval a t b) (h' : B.Eval a t b') : b = b' := by
  induction h with
  | sink b => cases h'; rfl
  | node u b _ ih => cases h' with | node _ _ h2 => exact ih h2

theorem below_child {B : OBDD ord m} {k : ℕ} {u : Fin m} (hu : k ≤ (ord (B.var u) : ℕ))
    (c : Bool) : B.Below k (if c then B.hi u else B.lo u) := by
  intro w hw
  have h : ord (B.var u) < ord (B.var w) := by
    apply B.ordered
    cases c <;> simp_all
  have h' : (ord (B.var u) : ℕ) < (ord (B.var w) : ℕ) := h
  omega

/-- What happens below position `k` does not depend on the variables before position `k`. -/
theorem Eval.local {B : OBDD ord m} {k : ℕ} {a a' : V → Bool}
    (haa : ∀ v, k ≤ (ord v : ℕ) → a v = a' v) {t : Fin m ⊕ Bool} {b : Bool}
    (h : B.Eval a t b) (ht : B.Below k t) : B.Eval a' t b := by
  induction h with
  | sink b => exact Eval.sink b
  | node u b _ ih =>
    have hu := ht u rfl
    refine Eval.node u b ?_
    rw [← haa _ hu]
    exact ih (below_child hu _)

/-- Every input reaches, from `t`, a first node or sink at position at least `k`, and this place
is the same for all inputs that agree on the variables before position `k`. -/
theorem Eval.descend {B : OBDD ord m} (k : ℕ) {a : V → Bool} {t : Fin m ⊕ Bool} {b : Bool}
    (h : B.Eval a t b) :
    ∃ t', B.Below k t' ∧ ∀ a', (∀ v, (ord v : ℕ) < k → a' v = a v) →
      ∀ b', B.Eval a' t b' → B.Eval a' t' b' := by
  induction h with
  | sink b => exact ⟨Sum.inr b, (by intro u hu; cases hu), fun _ _ _ h => h⟩
  | node u b _ ih =>
    by_cases hu : k ≤ (ord (B.var u) : ℕ)
    · refine ⟨Sum.inl u, ?_, fun _ _ _ h => h⟩
      intro w hw
      cases hw
      exact hu
    · obtain ⟨t', ht', H⟩ := ih
      refine ⟨t', ht', fun a' ha' b' h' => ?_⟩
      cases h' with
      | node _ _ h2 =>
        rw [ha' _ (by omega)] at h2
        exact H a' ha' b' h2

/-- **Level bound.**  Let `v` be the variable at position `k = ord v`.  Suppose the inputs `p i`,
`i ∈ A`, have the following two properties, where only the values of `p i` on the variables before
position `k` matter:
* after fixing these values, the remaining function still depends on `v`;
* different `i` leave different remaining functions.

Then at least `A.card` nodes test `v`. -/
theorem level_bound {ι : Type*} [DecidableEq V] {B : OBDD ord m} {f : (V → Bool) → Bool}
    (hB : B.Computes f) (v : V) (A : Finset ι) (p : ι → V → Bool)
    (hdep : ∀ i ∈ A, ∃ b b' : V → Bool, (∀ w, ord w < ord v → b w = p i w) ∧
      (∀ w, ord w < ord v → b' w = p i w) ∧ (∀ w, ord v < ord w → b w = b' w) ∧ f b ≠ f b')
    (hdist : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∃ b b' : V → Bool, (∀ w, ord w < ord v → b w = p i w) ∧
      (∀ w, ord w < ord v → b' w = p j w) ∧ (∀ w, ord v ≤ ord w → b w = b' w) ∧ f b ≠ f b') :
    A.card ≤ (Finset.univ.filter fun u => B.var u = v).card := by
  have key : ∀ i, ∃ t', B.Below (ord v) t' ∧ ∀ a', (∀ w, ord w < ord v → a' w = p i w) →
      B.Eval a' t' (f a') := by
    intro i
    obtain ⟨t', h1, h2⟩ := (hB (p i)).descend (ord v : ℕ)
    exact ⟨t', h1, fun a' ha' => h2 a' (fun w hw => ha' w hw) _ (hB a')⟩
  choose T hT hE using key
  -- the place `T i` is a node that tests `v`
  have hnode : ∀ i ∈ A, ∃ u, T i = Sum.inl u ∧ B.var u = v := by
    intro i hi
    obtain ⟨b, b', hb, hb', hbb, hne⟩ := hdep i hi
    by_contra hcon
    push Not at hcon
    have hbelow : B.Below ((ord v : ℕ) + 1) (T i) := by
      intro u hu
      have h1 := hT i u hu
      have h2 : ord (B.var u) ≠ ord v := fun h => hcon u hu (ord.injective h)
      have h3 : (ord (B.var u) : ℕ) ≠ (ord v : ℕ) := fun h => h2 (Fin.ext h)
      omega
    exact hne (((hE i b hb).local (fun w hw => hbb w hw) hbelow).unique (hE i b' hb'))
  rcases A.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp
  have : Nonempty (Fin m) := ⟨(hnode i₀ hi₀).choose⟩
  choose! g hg hgv using hnode
  refine Finset.card_le_card_of_injOn g (fun i hi => by simpa using hgv i hi) ?_
  intro i hi j hj hij
  by_contra hne
  obtain ⟨b, b', hb, hb', hbb, hfne⟩ := hdist i hi j hj hne
  have hTT : T i = T j := by rw [hg i hi, hg j hj, hij]
  have h1 := (hE i b hb).local (a' := b') (fun w hw => hbb w hw) (hT i)
  rw [hTT] at h1
  exact hfne (h1.unique (hE j b' hb'))

/-- The nodes are counted by the variable they test. -/
theorem card_eq_sum [DecidableEq V] (B : OBDD ord m) :
    m = ∑ k : Fin n, (Finset.univ.filter fun u => B.var u = ord.symm k).card := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin m)))
    (t := (Finset.univ : Finset (Fin n))) (f := fun u => ord (B.var u)) (by simp)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  refine h.trans (Finset.sum_congr rfl fun k _ => ?_)
  congr 1
  ext u
  simp [Equiv.eq_symm_apply]

end OBDD

end MiddleBitOBDD
