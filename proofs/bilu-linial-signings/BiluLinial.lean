/-
The Bilu–Linial signing conjecture is false in every degree d ≥ 3.

Conjecture (Y. Bilu, N. Linial, Lifts, discrepancy and nearly optimal spectral gap,
Combinatorica 26 (2006), Conjecture 3.1): every d-regular graph has a signing of its edges
whose signed adjacency matrix has spectral radius at most 2√(d-1).

The counterexample for d = 3 is due to Z. Xu (arXiv:2609.15591v4), the extension to every
d ≥ 3 to J. Beiruty (arXiv:2611.37383v1).  The proof below follows Xu's argument (root responses,
triangle seeds, binary joins), carried out for q = d - 1 children instead of two.  Inverse matrices
and Schur complements are replaced by explicit solution vectors.  The last step, which makes the
graph regular, uses repeated doubling instead of Xu's leaf triples.
-/
module

public import Mathlib

@[expose] public section

open Finset Filter Topology

namespace BiluLinial

/-! ### The statement -/

/-- The signed adjacency matrix of `G` for the signing `σ` of its edges. -/
def signedAdj {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Sym2 V → ℤˣ) :
    Matrix V V ℝ :=
  Matrix.of fun u v => if G.Adj u v then (((σ s(u, v) : ℤˣ) : ℤ) : ℝ) else 0

/-- The Bilu–Linial conjecture in degree `d`: every finite simple `d`-regular graph has a signing
all of whose signed adjacency eigenvalues lie in `[-2√(d-1), 2√(d-1)]`. -/
def ConjectureInDegree (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree d →
      ∃ σ : Sym2 V → ℤˣ, ∀ μ : ℝ,
        Module.End.HasEigenvalue (Matrix.toLin' (signedAdj G σ)) μ →
          |μ| ≤ 2 * √((d : ℝ) - 1)

/-- The Bilu–Linial signing conjecture. -/
def Conjecture : Prop := ∀ d : ℕ, 2 ≤ d → ConjectureInDegree d

/-! ### Signed matrices, solution vectors and witnesses -/

section basics

variable {V : Type} [Fintype V]

/-- `A` is a signed adjacency matrix of `G`. -/
structure IsSigned (G : SimpleGraph V) (A : Matrix V V ℝ) : Prop where
  symm : ∀ u v, A u v = A v u
  sq : ∀ u v, G.Adj u v → A u v * A u v = 1
  zero : ∀ u v, ¬ G.Adj u v → A u v = 0

/-- The vector `(r - ε A) x`. -/
def app (r : ℝ) (A : Matrix V V ℝ) (ε : ℝ) (x : V → ℝ) (v : V) : ℝ :=
  r * x v - ε * ∑ u, A v u * x u

/-- The quadratic form of `r - ε A`. -/
def qf (r : ℝ) (A : Matrix V V ℝ) (ε : ℝ) (x : V → ℝ) : ℝ := ∑ v, x v * app r A ε x v

/-- Some eigenvalue of `A` lies outside `[-r, r]` (in the form of a test vector). -/
def Viol (r : ℝ) (A : Matrix V V ℝ) : Prop := ∃ ε x, ε * ε = 1 ∧ qf r A ε x < 0

/-- A test vector with nonpositive form that does not vanish at the root. -/
def Crit (r : ℝ) (A : Matrix V V ℝ) (o : V) : Prop :=
  ∃ ε x, ε * ε = 1 ∧ qf r A ε x ≤ 0 ∧ x o ≠ 0

open Classical in
/-- `x` solves `(r - ε A) x = e_o`; then `x o` is the root response. -/
def Sol (r : ℝ) (A : Matrix V V ℝ) (o : V) (ε : ℝ) (x : V → ℝ) : Prop :=
  ∀ v, app r A ε x v = if v = o then 1 else 0

open Classical in
/-- The degree, as a sum. -/
noncomputable def dg (G : SimpleGraph V) (v : V) : ℕ := ∑ u, if G.Adj v u then 1 else 0

/-- Connected, all degrees at most `q + 1`, root degree at most `q`. -/
structure Rooted (q : ℕ) (G : SimpleGraph V) (o : V) : Prop where
  conn : G.Connected
  deg : ∀ v, dg G v ≤ q + 1
  root : dg G o ≤ q

end basics

/-! ### Hanging copies of a rooted graph on a base graph -/

section attach

variable {I K V : Type}

/-- Copies of `T` (one for each `k : K`), the root of copy `k` joined to the vertex `att k`
of `B`. -/
def attach (B : SimpleGraph I) (T : SimpleGraph V) (o : V) (att : K → I) :
    SimpleGraph (I ⊕ K × V) where
  Adj a b := match a, b with
    | .inl i, .inl j => B.Adj i j
    | .inl i, .inr (k, v) => att k = i ∧ v = o
    | .inr (k, v), .inl i => att k = i ∧ v = o
    | .inr (k, v), .inr (l, w) => k = l ∧ T.Adj v w
  symm := ⟨by
    rintro (i | ⟨k, v⟩) (j | ⟨l, w⟩) h
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (i | ⟨k, v⟩) h
    · exact B.loopless.irrefl i h
    · exact T.loopless.irrefl v h.2⟩

variable (B : SimpleGraph I) (T : SimpleGraph V) (o : V) (att : K → I)

@[simp] lemma attach_ll (i j : I) : (attach B T o att).Adj (.inl i) (.inl j) ↔ B.Adj i j := Iff.rfl
@[simp] lemma attach_lr (i : I) (k : K) (v : V) :
    (attach B T o att).Adj (.inl i) (.inr (k, v)) ↔ att k = i ∧ v = o := Iff.rfl
@[simp] lemma attach_rl (i : I) (k : K) (v : V) :
    (attach B T o att).Adj (.inr (k, v)) (.inl i) ↔ att k = i ∧ v = o := Iff.rfl
@[simp] lemma attach_rr (k l : K) (v w : V) :
    (attach B T o att).Adj (.inr (k, v)) (.inr (l, w)) ↔ k = l ∧ T.Adj v w := Iff.rfl

lemma attach_connected (hB : B.Connected) (hT : T.Connected) :
    (attach B T o att).Connected := by
  obtain ⟨i0⟩ := hB.nonempty
  have hl : ∀ i, (attach B T o att).Reachable (.inl i0) (.inl i) := fun i =>
    (hB.preconnected i0 i).map ⟨Sum.inl, fun {a b} h => h⟩
  have hr : ∀ k v, (attach B T o att).Reachable (.inr (k, o)) (.inr (k, v)) := fun k v =>
    (hT.preconnected o v).map (G' := attach B T o att)
      ⟨fun w => Sum.inr (k, w), fun {a b} h => (attach_rr B T o att k k a b).2 ⟨rfl, h⟩⟩
  have h : ∀ a, (attach B T o att).Reachable (.inl i0) a := by
    rintro (i | ⟨k, v⟩)
    · exact hl i
    · refine (hl (att k)).trans (SimpleGraph.Reachable.trans ?_ (hr k v))
      exact SimpleGraph.Adj.reachable (by simp)
  have : Nonempty (I ⊕ K × V) := ⟨.inl i0⟩
  exact SimpleGraph.Connected.mk fun a b => (h a).symm.trans (h b)

variable [Fintype I] [Fintype K] [Fintype V]

open Classical in
lemma dg_attach_l (i : I) :
    dg (attach B T o att) (.inl i) = dg B i + ∑ k, if att k = i then 1 else 0 := by
  simp only [dg, Fintype.sum_sum_type, Fintype.sum_prod_type, attach_ll, attach_lr]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : att k = i <;> simp [h]

open Classical in
lemma dg_attach_r (k : K) (v : V) :
    dg (attach B T o att) (.inr (k, v)) = dg T v + if v = o then 1 else 0 := by
  simp only [dg, Fintype.sum_sum_type, Fintype.sum_prod_type, attach_rl, attach_rr]
  rw [add_comm]
  congr 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hl; simp [hl.symm]
    · simp
  · by_cases h : v = o <;> simp [h]

open Classical in
lemma rooted_attach {q : ℕ} (hT : Rooted q T o) (hB : B.Connected) (i0 : I)
    (h : ∀ i, (dg B i + ∑ k, if att k = i then 1 else 0) ≤ q + 1)
    (h0 : (dg B i0 + ∑ k, if att k = i0 then 1 else 0) ≤ q) :
    Rooted q (attach B T o att) (.inl i0) := by
  refine ⟨attach_connected B T o att hB hT.conn, ?_, ?_⟩
  · rintro (i | ⟨k, v⟩)
    · rw [dg_attach_l]; exact h i
    · rw [dg_attach_r]
      by_cases hv : v = o
      · subst hv; have := hT.root; simp; omega
      · have := hT.deg v; simp [hv]; omega
  · rw [dg_attach_l]; exact h0

/-- The part of a matrix belonging to copy `k`. -/
def copy (A : Matrix (I ⊕ K × V) (I ⊕ K × V) ℝ) (k : K) : Matrix V V ℝ :=
  fun v w => A (.inr (k, v)) (.inr (k, w))

variable {B T o att}
variable {A : Matrix (I ⊕ K × V) (I ⊕ K × V) ℝ}

omit [Fintype I] [Fintype K] [Fintype V] in
lemma copy_signed (hA : IsSigned (attach B T o att) A) (k : K) : IsSigned T (copy A k) :=
  ⟨fun _ _ => hA.symm _ _, fun _ _ h => hA.sq _ _ ⟨rfl, h⟩, fun _ _ h => hA.zero _ _ fun h' => h h'.2⟩

omit [Fintype I] [Fintype K] [Fintype V] in
lemma edge_sq (hA : IsSigned (attach B T o att) A) (k : K) :
    A (.inl (att k)) (.inr (k, o)) * A (.inl (att k)) (.inr (k, o)) = 1 :=
  hA.sq _ _ ⟨rfl, rfl⟩

open Classical in
/-- Block elimination: solutions on the copies extend values `y` on the base. -/
lemma elim {r ε : ℝ} (hε : ε * ε = 1) (hA : IsSigned (attach B T o att) A)
    (x : K → V → ℝ) (hx : ∀ k, Sol r (copy A k) o ε (x k)) (y : I → ℝ) :
    ∃ X : I ⊕ K × V → ℝ, (∀ i, X (.inl i) = y i) ∧
      (∀ k v, app r A ε X (.inr (k, v)) = 0) ∧
      ∀ i, app r A ε X (.inl i) = r * y i - ε * (∑ j, A (.inl i) (.inl j) * y j)
        - (∑ k, if att k = i then x k o else 0) * y i := by
  let a : K → ℝ := fun k => A (.inl (att k)) (.inr (k, o))
  have ha : ∀ k, a k * a k = 1 := edge_sq hA
  refine ⟨Sum.elim y fun p => ε * a p.1 * y (att p.1) * x p.1 p.2, fun i => rfl, ?_, ?_⟩
  · intro k v
    have h1 : ∑ i, A (.inr (k, v)) (.inl i) * y i = if v = o then a k * y (att k) else 0 := by
      rw [Finset.sum_eq_single (att k)]
      · by_cases hv : v = o
        · subst hv; simp [a, hA.symm (.inr (k, v))]
        · rw [hA.zero _ _ (by simp [hv])]; simp [hv]
      · intro i _ hi
        rw [hA.zero _ _ (by simp [hi.symm]), zero_mul]
      · simp
    have h2 : ∑ l, ∑ w, A (.inr (k, v)) (.inr (l, w)) * (ε * a l * y (att l) * x l w)
        = ε * a k * y (att k) * ∑ w, copy A k v w * x k w := by
      rw [Finset.sum_eq_single k]
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by simp only [copy]; ring
      · intro l _ hl
        refine Finset.sum_eq_zero fun w _ => ?_
        rw [hA.zero _ _ (by simp [hl.symm]), zero_mul]
      · simp
    have h3 := hx k v
    simp only [app] at h3
    simp only [app, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr]
    rw [h1, h2]
    have h4 : r * x k v - ε * ∑ w, copy A k v w * x k w = if v = o then 1 else 0 := h3
    by_cases hv : v = o
    · simp only [hv, ite_true] at h4 ⊢
      linear_combination (ε * a k * y (att k)) * h4
    · simp only [hv, ite_false] at h4 ⊢
      linear_combination (ε * a k * y (att k)) * h4
  · intro i
    have h2 : ∀ k, ∑ w, A (.inl i) (.inr (k, w)) * (ε * a k * y (att k) * x k w)
        = ε * ((if att k = i then x k o else 0) * y i) := by
      intro k
      rw [Finset.sum_eq_single o]
      · by_cases hk : att k = i
        · subst hk
          simp only [ite_true]
          linear_combination (ε * y (att k) * x k o) * ha k
        · rw [hA.zero _ _ (by simp [hk])]; simp [hk]
      · intro w _ hw
        rw [hA.zero _ _ (by simp [hw]), zero_mul]
      · simp
    simp only [app, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_congr rfl fun k _ => h2 k, ← Finset.mul_sum, ← Finset.sum_mul]
    linear_combination (-(∑ k, if att k = i then x k o else 0) * y i) * hε

open Classical in
/-- A vector on one copy, extended by the value `t` at the vertex where the copy hangs. -/
lemma qf_copy {r ε : ℝ} (hA : IsSigned (attach B T o att) A) (k : K) (x : V → ℝ) (t : ℝ) :
    ∃ X, qf r A ε X = qf r (copy A k) ε x + r * t ^ 2
      - 2 * ε * t * A (.inl (att k)) (.inr (k, o)) * x o := by
  refine ⟨Sum.elim (fun i => if i = att k then t else 0) fun p => if p.1 = k then x p.2 else 0, ?_⟩
  have h0 : A (.inl (att k)) (.inl (att k)) = 0 := hA.zero _ _ (by simp)
  have h1 : ∑ v, A (.inl (att k)) (.inr (k, v)) * x v = A (.inl (att k)) (.inr (k, o)) * x o := by
    rw [Finset.sum_eq_single o]
    · intro v _ hv; rw [hA.zero _ _ (by simp [hv]), zero_mul]
    · simp
  have h2 : ∑ v, x v * (A (.inr (k, v)) (.inl (att k)) * t)
      = A (.inl (att k)) (.inr (k, o)) * x o * t := by
    rw [← h1, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => by rw [hA.symm]; ring
  have e1 : ∀ a, ∑ b, A a b * (Sum.elim (fun i => if i = att k then t else 0)
      (fun p => if p.1 = k then x p.2 else 0) : I ⊕ K × V → ℝ) b
      = A a (.inl (att k)) * t + ∑ v, A a (.inr (k, v)) * x v := by
    intro a
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr]
    congr 1
    · simp
    · rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hl; simp [hl]
      · simp
  simp only [qf, app, e1]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_eq_single (att k) (by intro i _ hi; simp [hi]) (by simp),
    Finset.sum_eq_single k (by intro l _ hl; simp [hl]) (by simp)]
  simp only [ite_true, h0, h1]
  have e2 : ∑ v, x v * (r * x v - ε * (A (.inr (k, v)) (.inl (att k)) * t
      + ∑ w, A (.inr (k, v)) (.inr (k, w)) * x w))
      = ∑ v, x v * (r * x v - ε * ∑ w, copy A k v w * x w)
        - ε * ∑ v, x v * (A (.inr (k, v)) (.inl (att k)) * t) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by simp only [copy]; ring
  rw [e2, h2]
  ring

lemma viol_of_copy {r : ℝ} (hA : IsSigned (attach B T o att) A) (k : K)
    (h : Viol r (copy A k)) : Viol r A := by
  obtain ⟨ε, x, hε, hx⟩ := h
  obtain ⟨X, hX⟩ := qf_copy (r := r) (ε := ε) hA k x 0
  exact ⟨ε, X, hε, by rw [hX]; simpa using hx⟩

lemma viol_of_crit {r : ℝ} (hr : 0 < r) (hA : IsSigned (attach B T o att) A) (k : K)
    (h : Crit r (copy A k) o) : Viol r A := by
  obtain ⟨ε, x, hε, hx, hxo⟩ := h
  set a := A (.inl (att k)) (.inr (k, o)) with ha
  have ha2 : a * a = 1 := edge_sq hA k
  obtain ⟨X, hX⟩ := qf_copy (r := r) (ε := ε) hA k x (ε * a * x o / r)
  refine ⟨ε, X, hε, ?_⟩
  rw [hX, ← ha]
  have h1 : r * (ε * a * x o / r) ^ 2 - 2 * ε * (ε * a * x o / r) * a * x o = -(x o ^ 2 / r) := by
    field_simp
    linear_combination (-(a * a)) * hε - ha2
  have h2 : 0 < x o ^ 2 / r := by positivity
  linarith

end attach

/-! ### Trees -/

/-- There is a rooted graph (root degree at most `q`, all degrees at most `q + 1`) whose root
response is `t` for every signing and on both sides. -/
def TreeAt (q : ℕ) (r t : ℝ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (T : SimpleGraph V) (o : V), Rooted q T o ∧
    ∀ A, IsSigned T A → ∀ ε, ε * ε = 1 → ∃ x, Sol r A o ε x ∧ x o = t

lemma unit_connected : (⊥ : SimpleGraph Unit).Connected :=
  SimpleGraph.Connected.mk fun a b => by cases a; cases b; exact SimpleGraph.Reachable.refl _

lemma tree_zero (q : ℕ) {r : ℝ} (hr : r ≠ 0) : TreeAt q r r⁻¹ := by
  refine ⟨Unit, inferInstance, ⊥, (), ⟨unit_connected, ?_, ?_⟩, ?_⟩
  · intro v; simp [dg]
  · simp [dg]
  · intro A hA ε _
    refine ⟨fun _ => r⁻¹, ?_, rfl⟩
    intro v
    have h0 : A () () = 0 := hA.zero _ _ (by simp)
    simp [app, h0, hr]

lemma tree_succ {q : ℕ} {r t : ℝ} (h : TreeAt q r t) (hp : r - q * t ≠ 0) :
    TreeAt q r (r - q * t)⁻¹ := by
  obtain ⟨V, _, T, o, hT, hs⟩ := h
  refine ⟨Unit ⊕ Fin q × V, inferInstance, attach ⊥ T o (fun _ : Fin q => ()), .inl (),
    rooted_attach _ _ _ _ hT unit_connected () ?_ ?_, ?_⟩
  · intro i; simp [dg]
  · simp [dg]
  · intro A hA ε hε
    choose x hx hxo using fun k => hs (copy A k) (copy_signed hA k) ε hε
    obtain ⟨X, hX0, hX1, hX2⟩ := elim hε hA x hx (fun _ => (r - q * t)⁻¹)
    refine ⟨X, ?_, hX0 ()⟩
    rintro (⟨⟩ | ⟨k, v⟩)
    · have h0 : A (.inl ()) (.inl ()) = 0 := hA.zero _ _ (by simp)
      rw [hX2]
      simp only [hxo, h0, Finset.univ_unique, ite_true, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, zero_mul, mul_zero, sub_zero,
        PUnit.default_eq_unit]
      rw [← sub_mul, mul_inv_cancel₀ hp]
    · rw [hX1]; simp

lemma tree_all (q : ℕ) {s : ℝ} (hs : 0 < s) (hq : (q : ℝ) = s ^ 2) (h : ℕ) :
    TreeAt q (2 * s) (((h : ℝ) + 1) / ((h + 2) * s)) := by
  induction h with
  | zero =>
    have := tree_zero q (r := 2 * s) (by positivity)
    convert this using 1
    simp
  | succ h ih =>
    have e : 2 * s - q * (((h : ℝ) + 1) / ((h + 2) * s)) = s * (h + 3) / (h + 2) := by
      rw [hq]; field_simp; ring
    have := tree_succ ih (by rw [e]; positivity)
    convert this using 1
    rw [e]; push_cast; field_simp; ring

/-! ### Seeds: a triangle with a pendant root, filled up with trees -/

/-- There is a rooted graph such that every signing either has an eigenvalue outside `[-r, r]`
(or is critical at the root), or has the sum of its two root responses at least `c`. -/
def BigAt (q : ℕ) (r c : ℝ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (Q : SimpleGraph V) (o : V), Rooted q Q o ∧
    ∀ A, IsSigned Q A → Viol r A ∨ Crit r A o ∨
      ∃ x y, Sol r A o 1 x ∧ Sol r A o (-1) y ∧ c ≤ x o + y o

/-- Edges `01`, `12`, `13`, `23`: the root `0` hangs on the triangle `123`. -/
def seedAdj : Fin 4 → Fin 4 → Bool :=
  ![![false, true, false, false], ![true, false, true, true],
    ![false, true, false, true], ![false, true, true, false]]

def seedBase : SimpleGraph (Fin 4) where
  Adj i j := seedAdj i j = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

lemma seedBase_connected : seedBase.Connected := by
  have h1 : ∀ i, seedBase.Reachable 1 i := by
    intro i
    by_cases h : i = 1
    · subst h; exact SimpleGraph.Reachable.refl _
    · refine SimpleGraph.Adj.reachable ?_
      change seedAdj 1 i = true
      revert i; decide
  exact SimpleGraph.Connected.mk fun a b => (h1 a).symm.trans (h1 b)

/-- Number of trees hung on each vertex of the base. -/
def mult (n : ℕ) : Fin 4 → ℕ := ![n + 1, n, n + 1, n + 1]

lemma sum_att {R : Type} [Semiring R] (n : ℕ) (i : Fin 4) (c : R)
    [∀ k : (Σ j, Fin (mult n j)), Decidable (k.1 = i)] :
    (∑ k : (Σ j, Fin (mult n j)), if k.1 = i then c else 0) = (mult n i : R) * c := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

/-- The root response of the seed whose triangle has sign `τ`. -/
noncomputable def resp (n : ℕ) (r t τ : ℝ) : ℝ :=
  ((r - (n + 1) * t) - ((r - n * t) - 2 * ((r - (n + 1) * t) - τ)⁻¹)⁻¹)⁻¹

/-- The three pivots in `resp` do not vanish. -/
def Pivots (n : ℕ) (r t τ : ℝ) : Prop :=
  (r - (n + 1) * t) - τ ≠ 0 ∧ (r - n * t) - 2 * ((r - (n + 1) * t) - τ)⁻¹ ≠ 0 ∧
    (r - (n + 1) * t) - ((r - n * t) - 2 * ((r - (n + 1) * t) - τ)⁻¹)⁻¹ ≠ 0

lemma seed_big {n : ℕ} {r t : ℝ} (h : TreeAt (n + 2) r t) (h1 : Pivots n r t 1)
    (h2 : Pivots n r t (-1)) : BigAt (n + 2) r (resp n r t 1 + resp n r t (-1)) := by
  classical
  obtain ⟨V, _, T, o, hT, hs⟩ := h
  have hdg : ∀ i, dg seedBase i = (![1, 3, 2, 2] : Fin 4 → ℕ) i := by
    intro i
    simp only [dg, seedBase, Fin.sum_univ_four]
    fin_cases i <;> simp [seedAdj]
  refine ⟨Fin 4 ⊕ (Σ j, Fin (mult n j)) × V, inferInstance,
    attach seedBase T o Sigma.fst, .inl 0,
    rooted_attach _ _ _ _ hT seedBase_connected 0 ?_ ?_, ?_⟩
  · intro i
    rw [hdg, @sum_att ℕ _ n i 1 fun _ => Classical.propDecidable _]
    fin_cases i <;> simp [mult] <;> omega
  · rw [hdg, @sum_att ℕ _ n 0 1 fun _ => Classical.propDecidable _]
    simp [mult]; omega
  · intro A hA
    right; right
    set a := A (.inl 0) (.inl 1) with ha
    set b := A (.inl 1) (.inl 2) with hb
    set c := A (.inl 1) (.inl 3) with hc
    set d := A (.inl 2) (.inl 3) with hd
    have ha2 : a * a = 1 := hA.sq _ _ (by simp [seedBase, seedAdj])
    have hb2 : b * b = 1 := hA.sq _ _ (by simp [seedBase, seedAdj])
    have hc2 : c * c = 1 := hA.sq _ _ (by simp [seedBase, seedAdj])
    have hd2 : d * d = 1 := hA.sq _ _ (by simp [seedBase, seedAdj])
    have h00 : A (.inl 0) (.inl 0) = 0 := hA.zero _ _ (by simp)
    have h11 : A (.inl 1) (.inl 1) = 0 := hA.zero _ _ (by simp)
    have h22 : A (.inl 2) (.inl 2) = 0 := hA.zero _ _ (by simp)
    have h33 : A (.inl 3) (.inl 3) = 0 := hA.zero _ _ (by simp)
    have h02 : A (.inl 0) (.inl 2) = 0 := hA.zero _ _ (by simp [seedBase, seedAdj])
    have h03 : A (.inl 0) (.inl 3) = 0 := hA.zero _ _ (by simp [seedBase, seedAdj])
    have h20 : A (.inl 2) (.inl 0) = 0 := hA.zero _ _ (by simp [seedBase, seedAdj])
    have h30 : A (.inl 3) (.inl 0) = 0 := hA.zero _ _ (by simp [seedBase, seedAdj])
    have h10 : A (.inl 1) (.inl 0) = a := hA.symm _ _
    have h21 : A (.inl 2) (.inl 1) = b := hA.symm _ _
    have h31 : A (.inl 3) (.inl 1) = c := hA.symm _ _
    have h32 : A (.inl 3) (.inl 2) = d := hA.symm _ _
    have key : ∀ ε, ε * ε = 1 → Pivots n r t (ε * b * c * d) →
        ∃ x, Sol r A (.inl 0) ε x ∧ x (.inl 0) = resp n r t (ε * b * c * d) := by
      intro ε hε hp
      choose x hx hxo using fun k => hs (copy A k) (copy_signed hA k) ε hε
      obtain ⟨hp1, hp2, hp3⟩ := hp
      set τ := ε * b * c * d with hτ
      set α := r - (n + 1) * t with hα
      set β := r - n * t with hβ
      set ω := (α - τ)⁻¹ with hω
      set κ := (β - 2 * ω)⁻¹ with hκ
      set y0 := (α - κ)⁻¹ with hy0
      have e1 : (α - τ) * ω = 1 := mul_inv_cancel₀ hp1
      have e2 : (β - 2 * ω) * κ = 1 := mul_inv_cancel₀ hp2
      have e3 : (α - κ) * y0 = 1 := mul_inv_cancel₀ hp3
      set y1 := ε * a * κ * y0 with hy1
      obtain ⟨X, hX0, hX1, hX2⟩ := elim hε hA x hx ![y0, y1, ε * b * ω * y1, ε * c * ω * y1]
      refine ⟨X, ?_, by rw [hX0]; rfl⟩
      rintro (i | ⟨k, v⟩)
      · rw [hX2]
        simp only [hxo]
        rw [sum_att (R := ℝ) n i t]
        obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
          revert i; decide
        · rw [Fin.sum_univ_four, h00, h02, h03, ← ha]
          simp [mult]
          linear_combination e3 - y0 * κ * (a * a) * hε - y0 * κ * ha2 + y0 * hα
        · rw [Fin.sum_univ_four, h10, h11, ← hb, ← hc]
          simp [mult]
          linear_combination ε * a * y0 * e2
            - ω * y1 * ((b * b + c * c) * hε + hb2 + hc2)
        · rw [Fin.sum_univ_four, h20, h21, h22, ← hd]
          simp [mult]
          linear_combination ε * b * y1 * e1 + ε * ε * c * d * ω * y1 * hb2
        · rw [Fin.sum_univ_four, h30, h31, h32, h33]
          simp [mult]
          linear_combination ε * c * y1 * e1 + ε * ε * b * d * ω * y1 * hc2
      · rw [hX1]; simp
    have hτ : (b * c * d) * (b * c * d) = 1 := by
      linear_combination (c * c * (d * d)) * hb2 + (d * d) * hc2 + hd2
    rcases mul_self_eq_one_iff.mp hτ with hτ | hτ
    · obtain ⟨x, hx, hxo⟩ := key 1 (by norm_num) (by simpa [hτ] using h1)
      obtain ⟨y, hy, hyo⟩ := key (-1) (by norm_num) (by simpa [hτ] using h2)
      refine ⟨x, y, hx, hy, ?_⟩
      rw [hxo, hyo]; simp [hτ]
    · obtain ⟨x, hx, hxo⟩ := key 1 (by norm_num) (by simpa [hτ] using h2)
      obtain ⟨y, hy, hyo⟩ := key (-1) (by norm_num) (by simpa [hτ] using h1)
      refine ⟨x, y, hx, hy, ?_⟩
      rw [hxo, hyo]; simp [hτ, add_comm]

/-- In the limit of infinitely high trees the two root responses of a seed add up to more than
`2/√q`; hence the same holds for all sufficiently high trees. -/
lemma seed_exists (n : ℕ) {s : ℝ} (hs : 0 < s) (hq : (n : ℝ) + 2 = s ^ 2) :
    ∃ c, 2 / s < c ∧ BigAt (n + 2) (2 * s) c := by
  have hs1 : 1 < s := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hn : (n : ℝ) = s ^ 2 - 2 := by linarith
  -- the pivots at the limit `t = 1/s`
  have hα : 2 * s - (n + 1) * s⁻¹ = (s ^ 2 + 1) / s := by rw [hn]; field_simp; ring
  have hβ : 2 * s - n * s⁻¹ = (s ^ 2 + 2) / s := by rw [hn]; field_simp; ring
  have piv : ∀ τ : ℝ, τ * τ = 1 → Pivots n (2 * s) s⁻¹ τ ∧
      resp n (2 * s) s⁻¹ τ = s * (s ^ 4 + s ^ 2 + 2 - τ * (s ^ 3 + 2 * s)) /
        (s ^ 6 + s ^ 4 + 2 * s ^ 2 + 2 - τ * (s ^ 5 + 2 * s ^ 3 + 2 * s)) ∧
      0 < s ^ 6 + s ^ 4 + 2 * s ^ 2 + 2 - τ * (s ^ 5 + 2 * s ^ 3 + 2 * s) := by
    intro τ hτ
    have hs' : 0 < s - 1 := by linarith
    have p1 : 0 < s ^ 2 + 1 - τ * s := by
      rcases mul_self_eq_one_iff.mp hτ with rfl | rfl <;> nlinarith
    have p2 : 0 < s ^ 4 + s ^ 2 + 2 - τ * (s ^ 3 + 2 * s) := by
      rcases mul_self_eq_one_iff.mp hτ with rfl | rfl
      · have : s ^ 4 + s ^ 2 + 2 - 1 * (s ^ 3 + 2 * s) = s ^ 3 * (s - 1) + (s - 1) ^ 2 + 1 := by
          ring
        rw [this]; positivity
      · have : s ^ 4 + s ^ 2 + 2 - -1 * (s ^ 3 + 2 * s) = s ^ 4 + s ^ 2 + 2 + s ^ 3 + 2 * s := by
          ring
        rw [this]; positivity
    have p3 : 0 < s ^ 6 + s ^ 4 + 2 * s ^ 2 + 2 - τ * (s ^ 5 + 2 * s ^ 3 + 2 * s) := by
      rcases mul_self_eq_one_iff.mp hτ with rfl | rfl
      · have : s ^ 6 + s ^ 4 + 2 * s ^ 2 + 2 - 1 * (s ^ 5 + 2 * s ^ 3 + 2 * s)
            = s ^ 5 * (s - 1) + s ^ 2 * (s - 1) ^ 2 + (s - 1) ^ 2 + 1 := by ring
        rw [this]; positivity
      · have : s ^ 6 + s ^ 4 + 2 * s ^ 2 + 2 - -1 * (s ^ 5 + 2 * s ^ 3 + 2 * s)
            = s ^ 6 + s ^ 4 + 2 * s ^ 2 + 2 + (s ^ 5 + 2 * s ^ 3 + 2 * s) := by ring
        rw [this]; positivity
    have q1 : 2 * s - (n + 1) * s⁻¹ - τ = (s ^ 2 + 1 - τ * s) / s := by
      rw [hα]; field_simp
    have q2 : 2 * s - n * s⁻¹ - 2 * (2 * s - (n + 1) * s⁻¹ - τ)⁻¹
        = (s ^ 4 + s ^ 2 + 2 - τ * (s ^ 3 + 2 * s)) / (s * (s ^ 2 + 1 - τ * s)) := by
      rw [q1, hβ, inv_div, ← mul_div_assoc, div_sub_div _ _ hs.ne' p1.ne']
      congr 1; ring
    have q3 : 2 * s - (n + 1) * s⁻¹ - (2 * s - n * s⁻¹ - 2 * (2 * s - (n + 1) * s⁻¹ - τ)⁻¹)⁻¹
        = (s ^ 6 + s ^ 4 + 2 * s ^ 2 + 2 - τ * (s ^ 5 + 2 * s ^ 3 + 2 * s)) /
          (s * (s ^ 4 + s ^ 2 + 2 - τ * (s ^ 3 + 2 * s))) := by
      rw [q2, hα, inv_div, div_sub_div _ _ hs.ne' p2.ne']
      congr 1; ring
    refine ⟨⟨?_, ?_, ?_⟩, ?_, p3⟩
    · rw [q1]; positivity
    · rw [q2]; positivity
    · rw [q3]; positivity
    · rw [resp, q3, inv_div]
  obtain ⟨⟨a1, a2, a3⟩, ar, ap⟩ := piv 1 (by norm_num)
  obtain ⟨⟨b1, b2, b3⟩, br, bp⟩ := piv (-1) (by norm_num)
  have big : 2 / s < resp n (2 * s) s⁻¹ 1 + resp n (2 * s) s⁻¹ (-1) := by
    rw [ar, br, div_add_div _ _ ap.ne' bp.ne', div_lt_div_iff₀ hs (mul_pos ap bp)]
    have h2 : 2 ≤ s ^ 2 := by rw [← hq]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have : 0 < s ^ 4 - 2 := by nlinarith
    linarith [show (s * (s ^ 4 + s ^ 2 + 2 - 1 * (s ^ 3 + 2 * s)) *
          (s ^ 6 + s ^ 4 + 2 * s ^ 2 + 2 - -1 * (s ^ 5 + 2 * s ^ 3 + 2 * s)) +
        (s ^ 6 + s ^ 4 + 2 * s ^ 2 + 2 - 1 * (s ^ 5 + 2 * s ^ 3 + 2 * s)) *
          (s * (s ^ 4 + s ^ 2 + 2 - -1 * (s ^ 3 + 2 * s)))) * s
        - 2 * ((s ^ 6 + s ^ 4 + 2 * s ^ 2 + 2 - 1 * (s ^ 5 + 2 * s ^ 3 + 2 * s)) *
          (s ^ 6 + s ^ 4 + 2 * s ^ 2 + 2 - -1 * (s ^ 5 + 2 * s ^ 3 + 2 * s)))
        = 4 * (s ^ 4 - 2) by ring]
  -- continuity at `t = 1/s`
  have c1 : ∀ τ, ContinuousAt (fun t : ℝ => 2 * s - (n + 1) * t - τ) s⁻¹ := fun τ => by fun_prop
  have c2 : ∀ τ, 2 * s - (n + 1) * s⁻¹ - τ ≠ 0 →
      ContinuousAt (fun t : ℝ => 2 * s - n * t - 2 * (2 * s - (n + 1) * t - τ)⁻¹) s⁻¹ :=
    fun τ h => (by fun_prop : ContinuousAt (fun t : ℝ => 2 * s - n * t) s⁻¹).sub
      (continuousAt_const.mul ((c1 τ).inv₀ h))
  have c3 : ∀ τ, 2 * s - (n + 1) * s⁻¹ - τ ≠ 0 →
      2 * s - n * s⁻¹ - 2 * (2 * s - (n + 1) * s⁻¹ - τ)⁻¹ ≠ 0 →
      ContinuousAt (fun t : ℝ => 2 * s - (n + 1) * t -
        (2 * s - n * t - 2 * (2 * s - (n + 1) * t - τ)⁻¹)⁻¹) s⁻¹ :=
    fun τ h h' => (by fun_prop : ContinuousAt (fun t : ℝ => 2 * s - (n + 1) * t) s⁻¹).sub
      ((c2 τ h).inv₀ h')
  have c4 : ContinuousAt (fun t : ℝ => resp n (2 * s) t 1 + resp n (2 * s) t (-1)) s⁻¹ :=
    ((c3 1 a1 a2).inv₀ a3).add ((c3 (-1) b1 b2).inv₀ b3)
  have lim : Tendsto (fun h : ℕ => ((h : ℝ) + 1) / ((h + 2) * s)) atTop (𝓝 s⁻¹) := by
    have h1 : Tendsto (fun h : ℕ => (1 - 1 / ((h : ℝ) + 2)) * s⁻¹) atTop (𝓝 ((1 - 0) * s⁻¹)) := by
      refine Tendsto.mul_const _ (tendsto_const_nhds.sub ?_)
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun h => ?_
      simp only [Function.comp_apply]; push_cast; ring_nf
    rw [sub_zero, one_mul] at h1
    refine h1.congr fun h => ?_
    field_simp; ring
  have ev := (((c1 1).eventually_ne a1).and (((c2 1 a1).eventually_ne a2).and
    ((c3 1 a1 a2).eventually_ne a3))).and
    ((((c1 (-1)).eventually_ne b1).and (((c2 (-1) b1).eventually_ne b2).and
    ((c3 (-1) b1 b2).eventually_ne b3))).and (c4.eventually (lt_mem_nhds big)))
  obtain ⟨h, h1, h2, h3⟩ := (lim.eventually ev).exists
  have T := tree_all (n + 2) hs (by push_cast; exact hq) h
  exact ⟨_, h3, seed_big T h1 h2⟩

/-! ### Joining `q` copies: the sum of the responses grows until it is impossible -/

/-- Every signing has an eigenvalue outside `[-r, r]`, or is critical at the root. -/
def DeadAt (q : ℕ) (r : ℝ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (Q : SimpleGraph V) (o : V), Rooted q Q o ∧
    ∀ A, IsSigned Q A → Viol r A ∨ Crit r A o

lemma join {q : ℕ} {r c : ℝ} (hr : 0 < r) (h : BigAt q r c) :
    ∃ (V : Type) (_ : Fintype V) (Q : SimpleGraph V) (o : V), Rooted q Q o ∧
      ∀ A, IsSigned Q A → Viol r A ∨ Crit r A o ∨
        ∃ x y, Sol r A o 1 x ∧ Sol r A o (-1) y ∧ 0 < 2 * r - q * c ∧
          4 / (2 * r - q * c) ≤ x o + y o := by
  classical
  obtain ⟨V, _, Q, o, hQ, hs⟩ := h
  refine ⟨Unit ⊕ Fin q × V, inferInstance, attach ⊥ Q o (fun _ : Fin q => ()), .inl (),
    rooted_attach _ _ _ _ hQ unit_connected () ?_ ?_, ?_⟩
  · intro i; simp [dg]
  · simp [dg]
  intro A hA
  by_cases h1 : ∃ k, Viol r (copy A k)
  · obtain ⟨k, hk⟩ := h1; exact Or.inl (viol_of_copy hA k hk)
  by_cases h2 : ∃ k, Crit r (copy A k) o
  · obtain ⟨k, hk⟩ := h2; exact Or.inl (viol_of_crit hr hA k hk)
  push Not at h1 h2
  choose x y hx hy hxy using fun k =>
    ((hs (copy A k) (copy_signed hA k)).resolve_left (h1 k)).resolve_left (h2 k)
  have h0 : A (.inl ()) (.inl ()) = 0 := hA.zero _ _ (by simp)
  -- one side: critical, or a solution with root value `1/p`
  have side : ∀ ε, ε * ε = 1 → ∀ z : Fin q → V → ℝ, (∀ k, Sol r (copy A k) o ε (z k)) →
      Crit r A (.inl ()) ∨ 0 < r - ∑ k, z k o ∧
        ∃ X, Sol r A (.inl ()) ε X ∧ X (.inl ()) = (r - ∑ k, z k o)⁻¹ := by
    intro ε hε z hz
    by_cases hp : 0 < r - ∑ k, z k o
    · refine Or.inr ⟨hp, ?_⟩
      obtain ⟨X, hX0, hX1, hX2⟩ := elim hε hA z hz (fun _ => (r - ∑ k, z k o)⁻¹)
      refine ⟨X, ?_, hX0 ()⟩
      rintro (⟨⟩ | ⟨k, v⟩)
      · rw [hX2]
        simp only [h0, Finset.univ_unique, ite_true, Finset.sum_const, zero_mul, mul_zero, sub_zero,
          PUnit.default_eq_unit, smul_zero]
        rw [← sub_mul, mul_inv_cancel₀ hp.ne']
      · rw [hX1]; simp
    · left
      obtain ⟨X, hX0, hX1, hX2⟩ := elim hε hA z hz (fun _ => 1)
      refine ⟨ε, X, hε, ?_, by rw [hX0]; exact one_ne_zero⟩
      simp only [qf, Fintype.sum_sum_type, hX0, Fintype.sum_prod_type, hX1, hX2]
      simp [h0]
      linarith
  rcases side 1 (by norm_num) x hx with h | ⟨hp, X, hX, hX0⟩
  · exact Or.inr (Or.inl h)
  rcases side (-1) (by norm_num) y hy with h | ⟨hm, Y, hY, hY0⟩
  · exact Or.inr (Or.inl h)
  refine Or.inr (Or.inr ⟨X, Y, hX, hY, ?_⟩)
  have hsum : (q : ℝ) * c ≤ ∑ k, x k o + ∑ k, y k o := by
    rw [← Finset.sum_add_distrib]
    calc (q : ℝ) * c = ∑ _k : Fin q, c := by simp
      _ ≤ _ := Finset.sum_le_sum fun k _ => hxy k
  set p := r - ∑ k, x k o with hpdef
  set m := r - ∑ k, y k o with hmdef
  have hle : p + m ≤ 2 * r - q * c := by linarith
  have hpos : 0 < 2 * r - q * c := by linarith
  refine ⟨hpos, ?_⟩
  rw [hX0, hY0]
  calc 4 / (2 * r - q * c) ≤ 4 / (p + m) := by gcongr
    _ ≤ p⁻¹ + m⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div, div_add_div _ _ hp.ne' hm.ne',
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (p - m)]

/-- Iterating `join`: with `c = (2/s)(1 + δ)` the number `1/δ` drops by one in each step. -/
lemma dead {q : ℕ} {s : ℝ} (hs : 0 < s) (hq : (q : ℝ) = s ^ 2) (N : ℕ) :
    ∀ δ : ℝ, 0 < δ → 1 / δ ≤ N → BigAt q (2 * s) (2 / s * (1 + δ)) → DeadAt q (2 * s) := by
  induction N with
  | zero =>
    intro δ hδ h
    have : 0 < 1 / δ := by positivity
    simp at h; simp at this; linarith
  | succ N ih =>
    intro δ hδ h hB
    obtain ⟨V, i, Q, o, hQ, hj⟩ := join (by positivity : 0 < 2 * s) hB
    have e : 2 * (2 * s) - q * (2 / s * (1 + δ)) = 2 * s * (1 - δ) := by
      rw [hq]; field_simp; ring
    rw [e] at hj
    by_cases h1 : δ < 1
    · have h1' : 0 < 1 - δ := by linarith
      refine ih (δ / (1 - δ)) (by positivity) ?_ ⟨V, i, Q, o, hQ, fun A hA => ?_⟩
      · have : 1 / (δ / (1 - δ)) = 1 / δ - 1 := by field_simp
        rw [this]; push_cast at h; linarith
      · rcases hj A hA with h | h | ⟨x, y, hx, hy, _, hc⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · refine Or.inr (Or.inr ⟨x, y, hx, hy, le_trans (le_of_eq ?_) hc⟩)
          field_simp; ring
    · refine ⟨V, i, Q, o, hQ, fun A hA => ?_⟩
      rcases hj A hA with h | h | ⟨x, y, hx, hy, hc, _⟩
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        have : 2 * s * (1 - δ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
        linarith

/-- A finite connected graph of maximum degree at most `d` all of whose signings have an
eigenvalue outside `[-r, r]`. -/
def CoreAt (k d : ℕ) (r : ℝ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.Connected ∧
    (∀ v, k ≤ dg G v ∧ dg G v ≤ d) ∧ ∀ A, IsSigned G A → Viol r A

lemma core_of_dead {q : ℕ} {r : ℝ} (hr : 0 < r) (h : DeadAt q r) : CoreAt 0 (q + 1) r := by
  classical
  obtain ⟨V, _, Q, o, hQ, hs⟩ := h
  refine ⟨Unit ⊕ Unit × V, inferInstance, attach ⊥ Q o (fun _ : Unit => ()),
    attach_connected _ _ _ _ unit_connected hQ.conn, ?_, ?_⟩
  · rintro (i | ⟨k, v⟩)
    · rw [dg_attach_l]; simp [dg]
    · rw [dg_attach_r]
      refine ⟨Nat.zero_le _, ?_⟩
      by_cases hv : v = o
      · subst hv; have := hQ.root; simp; omega
      · have := hQ.deg v; simp [hv]; omega
  · intro A hA
    rcases hs (copy A ()) (copy_signed hA ()) with h | h
    · exact viol_of_copy hA () h
    · exact viol_of_crit hr hA () h

/-! ### Making the graph regular -/

section double
variable {V : Type} [Fintype V]

/-- Two copies of `G`, the two copies of `v` joined when `P v`. -/
def double (G : SimpleGraph V) (P : V → Prop) : SimpleGraph (V ⊕ V) where
  Adj a b := match a, b with
    | .inl u, .inl v => G.Adj u v
    | .inr u, .inr v => G.Adj u v
    | .inl u, .inr v => u = v ∧ P u
    | .inr u, .inl v => v = u ∧ P u
  symm := ⟨by
    rintro (u | u) (v | v) h
    · exact G.adj_symm h
    · exact ⟨h.1, h.1 ▸ h.2⟩
    · exact ⟨h.1, h.1 ▸ h.2⟩
    · exact G.adj_symm h⟩
  loopless := ⟨by
    rintro (u | u) h
    · exact G.loopless.irrefl u h
    · exact G.loopless.irrefl u h⟩

open Classical in
lemma dg_double (G : SimpleGraph V) (P : V → Prop) (v : V) :
    dg (double G P) (.inl v) = dg G v + (if P v then 1 else 0) ∧
    dg (double G P) (.inr v) = dg G v + (if P v then 1 else 0) := by
  constructor
  · simp only [dg, Fintype.sum_sum_type]
    congr 1
    rw [Finset.sum_eq_single v]
    · exact if_congr (by simp [double]) rfl rfl
    · intro w _ hw; exact ite_eq_right fun h => hw h.1.symm
    · simp
  · simp only [dg, Fintype.sum_sum_type]
    rw [add_comm]
    congr 1
    rw [Finset.sum_eq_single v]
    · exact if_congr (by simp [double]) rfl rfl
    · intro w _ hw; exact ite_eq_right fun h => hw h.1
    · simp

omit [Fintype V] in
lemma double_connected {G : SimpleGraph V} {P : V → Prop} (hG : G.Connected) {v0 : V}
    (h0 : P v0) : (double G P).Connected := by
  have hl : ∀ v, (double G P).Reachable (.inl v0) (.inl v) := fun v =>
    (hG.preconnected v0 v).map (G' := double G P) ⟨Sum.inl, fun {a b} h => h⟩
  have hr : ∀ v, (double G P).Reachable (.inr v0) (.inr v) := fun v =>
    (hG.preconnected v0 v).map (G' := double G P) ⟨Sum.inr, fun {a b} h => h⟩
  have hc : (double G P).Reachable (.inl v0) (.inr v0) :=
    SimpleGraph.Adj.reachable (show v0 = v0 ∧ P v0 from ⟨rfl, h0⟩)
  have h : ∀ a, (double G P).Reachable (.inl v0) a := by
    rintro (v | v)
    · exact hl v
    · exact hc.trans (hr v)
  have : Nonempty (V ⊕ V) := ⟨.inl v0⟩
  exact SimpleGraph.Connected.mk fun a b => (h a).symm.trans (h b)

lemma double_viol {G : SimpleGraph V} {P : V → Prop} {r : ℝ}
    (hG : ∀ A, IsSigned G A → Viol r A) (A : Matrix (V ⊕ V) (V ⊕ V) ℝ)
    (hA : IsSigned (double G P) A) : Viol r A := by
  obtain ⟨ε, x, hε, hx⟩ := hG (fun u v => A (.inl u) (.inl v))
    ⟨fun _ _ => hA.symm _ _, fun _ _ h => hA.sq _ _ h, fun _ _ h => hA.zero _ _ h⟩
  refine ⟨ε, Sum.elim x 0, hε, ?_⟩
  simpa [qf, app, Fintype.sum_sum_type] using hx

end double

/-- The regular graph. -/
lemma regular {d : ℕ} {r : ℝ} (m : ℕ) : ∀ k, k + m = d → CoreAt k d r → CoreAt d d r := by
  induction m with
  | zero => intro k hk h; rw [add_zero] at hk; rwa [hk] at h
  | succ m ih =>
    intro k hk ⟨V, i, G, hG, hd, hs⟩
    by_cases h : ∃ v, dg G v < d
    · obtain ⟨v0, h0⟩ := h
      refine ih (k + 1) (by omega) ⟨V ⊕ V, inferInstance, double G (fun v => dg G v < d),
        double_connected hG h0, ?_, double_viol hs⟩
      have key : ∀ v, k + 1 ≤ dg G v + (if dg G v < d then 1 else 0) ∧
          dg G v + (if dg G v < d then 1 else 0) ≤ d := by
        intro v
        have := hd v
        split_ifs <;> omega
      rintro (v | v)
      · have := (dg_double G (fun v => dg G v < d) v).1
        rw [this]; convert key v
      · have := (dg_double G (fun v => dg G v < d) v).2
        rw [this]; convert key v
    · push Not at h
      exact ⟨V, i, G, hG, fun v => ⟨h v, (hd v).2⟩, hs⟩

/-! ### Back to eigenvalues -/

section final
variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma unit_sq (u : ℤˣ) : (((u : ℤˣ) : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

omit [DecidableEq V] [Fintype V] in
lemma signedAdj_isSigned (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Sym2 V → ℤˣ) :
    IsSigned G (signedAdj G σ) := by
  refine ⟨fun u v => ?_, fun u v h => ?_, fun u v h => ?_⟩
  · simp only [signedAdj, Matrix.of_apply, G.adj_comm u v, Sym2.eq_swap (a := u) (b := v)]
  · simp only [signedAdj, Matrix.of_apply, h, ite_true]; exact unit_sq _
  · simp [signedAdj, h]

/-- A test vector outside the interval gives an eigenvalue outside the interval. -/
lemma eigenvalue_of_viol {A : Matrix V V ℝ} (hA : ∀ u v, A u v = A v u) {r : ℝ}
    (h : Viol r A) : ∃ μ, Module.End.HasEigenvalue (Matrix.toLin' A) μ ∧ r < |μ| := by
  by_contra hc
  push Not at hc
  obtain ⟨ε, x, hε, hx⟩ := h
  have hεabs : |ε| = 1 := by
    rcases mul_self_eq_one_iff.mp hε with rfl | rfl <;> simp
  let M : Matrix V V ℝ := r • (1 : Matrix V V ℝ) - ε • A
  have hM : M.IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j => ?_
    simp [M, hA i j, Matrix.one_apply, eq_comm]
  have hmul : ∀ y : V → ℝ, M.mulVec y = r • y - ε • A.mulVec y := by
    intro y
    simp [M, Matrix.sub_mulVec, Matrix.smul_mulVec]
  have hpos : M.PosSemidef := by
    rw [hM.posSemidef_iff_eigenvalues_nonneg]
    intro i
    set lam := hM.eigenvalues i with hlam
    let w : V → ℝ := ⇑(hM.eigenvectorBasis i)
    have hw0 : w ≠ 0 := by
      intro h0
      have := hM.eigenvectorBasis.orthonormal.ne_zero i
      exact this (by ext v; exact congrFun h0 v)
    have hw : M.mulVec w = lam • w := hM.mulVec_eigenvectorBasis i
    have hAw : A.mulVec w = (ε * (r - lam)) • w := by
      rw [hmul] at hw
      ext v
      have := congrFun hw v
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      linear_combination (-ε) * this - (A.mulVec w v) * hε
    have hev : Module.End.HasEigenvalue (Matrix.toLin' A) (ε * (r - lam)) :=
      Module.End.hasEigenvalue_of_hasEigenvector (x := w)
        ⟨Module.End.mem_eigenspace_iff.mpr (by rw [Matrix.toLin'_apply]; exact hAw), hw0⟩
    have := hc _ hev
    rw [abs_mul, hεabs, one_mul] at this
    have := le_of_abs_le this
    simp only [Pi.zero_apply]
    linarith
  have h1 := hpos.dotProduct_mulVec_nonneg x
  have h2 : star x ⬝ᵥ M.mulVec x = qf r A ε x := by
    rw [hmul]
    simp [dotProduct, qf, app, Matrix.mulVec]
  linarith

/-- An eigenvalue of a signed adjacency matrix of a `d`-regular graph is at most `d` in size. -/
lemma eigenvalue_le (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hG : G.IsRegularOfDegree d) (σ : Sym2 V → ℤˣ) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (signedAdj G σ)) μ) : |μ| ≤ d := by
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  have hx0 : x ≠ 0 := hx.2
  have hne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hx0 (Subsingleton.elim _ _)
  obtain ⟨v, -, hv⟩ := Finset.exists_max_image univ (fun v => |x v|) univ_nonempty
  have hv0 : 0 < |x v| := by
    obtain ⟨w, hw⟩ := Function.ne_iff.mp hx0
    exact lt_of_lt_of_le (abs_pos.mpr hw) (hv w (mem_univ _))
  have he : ∑ u, signedAdj G σ v u * x u = μ * x v := by
    have := congrFun (Module.End.mem_eigenspace_iff.mp hx.1) v
    simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using this
  have hb : ∀ u, |signedAdj G σ v u * x u| ≤ (if G.Adj v u then 1 else 0) * |x v| := by
    intro u
    rw [abs_mul]
    by_cases h : G.Adj v u
    · have h1 : |signedAdj G σ v u| = 1 := by
        rcases mul_self_eq_one_iff.mp ((signedAdj_isSigned G σ).sq v u h) with h | h <;> simp [h]
      rw [h1]; simpa [h] using hv u (mem_univ _)
    · simp [signedAdj, h]
  have hd : ∑ u, (if G.Adj v u then (1 : ℝ) else 0) = d := by
    rw [Finset.sum_boole, ← hG v, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 2
    ext u; simp
  have : |μ| * |x v| ≤ d * |x v| := by
    rw [← abs_mul, ← he, ← hd, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => hb u)
  exact le_of_mul_le_mul_right this hv0

end final

/-- For every `d ≥ 3` there is a finite connected simple `d`-regular graph such that every signing
of its edges has a signed adjacency eigenvalue outside `[-2√(d-1), 2√(d-1)]`. -/
theorem counterexample (d : ℕ) (hd : 3 ≤ d) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree d ∧
        ∀ σ : Sym2 V → ℤˣ, ∃ μ : ℝ,
          Module.End.HasEigenvalue (Matrix.toLin' (signedAdj G σ)) μ ∧
            2 * √((d : ℝ) - 1) < |μ| := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 3 := ⟨d - 3, by omega⟩
  set s := √(((n + 3 : ℕ) : ℝ) - 1) with hsdef
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs2 : (n : ℝ) + 2 = s ^ 2 := by
    rw [hsdef, Real.sq_sqrt (by push_cast; linarith)]; push_cast; ring
  have hs : 0 < s := Real.sqrt_pos.mpr (by push_cast; linarith)
  obtain ⟨c, hc, hB⟩ := seed_exists n hs hs2
  have hδ : 0 < c * s / 2 - 1 := by
    have := (div_lt_iff₀ hs).mp hc
    linarith
  have hB' : BigAt (n + 2) (2 * s) (2 / s * (1 + (c * s / 2 - 1))) := by
    convert hB using 1; field_simp; ring
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / (c * s / 2 - 1))
  have hD := dead hs (by push_cast; exact hs2) N _ hδ hN hB'
  obtain ⟨V, i, G, hG, hdeg, hv⟩ :=
    regular (d := n + 3) (n + 3) 0 (by omega) (core_of_dead (by positivity) hD)
  refine ⟨V, i, inferInstance, G, inferInstance, hG, ?_, fun σ => ?_⟩
  · intro v
    have h1 : dg G v = n + 3 := le_antisymm (hdeg v).2 (hdeg v).1
    rw [← h1, dg, Finset.sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree, Nat.cast_id]
    congr 1
    ext u; simp
  · have hS := signedAdj_isSigned G σ
    exact eigenvalue_of_viol hS.symm (hv _ hS)

/-- The Bilu–Linial conjecture fails in every degree `d ≥ 3`. -/
theorem not_conjectureInDegree (d : ℕ) (hd : 3 ≤ d) : ¬ ConjectureInDegree d := by
  intro h
  obtain ⟨V, _, _, G, _, -, hG, hσ⟩ := counterexample d hd
  obtain ⟨σ, hs⟩ := h V G hG
  obtain ⟨μ, hμ, hlt⟩ := hσ σ
  exact absurd (hs μ hμ) (not_le.mpr hlt)

/-- In degree 2 it holds, for a trivial reason. -/
theorem conjectureInDegree_two : ConjectureInDegree 2 := by
  intro V _ _ G _ hG
  refine ⟨fun _ => 1, fun μ hμ => (eigenvalue_le G hG _ hμ).trans (le_of_eq ?_)⟩
  norm_num

/-- For `d ≥ 2` the conjecture holds in degree `d` only when `d = 2`. -/
theorem conjectureInDegree_iff (d : ℕ) (hd : 2 ≤ d) : ConjectureInDegree d ↔ d = 2 := by
  constructor
  · intro h
    by_contra h2
    exact not_conjectureInDegree d (by omega) h
  · rintro rfl; exact conjectureInDegree_two

/-- **The Bilu–Linial signing conjecture is false.** -/
theorem not_conjecture : ¬ Conjecture := fun h =>
  not_conjectureInDegree 3 le_rfl (h 3 (by norm_num))

end BiluLinial
