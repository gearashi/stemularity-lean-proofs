module

public import Mathlib

@[expose] public section

/-!
# The Lee-metric Rips complex of the 7 x 7 torus grid is homotopy equivalent to the torus

Question (TheoremDB P2510): on `(ℤ/7)²`, give each coordinate its circular distance and use their
sum as the Lee metric. Let `Y` be the clique complex joining two vertices when their Lee distance is
at most 2. Is `Y` homotopy equivalent to the 2-torus?

Answer: yes (`leeRips_seven`), and the same proof works on `(ℤ/n)²` for every `n ≥ 7`
(`leeRips_homotopyEquiv_torus`).

The statement uses Mathlib's `SimpleGraph`, `AbstractSimplicialComplex`,
`Geometry.SimplicialComplex`, `ContinuousMap.HomotopyEquiv` and `Circle`.

Proof, with explicit maps and no nerve theorem. Points of `|Y|` are weights `p` on the grid points.
* `toTorus : |Y| → T` sends `p` to its barycentre. It is well defined because a clique has diameter
  at most 2 and `n > 6`, so a clique lifts to the plane in one way up to translation.
* `ofTorus : T → |Y|` is bilinear interpolation: a point of a unit square gets weights on its four
  corners. The corners form a clique, and the barycentre gives the point back, so
  `toTorus ∘ ofTorus = id`.
* `push : |Y| → |Y|` takes the common weight of each pair `w + e`, `w - e` and puts it on the
  midpoint `w`. It moves every point inside one simplex, so `push ≃ id`. Afterwards the support lies
  in a unit square, so `ofTorus ∘ toTorus ∘ push` and `push` also share a simplex, and they are
  homotopic along straight lines. Hence `ofTorus ∘ toTorus ≃ id`.
-/

set_option autoImplicit false
open scoped unitInterval
noncomputable section

/-! ### The statement -/

/-- Circular distance of two residues `a`, `b` modulo `n`: `min(|a - b|, n - |a - b|)`,
computed with the representatives `0, ..., n - 1`. -/
def circDist {n : ℕ} (a b : ZMod n) : ℕ :=
  min ((a.val : ℤ) - b.val).natAbs (n - ((a.val : ℤ) - b.val).natAbs)

/-- Lee distance on `(ℤ/n)²`: the sum of the two circular distances. -/
def leeDist {n : ℕ} (u v : ZMod n × ZMod n) : ℕ := circDist u.1 v.1 + circDist u.2 v.2

/-- The graph on `(ℤ/n)²` joining two different points when their Lee distance is at most `k`. -/
def leeGraph (n k : ℕ) : SimpleGraph (ZMod n × ZMod n) :=
  SimpleGraph.fromRel fun u v => leeDist u v ≤ k

/-- The clique complex of a graph: its faces are the nonempty finite cliques. -/
def cliqueComplex {W : Type*} (G : SimpleGraph W) : AbstractSimplicialComplex W where
  faces := {s | s.Nonempty ∧ G.IsClique s}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ hts ht => ⟨ht, hs.2.subset (Finset.coe_subset.2 hts)⟩⟩
  singleton_mem := fun v => ⟨Finset.singleton_nonempty v, by simp⟩

/-- The geometric realization of a finite abstract simplicial complex, as a geometric simplicial
complex in `ℝ^W`: the vertex `w` is the standard basis vector `e_w`. -/
def realization {W : Type*} [Fintype W] [DecidableEq W] (K : AbstractSimplicialComplex W) :
    Geometry.SimplicialComplex ℝ (W → ℝ) :=
  Geometry.SimplicialComplex.ofAffineIndependent
    (K.toPreAbstractSimplicialComplex.map fun w => (Pi.single w 1 : W → ℝ)) (by
      have h : LinearIndependent ℝ fun w : W => (Pi.single w 1 : W → ℝ) :=
        Pi.linearIndependent_single_one W ℝ
      refine h.affineIndependent.range.mono fun x hx => ?_
      simp only [Set.mem_iUnion, Finset.mem_coe] at hx
      obtain ⟨_, ⟨_, _, rfl⟩, hx⟩ := hx
      grind)

namespace LeeRips

variable {n : ℕ}

/-- signed representative of a residue, in `(-n/2, n/2]` -/
abbrev r (a : ZMod n) : ℤ := a.valMinAbs

lemma r_bound [NeZero n] (a : ZMod n) : -(n : ℤ) < 2 * r a ∧ 2 * r a ≤ n := by
  have h := ZMod.valMinAbs_mem_Ioc a
  exact ⟨by have := h.1; simp only [r]; linarith, by have := h.2; simp only [r]; linarith⟩

lemma r_cases [NeZero n] (x : ZMod n) (m : ℤ) (h : (m : ZMod n) = x)
    (h1 : -(n : ℤ) ≤ m) (h2 : m ≤ n) : r x = m ∨ r x = m + n ∨ r x = m - n := by
  have hx : ((r x : ℤ) : ZMod n) = x := ZMod.coe_valMinAbs x
  have hd : (n : ℤ) ∣ r x - m := (ZMod.intCast_eq_intCast_iff_dvd_sub m (r x) n).1 (h.trans hx.symm)
  obtain ⟨k, hk⟩ := hd
  have hb := r_bound x
  have hn : 0 < (n : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have k1 : k < 2 := by by_contra hc; push Not at hc; nlinarith [hb.1, hb.2]
  have k2 : -2 < k := by by_contra hc; push Not at hc; nlinarith [hb.1, hb.2]
  have : k = 0 ∨ k = 1 ∨ k = -1 := by omega
  rcases this with rfl | rfl | rfl
  · left; linarith
  · right; left; linarith
  · right; right; linarith

lemma r_add [NeZero n] (a b : ZMod n) :
    r (a + b) = r a + r b ∨ r (a + b) = r a + r b + n ∨ r (a + b) = r a + r b - n := by
  have ha := r_bound a; have hb := r_bound b
  apply r_cases
  · push_cast; simp
  · omega
  · omega

lemma r_sub [NeZero n] (a b : ZMod n) :
    r (a - b) = r a - r b ∨ r (a - b) = r a - r b + n ∨ r (a - b) = r a - r b - n := by
  have ha := r_bound a; have hb := r_bound b
  apply r_cases
  · push_cast; simp
  · omega
  · omega

lemma r_one [NeZero n] (hn : 7 ≤ n) : r (1 : ZMod n) = 1 := by
  have h := r_bound (1 : ZMod n)
  rcases r_cases (1 : ZMod n) 1 (by simp) (by omega) (by omega) with h' | h' | h' <;> omega

lemma r_zero : r (0 : ZMod n) = 0 := ZMod.valMinAbs_zero n

/-- position of the grid point `a` on the circle of circumference `n` -/
def pos (a : ZMod n) : AddCircle (n : ℝ) := ((r a : ℝ) : AddCircle (n : ℝ))

lemma pos_add [NeZero n] (a b : ZMod n) (m : ℤ) (h : a + m = b) :
    pos a + ((m : ℝ) : AddCircle (n : ℝ)) = pos b := by
  have hx : ((r a + m : ℤ) : ZMod n) = ((r b : ℤ) : ZMod n) := by
    push_cast; simp [h]
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).1 hx
  unfold pos
  rw [← AddCircle.coe_add, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨-k, ?_⟩
  have : (r b : ℝ) - (r a + m) = n * k := by exact_mod_cast hk
  rw [zsmul_eq_mul]; push_cast; linarith

lemma pos_diff [NeZero n] (a b : ZMod n) :
    pos b = pos a + ((r (b - a) : ℝ) : AddCircle (n : ℝ)) :=
  (pos_add a b (r (b - a)) (by simp)).symm

/-- tent function of width one -/
def tent (z : AddCircle (n : ℝ)) : ℝ := max 0 (1 - ‖z‖)

lemma tent_cont : Continuous (tent (n := n)) := by
  unfold tent; fun_prop

lemma tent_nonneg (z : AddCircle (n : ℝ)) : 0 ≤ tent z := le_max_left _ _

lemma norm_small [NeZero n] (t : ℝ) (h : 2 * |t| ≤ n) : ‖(t : AddCircle (n : ℝ))‖ = |t| := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [AddCircle.norm_coe_eq_abs_iff _ hn, abs_of_nonneg (by positivity : (0:ℝ) ≤ n)]
  linarith

lemma tent_far [NeZero n] (t : ℝ) (h1 : 1 ≤ t) (h2 : t ≤ n - 1) :
    tent (t : AddCircle (n : ℝ)) = 0 := by
  have key : 1 ≤ ‖(t : AddCircle (n : ℝ))‖ := by
    by_cases h : 2 * t ≤ n
    · rw [norm_small t (by rwa [abs_of_nonneg (by linarith)]), abs_of_nonneg (by linarith)]
      exact h1
    · have e : (t : AddCircle (n : ℝ)) = ((t - n : ℝ) : AddCircle (n : ℝ)) := by
        rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
      have ha : |t - n| = n - t := by rw [abs_of_nonpos (by linarith)]; ring
      rw [e, norm_small _ (by rw [ha]; linarith), ha]
      linarith
  unfold tent
  exact max_eq_left (by linarith)

lemma tent_near [NeZero n] (hn : 7 ≤ n) (t : ℝ) (h : |t| ≤ 1) :
    tent (t : AddCircle (n : ℝ)) = 1 - |t| := by
  have hn' : (7 : ℝ) ≤ n := by exact_mod_cast hn
  unfold tent
  rw [norm_small t (by linarith)]
  exact max_eq_right (by linarith)

lemma succ_ne [NeZero n] (hn : 7 ≤ n) (m : ZMod n) : m + 1 ≠ m := by
  intro h
  have h1 : (1 : ZMod n) = 0 := by simpa using h
  have := r_one hn
  rw [h1, r_zero] at this
  omega

/-- the values of the tent functions at the point `m + s` -/
lemma tent_eq [NeZero n] (hn : 7 ≤ n) (m a : ZMod n) (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    tent (pos m + (s : AddCircle (n : ℝ)) - pos a)
      = (if a = m then 1 - s else 0) + if a = m + 1 then s else 0 := by
  have hn' : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have key : pos m + (s : AddCircle (n : ℝ)) - pos a
      = ((s - r (a - m) : ℝ) : AddCircle (n : ℝ)) := by
    rw [pos_diff m a, AddCircle.coe_sub]; abel
  rw [key]
  by_cases ha : a = m
  · subst ha
    rw [sub_self, r_zero]
    have h2 : a ≠ a + 1 := (succ_ne hn a).symm
    simp only [ite_true, ite_eq_right h2, Int.cast_zero, sub_zero, add_zero]
    rw [tent_near hn s (by rwa [abs_of_nonneg h0]), abs_of_nonneg h0]
  by_cases hb : a = m + 1
  · subst hb
    have h3 : r (m + 1 - m) = 1 := by rw [add_sub_cancel_left, r_one hn]
    have h4 : |s - 1| = 1 - s := by rw [abs_of_nonpos (by linarith)]; ring
    rw [h3]
    simp only [ite_true, ite_eq_right ha, zero_add, Int.cast_one]
    rw [tent_near hn _ (by rw [h4]; linarith), h4]; ring
  rw [ite_eq_right ha, ite_eq_right hb, add_zero]
  have hd0 : r (a - m) ≠ 0 := fun h => ha (sub_eq_zero.1 ((ZMod.valMinAbs_eq_zero _).1 h))
  have hd1 : r (a - m) ≠ 1 := by
    intro h
    have := ZMod.coe_valMinAbs (a - m)
    change ((r (a - m) : ℤ) : ZMod n) = a - m at this
    rw [h] at this
    apply hb
    rw [Int.cast_one] at this
    rw [this]; ring
  have hbd := r_bound (a - m)
  have b1 : -(n : ℝ) < 2 * (r (a - m) : ℝ) := by exact_mod_cast hbd.1
  have b2 : 2 * (r (a - m) : ℝ) ≤ n := by exact_mod_cast hbd.2
  rcases (by omega : 2 ≤ r (a - m) ∨ r (a - m) ≤ -1) with h | h
  · have h' : (2 : ℝ) ≤ r (a - m) := by exact_mod_cast h
    have e : tent ((s - r (a - m) : ℝ) : AddCircle (n : ℝ))
        = tent ((r (a - m) - s : ℝ) : AddCircle (n : ℝ)) := by
      unfold tent
      rw [← norm_neg, ← AddCircle.coe_neg, neg_sub]
    rw [e]
    exact tent_far _ (by linarith) (by linarith)
  · have h' : (r (a - m) : ℝ) ≤ -1 := by exact_mod_cast h
    exact tent_far _ (by linarith) (by linarith)

lemma tent_sum [NeZero n] (hn : 7 ≤ n) (m : ZMod n) (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1)
    (G : ZMod n → ℝ) :
    ∑ a, tent (pos m + (s : AddCircle (n : ℝ)) - pos a) * G a = (1 - s) * G m + s * G (m + 1) := by
  simp only [tent_eq hn m _ s h0 h1, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma pos_int [NeZero n] (k : ℤ) : pos (k : ZMod n) = ((k : ℝ) : AddCircle (n : ℝ)) := by
  rw [← pos_add 0 (k : ZMod n) k (by simp)]
  simp [pos]

lemma corner [NeZero n] (x : AddCircle (n : ℝ)) :
    ∃ (m : ZMod n) (s : ℝ), 0 ≤ s ∧ s < 1 ∧ x = pos m + (s : AddCircle (n : ℝ)) := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨((⌊t⌋ : ℤ) : ZMod n), Int.fract t, Int.fract_nonneg t, Int.fract_lt_one t, ?_⟩
  rw [pos_int, ← AddCircle.coe_add, Int.floor_add_fract]

lemma tent_sum_one [NeZero n] (hn : 7 ≤ n) (x : AddCircle (n : ℝ)) :
    ∑ a, tent (x - pos a) = 1 := by
  obtain ⟨m, s, h0, h1, rfl⟩ := corner x
  have := tent_sum hn m s h0 h1.le (fun _ => 1)
  simp only [mul_one] at this
  rw [this]; ring

/-- grid points -/
abbrev V (n : ℕ) := ZMod n × ZMod n

/-- `ℓ¹` size of the signed representative of a difference -/
def dd (x y : ZMod n) : ℕ := (r x).natAbs + (r y).natAbs

/-- grid points at Lee distance at most two, in terms of signed representatives -/
def D (u v : V n) : Prop := dd (u.1 - v.1) (u.2 - v.2) ≤ 2

/-- grid points at Lee distance at most one -/
def D1 (u v : V n) : Prop := dd (u.1 - v.1) (u.2 - v.2) ≤ 1

lemma natAbs_r_comm (a b : ZMod n) : (r (a - b)).natAbs = (r (b - a)).natAbs := by
  rw [← neg_sub b a]; exact ZMod.natAbs_valMinAbs_neg _

lemma D.symm {u v : V n} (h : D u v) : D v u := by
  unfold D dd at *; rwa [natAbs_r_comm, natAbs_r_comm v.2]

lemma D1.symm {u v : V n} (h : D1 u v) : D1 v u := by
  unfold D1 dd at *; rwa [natAbs_r_comm, natAbs_r_comm v.2]

lemma D1.D {u v : V n} (h : D1 u v) : D u v := by unfold D1 at h; unfold LeeRips.D; omega

lemma D1.trans [NeZero n] {u v w : V n} (h : D1 u v) (h' : D1 v w) : LeeRips.D u w := by
  unfold D1 LeeRips.D dd at *
  have h1 := r_add (u.1 - v.1) (v.1 - w.1)
  have h2 := r_add (u.2 - v.2) (v.2 - w.2)
  have b1 := r_bound (u.1 - w.1)
  have b2 := r_bound (u.2 - w.2)
  rw [sub_add_sub_cancel] at h1 h2
  omega

lemma not_D [NeZero n] (hn : 7 ≤ n) {u v : V n} (a b : ℤ) (h1 : u.1 - v.1 = a) (h2 : u.2 - v.2 = b)
    (ha : a.natAbs ≤ 4) (hb : b.natAbs ≤ 4) (h : 3 ≤ a.natAbs + b.natAbs) : ¬ D u v := by
  unfold D dd
  rw [h1, h2]
  have b1 := r_bound (a : ZMod n); have b2 := r_bound (b : ZMod n)
  have c1 := r_cases (a : ZMod n) a rfl (by omega) (by omega)
  have c2 := r_cases (b : ZMod n) b rfl (by omega) (by omega)
  omega

lemma not_D1 [NeZero n] (hn : 7 ≤ n) {u v : V n} (a b : ℤ) (h1 : u.1 - v.1 = a)
    (h2 : u.2 - v.2 = b)
    (ha : a.natAbs ≤ 4) (hb : b.natAbs ≤ 4) (h : 2 ≤ a.natAbs + b.natAbs) : ¬ D1 u v := by
  unfold D1 dd
  rw [h1, h2]
  have b1 := r_bound (a : ZMod n); have b2 := r_bound (b : ZMod n)
  have c1 := r_cases (a : ZMod n) a rfl (by omega) (by omega)
  have c2 := r_cases (b : ZMod n) b rfl (by omega) (by omega)
  omega

/-- the two unit steps -/
def E : Bool → V n
  | false => (1, 0)
  | true => (0, 1)

/-- a point within distance two of both `w + e` and `w - e` is within distance one of `w` -/
lemma mid [NeZero n] (hn : 7 ≤ n) (i : Bool) {w v : V n} (h1 : D (w + E i) v)
    (h2 : D (w - E i) v) : D1 w v := by
  have a1 := r_add (w.1 - v.1) 1; have a2 := r_sub (w.1 - v.1) 1
  have a3 := r_add (w.2 - v.2) 1; have a4 := r_sub (w.2 - v.2) 1
  have b1 := r_bound (w.1 - v.1); have b2 := r_bound (w.2 - v.2)
  have b3 := r_bound (w.1 - v.1 + 1); have b4 := r_bound (w.2 - v.2 + 1)
  have b5 := r_bound (w.1 - v.1 - 1); have b6 := r_bound (w.2 - v.2 - 1)
  rw [r_one hn] at a1 a2 a3 a4
  unfold D D1 dd at *
  cases i
  · simp only [E, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, add_zero, sub_zero] at h1 h2
    rw [add_sub_right_comm] at h1; rw [sub_right_comm] at h2
    omega
  · simp only [E, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, add_zero, sub_zero] at h1 h2
    rw [add_sub_right_comm w.2] at h1; rw [sub_right_comm w.2] at h2
    omega

variable (n) in
/-- the geometric realization in barycentric coordinates -/
def X [NeZero n] : Set (V n → ℝ) :=
  {p | (∀ v, 0 ≤ p v) ∧ ∑ v, p v = 1 ∧ ∀ u v, p u ≠ 0 → p v ≠ 0 → D u v}

/-- two maps into the realization are homotopic when their supports span a common simplex -/
lemma straight [NeZero n] {Y : Type*} [TopologicalSpace Y] (f g : C(Y, X n))
    (h : ∀ y u v, ((f y).1 u ≠ 0 ∨ (g y).1 u ≠ 0) → ((f y).1 v ≠ 0 ∨ (g y).1 v ≠ 0) → D u v) :
    f.Homotopic g := by
  refine ⟨⟨⟨fun z => ⟨fun w => (1 - (z.1 : ℝ)) * (f z.2).1 w + z.1 * (g z.2).1 w, ?_, ?_, ?_⟩, ?_⟩,
    ?_, ?_⟩⟩
  · intro v
    have h1 := (f z.2).2.1 v; have h2 := (g z.2).2.1 v
    have h3 := z.1.2.1; have h4 := z.1.2.2
    have : 0 ≤ 1 - (z.1 : ℝ) := by linarith
    positivity
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (f z.2).2.2.1, (g z.2).2.2.1]
    ring
  · intro u v hu hv
    apply h z.2
    · by_contra hc; push Not at hc; simp [hc.1, hc.2] at hu
    · by_contra hc; push Not at hc; simp [hc.1, hc.2] at hv
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro w
    have h0 : Continuous fun z : I × Y => (z.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    have h1 : Continuous fun z : I × Y => (f z.2).1 w :=
      (continuous_apply w).comp (continuous_subtype_val.comp (f.continuous.comp continuous_snd))
    have h2 : Continuous fun z : I × Y => (g z.2).1 w :=
      (continuous_apply w).comp (continuous_subtype_val.comp (g.continuous.comp continuous_snd))
    exact ((continuous_const.sub h0).mul h1).add (h0.mul h2)
  · intro y; ext w; simp
  · intro y; ext w; simp

/-! ### Pushing opposite weights to the middle -/

/-- common weight of the opposite points `w + e`, `w - e` -/
def mm (p : V n → ℝ) (i : Bool) (w : V n) : ℝ := min (p (w + E i)) (p (w - E i))

/-- move the common weight of each opposite pair to its midpoint -/
def push (p : V n → ℝ) (w : V n) : ℝ :=
  p w + ((2 * mm p false w - mm p false (w - E false) - mm p false (w + E false))
    + (2 * mm p true w - mm p true (w - E true) - mm p true (w + E true)))

section
variable [NeZero n] {p : V n → ℝ}

lemma mm_nonneg (hp : p ∈ X n) (i : Bool) (w : V n) : 0 ≤ mm p i w := le_min (hp.1 _) (hp.1 _)

lemma mm_ne (hp : p ∈ X n) {i : Bool} {w : V n} (h : mm p i w ≠ 0) :
    p (w + E i) ≠ 0 ∧ p (w - E i) ≠ 0 := by
  have h0 : 0 < mm p i w := lt_of_le_of_ne (mm_nonneg hp i w) (Ne.symm h)
  exact ⟨(lt_of_lt_of_le h0 (min_le_left _ _)).ne', (lt_of_lt_of_le h0 (min_le_right _ _)).ne'⟩

lemma near (hn : 7 ≤ n) (hp : p ∈ X n) {i : Bool} {w v : V n} (h : mm p i w ≠ 0) (hv : p v ≠ 0) :
    D1 w v :=
  mid hn i (hp.2.2 _ _ (mm_ne hp h).1 hv) (hp.2.2 _ _ (mm_ne hp h).2 hv)

lemma load (hn : 7 ≤ n) (hp : p ∈ X n) (w : V n) :
    mm p false (w - E false) + mm p false (w + E false)
      + (mm p true (w - E true) + mm p true (w + E true)) ≤ p w := by
  have l1 (i : Bool) : mm p i (w - E i) ≤ p w :=
    (min_le_left _ _).trans_eq (by rw [sub_add_cancel])
  have l2 (i : Bool) : mm p i (w + E i) ≤ p w :=
    (min_le_right _ _).trans_eq (by rw [add_sub_cancel_right])
  have a1 := l1 false; have a2 := l2 false; have a3 := l1 true; have a4 := l2 true
  have b1 : mm p false (w - E false) ≠ 0 → p (w - E false - E false) ≠ 0 := fun h => (mm_ne hp h).2
  have b2 : mm p false (w + E false) ≠ 0 → p (w + E false + E false) ≠ 0 := fun h => (mm_ne hp h).1
  have b3 : mm p true (w - E true) ≠ 0 → p (w - E true - E true) ≠ 0 := fun h => (mm_ne hp h).2
  have b4 : mm p true (w + E true) ≠ 0 → p (w + E true + E true) ≠ 0 := fun h => (mm_ne hp h).1
  have c12 : ¬ D (w - E false - E false) (w + E false + E false) :=
    not_D hn (-4) 0 (by simp [E]; ring) (by simp [E]) (by decide) (by decide) (by decide)
  have c13 : ¬ D (w - E false - E false) (w - E true - E true) :=
    not_D hn (-2) 2 (by simp [E]; ring) (by simp [E]; ring) (by decide) (by decide) (by decide)
  have c14 : ¬ D (w - E false - E false) (w + E true + E true) :=
    not_D hn (-2) (-2) (by simp [E]; ring) (by simp [E]; ring) (by decide) (by decide) (by decide)
  have c23 : ¬ D (w + E false + E false) (w - E true - E true) :=
    not_D hn 2 2 (by simp [E]; ring) (by simp [E]; ring) (by decide) (by decide) (by decide)
  have c24 : ¬ D (w + E false + E false) (w + E true + E true) :=
    not_D hn 2 (-2) (by simp [E]; ring) (by simp [E]; ring) (by decide) (by decide) (by decide)
  have c34 : ¬ D (w - E true - E true) (w + E true + E true) :=
    not_D hn 0 (-4) (by simp [E]) (by simp [E]; ring) (by decide) (by decide) (by decide)
  have hw := hp.1 w
  by_cases h1 : mm p false (w - E false) = 0
  · by_cases h2 : mm p false (w + E false) = 0
    · by_cases h3 : mm p true (w - E true) = 0
      · linarith
      · have h4 : mm p true (w + E true) = 0 := by
          by_contra h4; exact c34 (hp.2.2 _ _ (b3 h3) (b4 h4))
        linarith
    · have h3 : mm p true (w - E true) = 0 := by
        by_contra h3; exact c23 (hp.2.2 _ _ (b2 h2) (b3 h3))
      have h4 : mm p true (w + E true) = 0 := by
        by_contra h4; exact c24 (hp.2.2 _ _ (b2 h2) (b4 h4))
      linarith
  · have h2 : mm p false (w + E false) = 0 := by
      by_contra h2; exact c12 (hp.2.2 _ _ (b1 h1) (b2 h2))
    have h3 : mm p true (w - E true) = 0 := by
      by_contra h3; exact c13 (hp.2.2 _ _ (b1 h1) (b3 h3))
    have h4 : mm p true (w + E true) = 0 := by
      by_contra h4; exact c14 (hp.2.2 _ _ (b1 h1) (b4 h4))
    linarith

lemma push_nonneg (hn : 7 ≤ n) (hp : p ∈ X n) (w : V n) : 0 ≤ push p w := by
  have h1 := load hn hp w
  have h2 := mm_nonneg hp false w; have h3 := mm_nonneg hp true w
  unfold push; linarith

lemma push_ne (hn : 7 ≤ n) (hp : p ∈ X n) {w : V n} (h : push p w ≠ 0) :
    p w ≠ 0 ∨ ∃ i, mm p i w ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  have h1 := push_nonneg hn hp w
  have a1 := mm_nonneg hp false (w - E false); have a2 := mm_nonneg hp false (w + E false)
  have a3 := mm_nonneg hp true (w - E true); have a4 := mm_nonneg hp true (w + E true)
  have h2 : push p w = 0 + ((2 * 0 - mm p false (w - E false) - mm p false (w + E false))
    + (2 * 0 - mm p true (w - E true) - mm p true (w + E true))) := by
    unfold push; rw [hc.1, hc.2 false, hc.2 true]
  linarith

lemma push_D (hn : 7 ≤ n) (hp : p ∈ X n) {u v : V n} (hu : p u ≠ 0 ∨ ∃ i, mm p i u ≠ 0)
    (hv : p v ≠ 0 ∨ ∃ i, mm p i v ≠ 0) : D u v := by
  rcases hu with hu | ⟨i, hu⟩ <;> rcases hv with hv | ⟨j, hv⟩
  · exact hp.2.2 _ _ hu hv
  · exact (near hn hp hv hu).D.symm
  · exact (near hn hp hu hv).D
  · have h1 := near hn hp hu (mm_ne hp hv).1
    have h2 := near hn hp hv (mm_ne hp hv).1
    exact h1.trans h2.symm

lemma push_sum : ∑ w, push p w = ∑ w, p w := by
  have h (i : Bool) : ∑ w, mm p i (w - E i) = ∑ w, mm p i w :=
    Equiv.sum_comp (Equiv.subRight (E i)) (mm p i)
  have h' (i : Bool) : ∑ w, mm p i (w + E i) = ∑ w, mm p i w :=
    Equiv.sum_comp (Equiv.addRight (E i)) (mm p i)
  simp only [push, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h, h']
  ring

lemma push_mem (hn : 7 ≤ n) (hp : p ∈ X n) : push p ∈ X n :=
  ⟨push_nonneg hn hp, by rw [push_sum]; exact hp.2.1,
    fun _ _ hu hv => push_D hn hp (push_ne hn hp hu) (push_ne hn hp hv)⟩

/-- after pushing, no two opposite points `w + e`, `w - e` both carry weight -/
lemma push_opp (hn : 7 ≤ n) (hp : p ∈ X n) (i : Bool) (w : V n) (h1 : push p (w + E i) ≠ 0)
    (h2 : push p (w - E i) ≠ 0) : False := by
  have e1 : ¬ D1 (w + E i) (w - E i) := by
    cases i
    · exact not_D1 hn 2 0 (by simp [E]; ring) (by simp [E]) (by decide) (by decide) (by decide)
    · exact not_D1 hn 0 2 (by simp [E]) (by simp [E]; ring) (by decide) (by decide) (by decide)
  have e2 : ¬ D1 (w - E i) (w + E i) := fun h => e1 h.symm
  have e3 (j : Bool) : ¬ D1 (w - E i) (w + E i + E j) := by
    cases i <;> cases j
    · exact not_D1 hn (-3) 0 (by simp [E]; ring) (by simp [E]) (by decide) (by decide) (by decide)
    · exact not_D1 hn (-2) (-1) (by simp [E]; ring) (by simp [E]) (by decide) (by decide) (by decide)
    · exact not_D1 hn (-1) (-2) (by simp [E]) (by simp [E]; ring) (by decide) (by decide) (by decide)
    · exact not_D1 hn 0 (-3) (by simp [E]) (by simp [E]; ring) (by decide) (by decide) (by decide)
  by_cases p1 : p (w + E i) = 0
  · obtain ⟨j, hj⟩ := (push_ne hn hp h1).resolve_left (by simpa using p1)
    by_cases p2 : p (w - E i) = 0
    · obtain ⟨k, hk⟩ := (push_ne hn hp h2).resolve_left (by simpa using p2)
      exact e3 j (near hn hp hk (mm_ne hp hj).1)
    · exact e1 (near hn hp hj p2)
  · by_cases p2 : p (w - E i) = 0
    · obtain ⟨k, hk⟩ := (push_ne hn hp h2).resolve_left (by simpa using p2)
      exact e2 (near hn hp hk p1)
    · have z1 (j : Bool) : mm p j (w + E i) = 0 := by
        by_contra hj; exact e1 (near hn hp hj p2)
      have z2 (j : Bool) : mm p j (w - E i) = 0 := by
        by_contra hj; exact e2 (near hn hp hj p1)
      have q1 : push p (w + E i) ≤ p (w + E i) - mm p i w := by
        have t := mm_nonneg hp false (w + E i - E false)
        have t' := mm_nonneg hp true (w + E i - E true)
        have u := mm_nonneg hp false (w + E i + E false)
        have u' := mm_nonneg hp true (w + E i + E true)
        unfold push
        rw [z1, z1]
        cases i <;> rw [add_sub_cancel_right] at * <;> linarith
      have q2 : push p (w - E i) ≤ p (w - E i) - mm p i w := by
        have t := mm_nonneg hp false (w - E i - E false)
        have t' := mm_nonneg hp true (w - E i - E true)
        have u := mm_nonneg hp false (w - E i + E false)
        have u' := mm_nonneg hp true (w - E i + E true)
        unfold push
        rw [z2, z2]
        cases i <;> rw [sub_add_cancel] at * <;> linarith
      have q3 := push_nonneg hn hp (w + E i)
      have q4 := push_nonneg hn hp (w - E i)
      rcases min_choice (p (w + E i)) (p (w - E i)) with h | h
      · apply h1; unfold mm at q1; linarith
      · apply h2; unfold mm at q2; linarith

end

/-! ### Supports without opposite pairs lie in a unit square -/

lemma segment [NeZero n] (hn : 7 ≤ n) (A : ZMod n → Prop) (a₀ : ZMod n) (h₀ : A a₀)
    (h : ∀ a b, A a → A b → (r (a - b)).natAbs ≤ 1) : ∃ m, ∀ a, A a → a = m ∨ a = m + 1 := by
  have back (a b : ZMod n) : a = b + ((r (a - b) : ℤ) : ZMod n) := by
    rw [ZMod.coe_valMinAbs]; ring
  by_cases h1 : A (a₀ - 1)
  · refine ⟨a₀ - 1, fun a ha => ?_⟩
    have h2 := h a a₀ ha h₀
    have h3 := h a (a₀ - 1) ha h1
    have h4 := r_add (a - a₀) 1
    rw [r_one hn, show a - a₀ + 1 = a - (a₀ - 1) by ring] at h4
    have h5 := back a (a₀ - 1)
    rcases (by omega : r (a - (a₀ - 1)) = 0 ∨ r (a - (a₀ - 1)) = 1) with h6 | h6
    · left; rw [h6] at h5; simpa using h5
    · right; rw [h6] at h5; simpa using h5
  · refine ⟨a₀, fun a ha => ?_⟩
    have h2 := h a a₀ ha h₀
    have h5 := back a a₀
    rcases (by omega : r (a - a₀) = 0 ∨ r (a - a₀) = 1 ∨ r (a - a₀) = -1) with h6 | h6 | h6
    · left; rw [h6] at h5; simpa using h5
    · right; rw [h6] at h5; simpa using h5
    · exfalso; apply h1
      rw [h6] at h5
      have : a = a₀ - 1 := by rw [h5]; push_cast; ring
      rwa [← this]

lemma seg_close [NeZero n] (hn : 7 ≤ n) {m a b : ZMod n} (ha : a = m ∨ a = m + 1)
    (hb : b = m ∨ b = m + 1) : (r (a - b)).natAbs ≤ 1 := by
  have h1 := r_one hn
  have h2 : (r (-1 : ZMod n)).natAbs = 1 := by
    have := natAbs_r_comm (0 : ZMod n) 1
    rw [zero_sub, sub_zero, h1] at this; rw [this]; rfl
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · simp
  · rw [show a - (a + 1) = -1 by ring, h2]
  · rw [show b + 1 - b = 1 by ring, h1]; rfl
  · simp

/-- `v` is a corner of the unit square with lower left corner `m` -/
def Sq (m v : V n) : Prop := (v.1 = m.1 ∨ v.1 = m.1 + 1) ∧ (v.2 = m.2 ∨ v.2 = m.2 + 1)

lemma Sq.D [NeZero n] (hn : 7 ≤ n) {m u v : V n} (hu : Sq m u) (hv : Sq m v) : D u v := by
  have h1 := seg_close hn hu.1 hv.1
  have h2 := seg_close hn hu.2 hv.2
  unfold LeeRips.D dd; omega

lemma exists_supp [NeZero n] {p : V n → ℝ} (hp : p ∈ X n) : ∃ u, p u ≠ 0 := by
  by_contra h
  push Not at h
  have := hp.2.1
  simp [h] at this

lemma square [NeZero n] (hn : 7 ≤ n) {q : V n → ℝ} (hq : q ∈ X n)
    (ho : ∀ i w, q (w + E i) ≠ 0 → q (w - E i) ≠ 0 → False) :
    ∃ m : V n, ∀ v, q v ≠ 0 → Sq m v := by
  have back (a b : ZMod n) : a = b + ((r (a - b) : ℤ) : ZMod n) := by
    rw [ZMod.coe_valMinAbs]; ring
  have key : ∀ u v, q u ≠ 0 → q v ≠ 0 → (r (u.1 - v.1)).natAbs ≤ 1 ∧ (r (u.2 - v.2)).natAbs ≤ 1 := by
    intro u v hu hv
    have hD := hq.2.2 u v hu hv
    unfold D dd at hD
    have b1 := back u.1 v.1; have b2 := back u.2 v.2
    constructor
    · by_contra hc
      have h2 : r (u.2 - v.2) = 0 := by omega
      rcases (by omega : r (u.1 - v.1) = 2 ∨ r (u.1 - v.1) = -2) with h1 | h1
      · refine ho false (v + E false) ?_ ?_
        · convert hu using 2
          ext
          · simp [E]; rw [b1, h1]; push_cast; ring
          · simp [E]; rw [b2, h2]; simp
        · simpa using hv
      · refine ho false (v - E false) ?_ ?_
        · simpa using hv
        · convert hu using 2
          ext
          · simp [E]; rw [b1, h1]; push_cast; ring
          · simp [E]; rw [b2, h2]; simp
    · by_contra hc
      have h2 : r (u.1 - v.1) = 0 := by omega
      rcases (by omega : r (u.2 - v.2) = 2 ∨ r (u.2 - v.2) = -2) with h1 | h1
      · refine ho true (v + E true) ?_ ?_
        · convert hu using 2
          ext
          · simp [E]; rw [b1, h2]; simp
          · simp [E]; rw [b2, h1]; push_cast; ring
        · simpa using hv
      · refine ho true (v - E true) ?_ ?_
        · simpa using hv
        · convert hu using 2
          ext
          · simp [E]; rw [b1, h2]; simp
          · simp [E]; rw [b2, h1]; push_cast; ring
  obtain ⟨u, hu⟩ := exists_supp hq
  obtain ⟨m1, h1⟩ := segment hn (fun a => ∃ v : V n, q v ≠ 0 ∧ v.1 = a) u.1 ⟨u, hu, rfl⟩ (by
    rintro _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩; exact (key v w hv hw).1)
  obtain ⟨m2, h2⟩ := segment hn (fun a => ∃ v : V n, q v ≠ 0 ∧ v.2 = a) u.2 ⟨u, hu, rfl⟩ (by
    rintro _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩; exact (key v w hv hw).2)
  exact ⟨(m1, m2), fun v hv => ⟨h1 _ ⟨v, hv, rfl⟩, h2 _ ⟨v, hv, rfl⟩⟩⟩

/-! ### The barycentre map to the torus -/

/-- barycentre of one coordinate, computed from the base point `a` -/
def bary [NeZero n] (φ : V n → ZMod n) (a : ZMod n) (p : V n → ℝ) : AddCircle (n : ℝ) :=
  pos a + ((∑ v, p v * (r (φ v - a) : ℝ) : ℝ) : AddCircle (n : ℝ))

lemma bary_indep [NeZero n] (hn : 7 ≤ n) (φ : V n → ZMod n) {a b : ZMod n} {p : V n → ℝ}
    (h1 : ∑ v, p v = 1) (hab : (r (b - a)).natAbs ≤ 2)
    (h : ∀ v, p v ≠ 0 → (r (φ v - a)).natAbs ≤ 2 ∧ (r (φ v - b)).natAbs ≤ 2) :
    bary φ a p = bary φ b p := by
  have e : ∑ v, p v * (r (φ v - a) : ℝ) = (r (b - a) : ℝ) + ∑ v, p v * (r (φ v - b) : ℝ) := by
    have : ∀ v, p v * (r (φ v - a) : ℝ) = p v * (r (b - a) : ℝ) + p v * (r (φ v - b) : ℝ) := by
      intro v
      by_cases hv : p v = 0
      · simp [hv]
      · obtain ⟨h2, h3⟩ := h v hv
        have h4 := r_add (φ v - b) (b - a)
        rw [sub_add_sub_cancel] at h4
        have h5 : r (φ v - a) = r (φ v - b) + r (b - a) := by omega
        rw [h5]; push_cast; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.sum_mul, h1, one_mul]
  unfold bary
  rw [e, AddCircle.coe_add, ← add_assoc, ← pos_diff]

lemma bary_cont [NeZero n] (φ : V n → ZMod n) (a : ZMod n) : Continuous (bary φ a) := by
  unfold bary
  refine continuous_const.add ((AddCircle.continuous_mk' (n : ℝ)).comp ?_)
  fun_prop

/-- the barycentre of one coordinate -/
def cen [NeZero n] (φ : V n → ZMod n) (p : X n) : AddCircle (n : ℝ) :=
  bary φ (φ (exists_supp p.2).choose) p.1

/-- `φ` does not increase distances -/
def Short (φ : V n → ZMod n) : Prop := ∀ u v, (r (φ u - φ v)).natAbs ≤ dd (u.1 - v.1) (u.2 - v.2)

lemma cen_eq [NeZero n] (hn : 7 ≤ n) {φ : V n → ZMod n} (hφ : Short φ) (p : X n) {u : V n}
    (hu : p.1 u ≠ 0) : cen φ p = bary φ (φ u) p.1 := by
  have hc := (exists_supp p.2).choose_spec
  unfold cen
  exact bary_indep hn φ p.2.2.1 ((hφ _ _).trans (p.2.2.2 _ _ hu hc))
    fun v hv => ⟨(hφ _ _).trans (p.2.2.2 _ _ hv hc), (hφ _ _).trans (p.2.2.2 _ _ hv hu)⟩

lemma cen_cont [NeZero n] (hn : 7 ≤ n) {φ : V n → ZMod n} (hφ : Short φ) :
    Continuous (cen φ : X n → _) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨u, hu⟩ := exists_supp p.2
  have h1 : ContinuousAt (fun q : X n => bary φ (φ u) q.1) p :=
    ((bary_cont φ (φ u)).comp continuous_subtype_val).continuousAt
  have ho : IsOpen {q : X n | q.1 u ≠ 0} :=
    isOpen_ne_fun ((continuous_apply u).comp continuous_subtype_val) continuous_const
  refine h1.congr ?_
  filter_upwards [ho.mem_nhds hu] with q hq
  exact (cen_eq hn hφ q hq).symm

lemma short_fst : Short (Prod.fst : V n → ZMod n) := fun u v => by unfold dd; omega
lemma short_snd : Short (Prod.snd : V n → ZMod n) := fun u v => by unfold dd; omega

/-- the barycentre map -/
def toTorus [NeZero n] (hn : 7 ≤ n) : C(X n, AddCircle (n : ℝ) × AddCircle (n : ℝ)) :=
  ⟨fun p => (cen Prod.fst p, cen Prod.snd p),
    (cen_cont hn short_fst).prodMk (cen_cont hn short_snd)⟩

/-! ### Bilinear interpolation: the map from the torus -/

lemma tent_seg [NeZero n] (hn : 7 ≤ n) {m a : ZMod n} {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1)
    (h : tent (pos m + (s : AddCircle (n : ℝ)) - pos a) ≠ 0) : a = m ∨ a = m + 1 := by
  by_contra hc
  push Not at hc
  apply h
  rw [tent_eq hn m a s h0 h1, ite_eq_right hc.1, ite_eq_right hc.2, add_zero]

/-- the weights of bilinear interpolation -/
def grid (z : AddCircle (n : ℝ) × AddCircle (n : ℝ)) (v : V n) : ℝ :=
  tent (z.1 - pos v.1) * tent (z.2 - pos v.2)

lemma grid_sq [NeZero n] (hn : 7 ≤ n) {m v : V n} {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h : grid (pos m.1 + (s : AddCircle (n : ℝ)), pos m.2 + (t : AddCircle (n : ℝ))) v ≠ 0) :
    Sq m v :=
  ⟨tent_seg hn hs0 hs1 (left_ne_zero_of_mul h), tent_seg hn ht0 ht1 (right_ne_zero_of_mul h)⟩

lemma grid_mem [NeZero n] (hn : 7 ≤ n) (z : AddCircle (n : ℝ) × AddCircle (n : ℝ)) :
    grid z ∈ X n := by
  refine ⟨fun v => mul_nonneg (tent_nonneg _) (tent_nonneg _), ?_, ?_⟩
  · unfold grid
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, tent_sum_one hn, mul_one]
  · obtain ⟨x, y⟩ := z
    obtain ⟨m, s, hs0, hs1, rfl⟩ := corner x
    obtain ⟨m', t, ht0, ht1, rfl⟩ := corner y
    intro u v hu hv
    exact (grid_sq (m := (m, m')) hn hs0 hs1.le ht0 ht1.le hu).D hn
      (grid_sq (m := (m, m')) hn hs0 hs1.le ht0 ht1.le hv)

/-- the interpolation map -/
def ofTorus [NeZero n] (hn : 7 ≤ n) : C(AddCircle (n : ℝ) × AddCircle (n : ℝ), X n) :=
  ⟨fun z => ⟨grid z, grid_mem hn z⟩, by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro v
    unfold grid
    exact (tent_cont.comp (continuous_fst.sub continuous_const)).mul
      (tent_cont.comp (continuous_snd.sub continuous_const))⟩

lemma tent_mean [NeZero n] (hn : 7 ≤ n) (m : ZMod n) (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ∑ a, tent (pos m + (s : AddCircle (n : ℝ)) - pos a) * (r (a - m) : ℝ) = s := by
  rw [tent_sum hn m s h0 h1 (fun a => (r (a - m) : ℝ)), sub_self, r_zero, add_sub_cancel_left,
    r_one hn]
  simp

/-- the barycentre of the interpolation weights at `z` is `z` -/
lemma toTorus_ofTorus [NeZero n] (hn : 7 ≤ n) (z : AddCircle (n : ℝ) × AddCircle (n : ℝ)) :
    toTorus hn (ofTorus hn z) = z := by
  obtain ⟨x, y⟩ := z
  obtain ⟨m, s, hs0, hs1, rfl⟩ := corner x
  obtain ⟨m', t, ht0, ht1, rfl⟩ := corner y
  have hu : (ofTorus hn (pos m + (s : AddCircle (n : ℝ)), pos m' + (t : AddCircle (n : ℝ)))).1
      (m, m') ≠ 0 := by
    change tent _ * tent _ ≠ 0
    rw [tent_eq hn m m s hs0 hs1.le, tent_eq hn m' m' t ht0 ht1.le,
      ite_eq_right (succ_ne hn m).symm, ite_eq_right (succ_ne hn m').symm]
    simp only [ite_true, add_zero]
    exact mul_ne_zero (by linarith) (by linarith)
  refine Prod.ext ?_ ?_
  · change cen Prod.fst _ = _
    rw [cen_eq hn short_fst _ hu]
    unfold bary
    congr 2
    change ∑ v : V n, tent _ * tent _ * _ = _
    rw [Fintype.sum_prod_type]
    have : ∀ a b : ZMod n, tent (pos m + (s : AddCircle (n : ℝ)) - pos a)
        * tent (pos m' + (t : AddCircle (n : ℝ)) - pos b) * (r (a - m) : ℝ)
        = tent (pos m + (s : AddCircle (n : ℝ)) - pos a) * (r (a - m) : ℝ)
        * tent (pos m' + (t : AddCircle (n : ℝ)) - pos b) := fun a b => by ring
    simp only [this, ← Finset.mul_sum, tent_sum_one hn, mul_one]
    exact tent_mean hn m s hs0 hs1.le
  · change cen Prod.snd _ = _
    rw [cen_eq hn short_snd _ hu]
    unfold bary
    congr 2
    change ∑ v : V n, tent _ * tent _ * _ = _
    rw [Fintype.sum_prod_type]
    simp only [mul_assoc, ← Finset.mul_sum, tent_mean hn m' t ht0 ht1.le]
    rw [← Finset.sum_mul, tent_sum_one hn, one_mul]

/-! ### The homotopy equivalence -/

/-- the pushing map as a continuous self-map of the realization -/
def pushC [NeZero n] (hn : 7 ≤ n) : C(X n, X n) :=
  ⟨fun p => ⟨push p.1, push_mem hn p.2⟩, by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro w
    have h (v : V n) : Continuous fun p : X n => p.1 v :=
      (continuous_apply v).comp continuous_subtype_val
    have hm (i : Bool) (v : V n) : Continuous fun p : X n => mm p.1 i v := (h _).min (h _)
    have hb (i : Bool) : Continuous fun p : X n =>
        2 * mm p.1 i w - mm p.1 i (w - E i) - mm p.1 i (w + E i) :=
      ((continuous_const.mul (hm i _)).sub (hm i _)).sub (hm i _)
    exact (h w).add ((hb false).add (hb true))⟩

lemma push_homotopic [NeZero n] (hn : 7 ≤ n) : (ContinuousMap.id (X n)).Homotopic (pushC hn) :=
  straight _ _ fun p _ _ hu hv =>
    push_D hn p.2 (hu.elim Or.inl (push_ne hn p.2)) (hv.elim Or.inl (push_ne hn p.2))

/-- in a unit square, the barycentre has coordinates between those of the corners -/
lemma cen_sq [NeZero n] (hn : 7 ≤ n) {φ : V n → ZMod n} (hφ : Short φ) (q : X n) (m : ZMod n)
    (h : ∀ v, q.1 v ≠ 0 → φ v = m ∨ φ v = m + 1) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ cen φ q = pos m + (s : AddCircle (n : ℝ)) := by
  obtain ⟨u, hu⟩ := exists_supp q.2
  have e : cen φ q = bary φ m q.1 := by
    rw [cen_eq hn hφ q hu]
    exact bary_indep hn φ q.2.2.1 ((seg_close hn (Or.inl rfl) (h u hu)).trans (by decide))
      fun v hv => ⟨(seg_close hn (h v hv) (h u hu)).trans (by decide),
        (seg_close hn (h v hv) (Or.inl rfl)).trans (by decide)⟩
  have b : ∀ v, 0 ≤ q.1 v * (r (φ v - m) : ℝ) ∧ q.1 v * (r (φ v - m) : ℝ) ≤ q.1 v := by
    intro v
    have h0 := q.2.1 v
    by_cases hv : q.1 v = 0
    · simp [hv]
    · rcases h v hv with h1 | h1
      · rw [h1, sub_self, r_zero]; simpa using h0
      · rw [h1, add_sub_cancel_left, r_one hn]; simpa using h0
  refine ⟨_, Finset.sum_nonneg fun v _ => (b v).1, ?_, e⟩
  exact (Finset.sum_le_sum fun v _ => (b v).2).trans_eq q.2.2.1

lemma push_grid [NeZero n] (hn : 7 ≤ n) :
    (pushC hn).Homotopic (((ofTorus hn).comp (toTorus hn)).comp (pushC hn)) := by
  refine straight _ _ fun p u v hu hv => ?_
  obtain ⟨m, hm⟩ := square hn (push_mem hn p.2) (push_opp hn p.2)
  obtain ⟨s, hs0, hs1, hs⟩ := cen_sq hn short_fst (pushC hn p) m.1 fun v hv => (hm v hv).1
  obtain ⟨t, ht0, ht1, ht⟩ := cen_sq hn short_snd (pushC hn p) m.2 fun v hv => (hm v hv).2
  have key : ∀ w, (((ofTorus hn).comp (toTorus hn)).comp (pushC hn) p).1 w ≠ 0 → Sq m w := by
    intro w hw
    change grid (cen Prod.fst (pushC hn p), cen Prod.snd (pushC hn p)) w ≠ 0 at hw
    rw [hs, ht] at hw
    exact grid_sq hn hs0 hs1 ht0 ht1 hw
  exact (hu.elim (hm u) (key u)).D hn (hv.elim (hm v) (key v))

/-- a self-map `G` with `P ≃ G ∘ P` and `id ≃ P` is homotopic to the identity -/
lemma homotopic_id {Y : Type*} [TopologicalSpace Y] {P G : C(Y, Y)}
    (h1 : (ContinuousMap.id Y).Homotopic P) (h2 : P.Homotopic (G.comp P)) :
    G.Homotopic (ContinuousMap.id Y) := by
  have h3 : (G.comp (ContinuousMap.id Y)).Homotopic (G.comp P) :=
    ContinuousMap.Homotopic.comp (.refl G) h1
  rw [ContinuousMap.comp_id] at h3
  exact h3.trans (h2.symm.trans h1.symm)

/-- the realization is homotopy equivalent to the torus -/
def equivTorus [NeZero n] (hn : 7 ≤ n) :
    ContinuousMap.HomotopyEquiv (X n) (AddCircle (n : ℝ) × AddCircle (n : ℝ)) where
  toFun := toTorus hn
  invFun := ofTorus hn
  left_inv := homotopic_id (push_homotopic hn) (push_grid hn)
  right_inv := by
    have : (toTorus hn).comp (ofTorus hn) = ContinuousMap.id _ :=
      ContinuousMap.ext (toTorus_ofTorus hn)
    rw [this]

/-! ### The realization of the clique complex is the set `X n` -/

lemma circDist_eq [NeZero n] (a b : ZMod n) : circDist a b = (r (a - b)).natAbs := by
  have ha := ZMod.val_lt a; have hb := ZMod.val_lt b
  have hx := r_bound (a - b)
  have := r_cases (a - b) ((a.val : ℤ) - b.val) (by push_cast; simp) (by omega) (by omega)
  unfold circDist
  omega

lemma leeDist_eq [NeZero n] (u v : V n) : leeDist u v = dd (u.1 - v.1) (u.2 - v.2) := by
  unfold leeDist dd; rw [circDist_eq, circDist_eq]

lemma adj_iff [NeZero n] (u v : V n) : (leeGraph n 2).Adj u v ↔ u ≠ v ∧ D u v := by
  unfold leeGraph
  rw [SimpleGraph.fromRel_adj, leeDist_eq, leeDist_eq]
  exact and_congr_right fun _ => ⟨fun h => h.elim id fun h => D.symm h, Or.inl⟩

/-- a point lies in the convex hull of basis vectors indexed by `s` iff its coordinates are
nonnegative, add up to one, and vanish outside `s` -/
lemma mem_hull {W : Type*} [Fintype W] [DecidableEq W] (s : Finset W) (p : W → ℝ) :
    p ∈ convexHull ℝ ((s.image fun w => (Pi.single w 1 : W → ℝ) : Finset (W → ℝ)) : Set (W → ℝ))
      ↔ (∀ w, 0 ≤ p w) ∧ ∑ w, p w = 1 ∧ ∀ w, p w ≠ 0 → w ∈ s := by
  constructor
  · intro h
    have hc : Convex ℝ {p : W → ℝ | (∀ w, 0 ≤ p w) ∧ ∑ w, p w = 1 ∧ ∀ w, p w ≠ 0 → w ∈ s} := by
      intro p hp q hq a b ha hb hab
      refine ⟨fun w => ?_, ?_, fun w hw => ?_⟩
      · have := hp.1 w; have := hq.1 w
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hp.2.1, hq.2.1, mul_one, hab]
      · by_contra hs
        have h1 : p w = 0 := by by_contra h; exact hs (hp.2.2 w h)
        have h2 : q w = 0 := by by_contra h; exact hs (hq.2.2 w h)
        exact hw (by simp [h1, h2])
    refine convexHull_min ?_ hc h
    intro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    refine ⟨fun v => ?_, by simp, fun v hv => ?_⟩
    · by_cases h : v = w
      · subst h; simp
      · simp [h]
    · by_cases h : v = w
      · rwa [h]
      · simp [h] at hv
  · rintro ⟨h0, h1, h2⟩
    have e : p = ∑ w ∈ s, p w • (Pi.single w 1 : W → ℝ) := by
      ext v
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq]
      split_ifs with h
      · rfl
      · by_contra hv; exact h (h2 v hv)
    rw [e]
    refine (convex_convexHull ℝ _).sum_mem (fun w _ => h0 w) ?_ fun w hw =>
      subset_convexHull ℝ _ (by simpa using ⟨w, hw, rfl⟩)
    rw [← h1]
    exact Finset.sum_subset (Finset.subset_univ s) fun w _ hw => by
      by_contra h; exact hw (h2 w h)

lemma space_eq [NeZero n] : (realization (cliqueComplex (leeGraph n 2))).space = X n := by
  ext p
  rw [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, hp⟩
    obtain ⟨h0, h1, h2⟩ := (mem_hull s p).1 hp
    refine ⟨h0, h1, fun u v hu hv => ?_⟩
    by_cases huv : u = v
    · subst huv; unfold D dd; simp
    · exact ((adj_iff u v).1 (hs.2 (h2 u hu) (h2 v hv) huv)).2
  · intro hp
    refine ⟨_, ⟨Finset.univ.filter fun v => p v ≠ 0, ⟨?_, ?_⟩, rfl⟩,
      (mem_hull _ p).2 ⟨hp.1, hp.2.1, fun w hw => by simpa using hw⟩⟩
    · obtain ⟨u, hu⟩ := exists_supp hp
      exact ⟨u, by simpa using hu⟩
    · intro u hu v hv huv
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
      exact (adj_iff u v).2 ⟨huv, hp.2.2 u v hu hv⟩

end LeeRips

/-! ### Main results -/

/-- For every `n ≥ 7`, the clique complex of the graph on `(ℤ/n)²` joining points at Lee distance
at most `2` is homotopy equivalent to the torus `S¹ × S¹`. -/
theorem leeRips_homotopyEquiv_torus (n : ℕ) [NeZero n] (hn : 7 ≤ n) :
    Nonempty (ContinuousMap.HomotopyEquiv
      (realization (cliqueComplex (leeGraph n 2))).space (Circle × Circle)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have e1 := (Homeomorph.setCongr (LeeRips.space_eq (n := n))).toHomotopyEquiv
  have e2 := ((AddCircle.homeomorphCircle hn0).prodCongr
    (AddCircle.homeomorphCircle hn0)).toHomotopyEquiv
  exact ⟨(e1.trans (LeeRips.equivTorus hn)).trans e2⟩

/-- The question as asked: `n = 7`. -/
theorem leeRips_seven :
    Nonempty (ContinuousMap.HomotopyEquiv
      (realization (cliqueComplex (leeGraph 7 2))).space (Circle × Circle)) :=
  leeRips_homotopyEquiv_torus 7 le_rfl

end
