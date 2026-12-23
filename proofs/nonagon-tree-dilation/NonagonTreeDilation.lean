/-
# The minimum dilation of a spanning tree on the vertices of a regular polygon

TheoremDB P2502 asks: over all spanning trees `T` on the nine vertices of a regular nonagon, is the
minimum of `δ(T) = max_{u ≠ v} d_T(u,v) / ‖u - v‖` equal to `2 sin (4π/9) / sin (π/9)`, the dilation
of a star centred at a vertex?  Here `d_T(u,v)` is the Euclidean length of the path from `u` to `v`
in `T`.

* `NonagonTree.nonagon_min_dilation` : yes, for every regular nonagon (any centre, radius, rotation).
* `NonagonTree.nonagon_min_dilation_unit` : the same for circumradius one, as the source words it.
* `NonagonTree.min_dilation_ngon` : the exact minimum for every regular `n`-gon, `n ≥ 2`.

Lower bound.  Give the chord from vertex `u` to vertex `v` the signed step `s(u,v) = v - u - n t`
with `|s| ≤ n/2` and `s(v,u) = - s(u,v)`.  A tree carries a potential `h` with `h v - h u = s(u,v)`
along every edge.  If `h (i+1) - h i = 1` for all `i < n-1`, then `h (n-1) - h 0 = n-1`; otherwise
some `h (i+1) - h i` is `≡ 1 (mod n)` but not `1`.  Either way two neighbouring vertices have a
potential difference of absolute value at least `n-1`, and by concavity of the sine a chain of chords
with that total is at least as long as the two chords with `⌊n/2⌋` and `n-1-⌊n/2⌋` steps.
-/
module

public import Mathlib

@[expose] public section

open Real SimpleGraph

namespace NonagonTree

/-! ## Definitions -/

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The vertices of the regular `n`-gon with centre `c`, circumradius `r` and rotation `φ`,
numbered counterclockwise. -/
noncomputable def ngon (n : ℕ) (c : Plane) (r φ : ℝ) (k : Fin n) : Plane :=
  !₂[c 0 + r * cos (φ + 2 * π * k / n), c 1 + r * sin (φ + 2 * π * k / n)]

variable {V : Type*}

/-- Euclidean length of a walk when vertex `v` sits at the point `P v`. -/
noncomputable def walkLength (P : V → Plane) {G : SimpleGraph V} {u v : V} (w : G.Walk u v) : ℝ :=
  (w.darts.map fun d => dist (P d.fst) (P d.snd)).sum

/-- `d_T(u,v)`: the Euclidean length of the unique path from `u` to `v` in the tree `T`. -/
noncomputable def treeDist (P : V → Plane) (T : SimpleGraph V) (hT : T.IsTree) (u v : V) : ℝ :=
  walkLength P (hT.existsUnique_path u v).choose

/-- The dilation of the tree `T`: the maximum over all pairs `u ≠ v` of path length divided by
Euclidean distance. -/
noncomputable def dilation (P : V → Plane) (T : SimpleGraph V) (hT : T.IsTree) : ℝ :=
  ⨆ q : {q : V × V // q.1 ≠ q.2}, treeDist P T hT q.1.1 q.1.2 / dist (P q.1.1) (P q.1.2)

/-- The supremum in `dilation` is a maximum: it is attained when there are finitely many vertices,
at least two. -/
theorem dilation_attained [Finite V] [Nontrivial V] (P : V → Plane) (T : SimpleGraph V)
    (hT : T.IsTree) :
    ∃ u v : V, u ≠ v ∧ dilation P T hT = treeDist P T hT u v / dist (P u) (P v) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  have : Nonempty {q : V × V // q.1 ≠ q.2} := ⟨⟨(a, b), hab⟩⟩
  obtain ⟨q, hq⟩ := exists_eq_ciSup_of_finite
    (f := fun q : {q : V × V // q.1 ≠ q.2} =>
      treeDist P T hT q.1.1 q.1.2 / dist (P q.1.1) (P q.1.2))
  exact ⟨q.1.1, q.1.2, q.2, hq.symm⟩

theorem le_dilation [Finite V] (P : V → Plane) (T : SimpleGraph V) (hT : T.IsTree) {u v : V}
    (huv : u ≠ v) : treeDist P T hT u v / dist (P u) (P v) ≤ dilation P T hT :=
  le_ciSup (f := fun q : {q : V × V // q.1 ≠ q.2} =>
    treeDist P T hT q.1.1 q.1.2 / dist (P q.1.1) (P q.1.2)) (Set.finite_range _).bddAbove
    ⟨(u, v), huv⟩

theorem treeDist_eq (P : V → Plane) (T : SimpleGraph V) (hT : T.IsTree) {u v : V}
    (p : T.Walk u v) (hp : p.IsPath) : treeDist P T hT u v = walkLength P p := by
  unfold treeDist
  rw [(hT.existsUnique_path u v).unique (hT.existsUnique_path u v).choose_spec.1 hp]

/-! ## Two facts about the sine -/

lemma sin_le_add {θ M x y z : ℝ} (hθ : 0 ≤ θ) (hM : θ * M ≤ π / 2) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxM : x ≤ M) (hyM : y ≤ M) (hz : 0 ≤ z) (hzM : z ≤ M) (h : z ≤ x + y) :
    sin (θ * z) ≤ sin (θ * x) + sin (θ * y) := by
  have b : ∀ t, 0 ≤ t → t ≤ M → 0 ≤ θ * t ∧ θ * t ≤ π / 2 := fun t h0 h1 =>
    ⟨mul_nonneg hθ h0, (mul_le_mul_of_nonneg_left h1 hθ).trans hM⟩
  have hpi := pi_pos
  have nn : ∀ t, 0 ≤ t → t ≤ M → 0 ≤ sin (θ * t) := fun t h0 h1 =>
    sin_nonneg_of_nonneg_of_le_pi (b t h0 h1).1 (by linarith [(b t h0 h1).2])
  rcases le_total z y with hzy | hzy
  · have : sin (θ * z) ≤ sin (θ * y) :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith [(b z hz hzM).1]) (b y hy hyM).2
        (mul_le_mul_of_nonneg_left hzy hθ)
    linarith [nn x hx hxM]
  · have hx' : z - y ≤ x := by linarith
    have h1 : sin (θ * (z - y)) ≤ sin (θ * x) :=
      sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [(b (z - y) (by linarith) (by linarith)).1]) (b x hx hxM).2
        (mul_le_mul_of_nonneg_left hx' hθ)
    have h2 : sin (θ * z) = sin (θ * (z - y)) * cos (θ * y) + cos (θ * (z - y)) * sin (θ * y) := by
      rw [← sin_add]; ring_nf
    have h3 : sin (θ * (z - y)) * cos (θ * y) ≤ sin (θ * (z - y)) :=
      mul_le_of_le_one_right (nn _ (by linarith) (by linarith)) (cos_le_one _)
    have h4 : cos (θ * (z - y)) * sin (θ * y) ≤ sin (θ * y) :=
      mul_le_of_le_one_left (nn _ hy hyM) (cos_le_one _)
    linarith

lemma sin_conc {θ M x y : ℝ} (hθ : 0 ≤ θ) (hM : θ * M ≤ π / 2) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxM : x ≤ M) (hyM : y ≤ M) (h : M ≤ x + y) :
    sin (θ * M) + sin (θ * (x + y - M)) ≤ sin (θ * x) + sin (θ * y) := by
  have hpi := pi_pos
  rw [sin_add_sin, sin_add_sin]
  have e : (θ * M + θ * (x + y - M)) / 2 = (θ * x + θ * y) / 2 := by ring
  rw [e]
  have hx2 : θ * x ≤ π / 2 := (mul_le_mul_of_nonneg_left hxM hθ).trans hM
  have hy2 : θ * y ≤ π / 2 := (mul_le_mul_of_nonneg_left hyM hθ).trans hM
  have hs : 0 ≤ sin ((θ * x + θ * y) / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
  have hc : cos ((θ * M - θ * (x + y - M)) / 2) ≤ cos ((θ * x - θ * y) / 2) := by
    rw [← cos_abs ((θ * x - θ * y) / 2)]
    have e2 : 0 ≤ θ * (M - x) := mul_nonneg hθ (by linarith)
    have e3 : 0 ≤ θ * (M - y) := mul_nonneg hθ (by linarith)
    have e4 : 0 ≤ θ * (x + y - M) := mul_nonneg hθ (by linarith)
    apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    · linarith
    · rw [abs_le]; constructor <;> linarith
  have := mul_le_mul_of_nonneg_left hc (mul_nonneg zero_le_two hs)
  linarith

/-! ## Chord lengths and signed steps -/

section Steps

variable {n : ℕ}

/-- Signed number of polygon steps from `u` to `v`, between `-n/2` and `n/2`. -/
def step (u v : Fin n) : ℤ :=
  if (n : ℤ) < 2 * ((v : ℤ) - u) then (v : ℤ) - u - n
  else if 2 * ((v : ℤ) - u) < -n then (v : ℤ) - u + n
  else (v : ℤ) - u

lemma step_symm (u v : Fin n) : step v u = -step u v := by
  unfold step; split_ifs <;> omega

lemma step_le (u v : Fin n) : (step u v).natAbs ≤ n / 2 := by
  have := u.2; have := v.2
  unfold step; split_ifs <;> omega

lemma step_mod (u v : Fin n) : ∃ t : ℤ, step u v = (v : ℤ) - u + n * t := by
  unfold step; split_ifs
  · exact ⟨-1, by ring⟩
  · exact ⟨1, by ring⟩
  · exact ⟨0, by ring⟩

lemma dist_ngon (c : Plane) {r : ℝ} (hr : 0 < r) (φ : ℝ) (u v : Fin n) :
    dist (ngon n c r φ u) (ngon n c r φ v) = 2 * r * |sin (π / n * ((v : ℝ) - u))| := by
  have h0 : (0 : ℝ) ≤ 2 * r * |sin (π / n * ((v : ℝ) - u))| := by positivity
  have key : ∑ i, dist (ngon n c r φ u i) (ngon n c r φ v i) ^ 2
      = (2 * r * |sin (π / n * ((v : ℝ) - u))|) ^ 2 := by
    rw [mul_pow, sq_abs, Real.sin_sq_eq_half_sub]
    have e : 2 * (π / n * ((v : ℝ) - u)) = (φ + 2 * π * v / n) - (φ + 2 * π * u / n) := by ring
    rw [e, cos_sub]
    simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs, ngon, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination r ^ 2 * sin_sq_add_cos_sq (φ + 2 * π * u / n)
      + r ^ 2 * sin_sq_add_cos_sq (φ + 2 * π * v / n)
  rw [EuclideanSpace.dist_eq, key, Real.sqrt_sq h0]

lemma dist_mod (c : Plane) {r : ℝ} (hr : 0 < r) (φ : ℝ) (u v : Fin n) (a t : ℤ)
    (ha : a = (v : ℤ) - u + n * t) :
    dist (ngon n c r φ u) (ngon n c r φ v) = 2 * r * |sin (π / n * a)| := by
  have hn : (n : ℝ) ≠ 0 := by have := u.2; exact_mod_cast (by omega : n ≠ 0)
  rw [dist_ngon c hr]
  have e : π / n * ((v : ℝ) - u) = π / n * a - t * π := by
    have : (a : ℝ) = (v : ℝ) - u + n * t := by exact_mod_cast ha
    rw [this]; field_simp; ring
  rw [e, sin_sub_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]

lemma angle_le {k : ℕ} (hn : 0 < n) (hk : k ≤ n / 2) : π / n * k ≤ π / 2 := by
  have h1 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : (2 : ℝ) * k ≤ n := by exact_mod_cast (by omega : 2 * k ≤ n)
  rw [div_mul_eq_mul_div, div_le_div_iff₀ h1 two_pos]
  nlinarith [pi_pos]

lemma dist_step (c : Plane) {r : ℝ} (hr : 0 < r) (φ : ℝ) (u v : Fin n) :
    dist (ngon n c r φ u) (ngon n c r φ v) = 2 * r * sin (π / n * ((step u v).natAbs : ℕ)) := by
  obtain ⟨t, ht⟩ := step_mod u v
  have hn : 0 < n := by have := u.2; omega
  rw [dist_mod c hr φ u v _ t ht]
  have h1 := angle_le hn (step_le u v)
  have h0 : (0 : ℝ) ≤ π / n := by positivity
  have h2 : |π / n * (step u v : ℝ)| = π / n * ((step u v).natAbs : ℕ) := by
    rw [abs_mul, abs_of_nonneg h0, Nat.cast_natAbs, Int.cast_abs]
  rw [abs_sin_eq_sin_abs_of_abs_le_pi (by rw [h2]; linarith [pi_pos]), h2]

/-! ## The cost of a chain of chords -/

lemma sin_add_nat {a b z : ℕ} (hn : 0 < n) (ha : a ≤ n / 2) (hb : b ≤ n / 2) (hz : z ≤ n / 2)
    (h : z ≤ a + b) : sin (π / n * z) ≤ sin (π / n * a) + sin (π / n * b) :=
  sin_le_add (M := ((n / 2 : ℕ) : ℝ)) (by positivity) (angle_le hn le_rfl) (by positivity)
    (by positivity) (by exact_mod_cast ha) (by exact_mod_cast hb) (by positivity)
    (by exact_mod_cast hz) (by exact_mod_cast h)

lemma sin_nat_nonneg {a : ℕ} (hn : 0 < n) (ha : a ≤ n / 2) : 0 ≤ sin (π / n * a) :=
  sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [angle_le hn ha, pi_pos])

/-- Lower bound (in units of the diameter) for the length of a chain of chords whose signed steps
add up to `K`: the first `⌊n/2⌋` steps in one chord, the next ones, up to `n-1` in all, in a second
chord. -/
noncomputable def cost (n K : ℕ) : ℝ :=
  sin (π / n * (min K (n / 2) : ℕ)) + sin (π / n * (min (K - n / 2) (n - 1 - n / 2) : ℕ))

lemma cost_step {a K K' : ℕ} (hn : 0 < n) (ha : a ≤ n / 2) (h : K ≤ a + K') :
    cost n K ≤ sin (π / n * a) + cost n K' := by
  unfold cost
  rcases le_or_gt K (n / 2) with hK | hK
  · have e : min (K - n / 2) (n - 1 - n / 2) = 0 := by omega
    have h1 := sin_add_nat (z := min K (n / 2)) (b := min K' (n / 2)) hn ha (by omega) (by omega)
      (by omega)
    have h2 := sin_nat_nonneg (a := min (K' - n / 2) (n - 1 - n / 2)) hn (by omega)
    rw [e]; simp only [Nat.cast_zero, mul_zero, sin_zero, add_zero]; linarith
  · have e1 : min K (n / 2) = n / 2 := by omega
    rcases le_or_gt K' (n / 2) with hK' | hK'
    · have e2 : min K' (n / 2) = K' := by omega
      have e3 : min (K' - n / 2) (n - 1 - n / 2) = 0 := by omega
      have h1 := sin_conc (θ := π / n) (M := ((n / 2 : ℕ) : ℝ)) (x := a) (y := K') (by positivity)
        (angle_le hn le_rfl) (by positivity) (by positivity) (by exact_mod_cast ha)
        (by exact_mod_cast hK') (by exact_mod_cast (by omega : n / 2 ≤ a + K'))
      have h2 := sin_add_nat (a := 0) (b := a + K' - n / 2)
        (z := min (K - n / 2) (n - 1 - n / 2)) hn (by omega) (by omega) (by omega) (by omega)
      rw [Nat.cast_sub (by omega : n / 2 ≤ a + K'), Nat.cast_add] at h2
      rw [e1, e2, e3]; simp only [Nat.cast_zero, mul_zero, sin_zero, add_zero, zero_add] at h2 ⊢
      linarith
    · have e2 : min K' (n / 2) = n / 2 := by omega
      have h1 := sin_add_nat (a := a) (b := min (K' - n / 2) (n - 1 - n / 2))
        (z := min (K - n / 2) (n - 1 - n / 2)) hn ha (by omega) (by omega) (by omega)
      rw [e1, e2]; linarith

end Steps

/-! ## The potential of a tree -/

lemma exists_potential {T : SimpleGraph V} (hT : T.IsTree) (s : V → V → ℤ)
    (hs : ∀ u v, s v u = -s u v) : ∃ h : V → ℤ, ∀ a b, T.Adj a b → h b - h a = s a b := by
  obtain ⟨r⟩ := hT.connected.nonempty
  choose p hp using fun v => (hT.existsUnique_path r v).exists
  refine ⟨fun v => ((p v).darts.map fun d => s d.fst d.snd).sum, fun a b hab => ?_⟩
  by_cases ha : a ∈ (p b).support
  · have e := hT.isAcyclic.path_concat (hp a) (hp b) hab ha
    simp only [e, Walk.darts_concat, List.concat_eq_append, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  · have hb := hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath (hp a) (hp b) hab ha
    have e := hT.isAcyclic.path_concat (hp b) (hp a) hab.symm hb
    simp only [e, Walk.darts_concat, List.concat_eq_append, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hs a b]
    ring

section Bounds

variable {n : ℕ}

lemma walk_mod {T : SimpleGraph (Fin n)} {h : Fin n → ℤ}
    (hh : ∀ a b, T.Adj a b → h b - h a = step a b) {u v : Fin n} (w : T.Walk u v) :
    ∃ t : ℤ, h v - h u = (v : ℤ) - u + n * t := by
  induction w with
  | nil => exact ⟨0, by ring⟩
  | @cons u x v hadj w ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨t', ht'⟩ := step_mod u x
    exact ⟨t + t', by linarith [hh _ _ hadj]⟩

lemma walk_cost (c : Plane) {r : ℝ} (hr : 0 < r) (φ : ℝ) {T : SimpleGraph (Fin n)}
    {h : Fin n → ℤ} (hh : ∀ a b, T.Adj a b → h b - h a = step a b) {u v : Fin n}
    (w : T.Walk u v) :
    2 * r * cost n (h v - h u).natAbs ≤ walkLength (ngon n c r φ) w := by
  induction w with
  | nil => simp [walkLength, cost]
  | @cons u x v hadj w ih =>
    have hn : 0 < n := by have := u.2; omega
    have e : walkLength (ngon n c r φ) (Walk.cons hadj w)
        = dist (ngon n c r φ u) (ngon n c r φ x) + walkLength (ngon n c r φ) w := by
      simp [walkLength]
    have h1 := cost_step (K := (h v - h u).natAbs) (K' := (h v - h x).natAbs) hn (step_le u x)
      (by have := hh _ _ hadj; omega)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * r)
    rw [e, dist_step c hr]
    linarith

/-- In every tree two neighbouring vertices of the polygon have potentials at least `n-1` apart:
the path between them goes around the centre. -/
lemma exists_far_neighbours (hn : 2 ≤ n) {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {h : Fin n → ℤ} (hh : ∀ a b, T.Adj a b → h b - h a = step a b) :
    ∃ i j : Fin n, i ≠ j ∧ (step i j).natAbs = 1 ∧ n - 1 ≤ (h j - h i).natAbs := by
  by_cases H : ∀ k (hk : k + 1 < n), h ⟨k + 1, hk⟩ - h ⟨k, by omega⟩ = 1
  · have H' : ∀ k (hk : k < n), h ⟨k, hk⟩ = h ⟨0, by omega⟩ + k := by
      intro k
      induction k with
      | zero => intro hk; simp
      | succ k ih => intro hk; have := H k hk; have := ih (by omega); push_cast; omega
    refine ⟨⟨n - 1, by omega⟩, ⟨0, by omega⟩, ?_, ?_, ?_⟩
    · intro e; have := congrArg Fin.val e; simp only at this; omega
    · simp only [step]; split_ifs <;> omega
    · rw [H' (n - 1) (by omega)]; omega
  · push Not at H
    obtain ⟨k, hk, hne⟩ := H
    refine ⟨⟨k, by omega⟩, ⟨k + 1, hk⟩, ?_, ?_, ?_⟩
    · intro e; have := congrArg Fin.val e; simp only at this; omega
    · simp only [step]; split_ifs <;> omega
    · obtain ⟨w⟩ := hT.connected ⟨k, by omega⟩ ⟨k + 1, hk⟩
      obtain ⟨t, ht⟩ := walk_mod hh w
      simp only [Nat.cast_add, Nat.cast_one] at ht
      have ht0 : t ≠ 0 := by rintro rfl; apply hne; linarith
      rcases lt_or_gt_of_ne ht0 with h1 | h1
      · have : (n : ℤ) * t ≤ -n := by nlinarith
        omega
      · have : (n : ℤ) ≤ n * t := by nlinarith
        omega

/-- The minimum dilation: `(sin (π⌊n/2⌋/n) + sin (π(n-1-⌊n/2⌋)/n)) / sin (π/n)`. -/
noncomputable def minDil (n : ℕ) : ℝ :=
  (sin (π / n * (n / 2 : ℕ)) + sin (π / n * (n - 1 - n / 2 : ℕ))) / sin (π / n)

lemma sin_pos_ngon (hn : 2 ≤ n) : 0 < sin (π / n) := by
  have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [pi_pos]

theorem lower_bound (hn : 2 ≤ n) (c : Plane) {r : ℝ} (hr : 0 < r) (φ : ℝ)
    (T : SimpleGraph (Fin n)) (hT : T.IsTree) : minDil n ≤ dilation (ngon n c r φ) T hT := by
  obtain ⟨h, hh⟩ := exists_potential hT step step_symm
  obtain ⟨i, j, hij, hs, hK⟩ := exists_far_neighbours hn hT hh
  refine le_trans ?_ (le_dilation (ngon n c r φ) T hT hij)
  have hp := sin_pos_ngon hn
  have h1 := walk_cost c hr φ hh (hT.existsUnique_path i j).choose
  have e : cost n (h j - h i).natAbs
      = sin (π / n * (n / 2 : ℕ)) + sin (π / n * (n - 1 - n / 2 : ℕ)) := by
    unfold cost
    rw [show min (h j - h i).natAbs (n / 2) = n / 2 by omega,
      show min ((h j - h i).natAbs - n / 2) (n - 1 - n / 2) = n - 1 - n / 2 by omega]
  rw [e] at h1
  rw [dist_step c hr, hs, Nat.cast_one, mul_one, minDil, div_le_div_iff₀ hp (by positivity)]
  have := mul_le_mul_of_nonneg_right h1 hp.le
  unfold treeDist
  linarith

/-- The numerator of `minDil n` as a product. The number `n / 2 - (n - 1 - n / 2)` is `0` for odd
`n` and `1` for even `n`. -/
lemma num_eq (hn : 2 ≤ n) {x : ℝ} (hx : x = π / (2 * n)) :
    sin (π / n * (n / 2 : ℕ)) + sin (π / n * (n - 1 - n / 2 : ℕ))
      = 2 * cos x * cos (x * (n / 2 - (n - 1 - n / 2) : ℕ)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hxn : x * n = π / 2 := by rw [hx]; field_simp
  have hθ : π / n = 2 * x := by rw [hx]; field_simp
  have e1 : (((n / 2 : ℕ) : ℝ) + ((n - 1 - n / 2 : ℕ) : ℝ)) = n - 1 := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast (by omega : n / 2 + (n - 1 - n / 2) + 1 = n)
  have e2 : ((n / 2 : ℕ) : ℝ) - ((n - 1 - n / 2 : ℕ) : ℝ) = (n / 2 - (n - 1 - n / 2) : ℕ) := by
    rw [Nat.cast_sub (by omega : n - 1 - n / 2 ≤ n / 2)]
  rw [← e2, hθ]
  generalize ((n / 2 : ℕ) : ℝ) = A at e1 ⊢
  generalize ((n - 1 - n / 2 : ℕ) : ℝ) = B at e1 ⊢
  have e3 : (2 * x * A + 2 * x * B) / 2 = π / 2 - x := by linear_combination x * e1 + hxn
  have e4 : (2 * x * A - 2 * x * B) / 2 = x * (A - B) := by ring
  rw [sin_add_sin, e3, e4, sin_pi_div_two_sub]

lemma minDil_eq (hn : 2 ≤ n) :
    minDil n = cos (π / (2 * n) * (n / 2 - (n - 1 - n / 2) : ℕ)) / sin (π / (2 * n)) := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 < π / (2 * n) := by positivity
  have hx4 : π / (2 * n) ≤ π / 4 :=
    div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by linarith)
  have hs : sin (π / (2 * n)) ≠ 0 := (sin_pos_of_pos_of_lt_pi hx0 (by linarith [pi_pos])).ne'
  have hc : cos (π / (2 * n)) ≠ 0 :=
    (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).ne'
  rw [minDil, num_eq hn rfl, show π / n = 2 * (π / (2 * n)) by field_simp, sin_two_mul]
  field_simp

/-! ## The star -/

lemma star_ineq (hn : 2 ≤ n) {a b : ℕ} (hab : a < b) (hb : b < n) :
    sin (π / n * a) + sin (π / n * b) ≤ minDil n * sin (π / n * ((b : ℝ) - a)) := by
  have hpi := pi_pos
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  obtain ⟨x, hx⟩ : ∃ x, x = π / (2 * n) := ⟨_, rfl⟩
  have hxn : x * n = π / 2 := by rw [hx]; field_simp
  have hx0 : 0 < x := by rw [hx]; positivity
  have hx4 : x ≤ π / 4 := by nlinarith
  have hθ : π / n = 2 * x := by rw [hx]; field_simp
  have hsx : 0 < sin x := sin_pos_of_pos_of_lt_pi hx0 (by linarith)
  have hcx : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hc2 : 1 ≤ 2 * cos x ^ 2 := by
    have : 0 ≤ cos (2 * x) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    rw [cos_two_mul] at this; linarith
  have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
  have hbn : (b : ℝ) + 1 ≤ n := by exact_mod_cast hb
  have ha0 : (0 : ℝ) ≤ a := by positivity
  have hp := sin_pos_ngon hn
  -- `d` is `0` for odd `n` and `1` for even `n`
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = n / 2 - (n - 1 - n / 2) := ⟨_, rfl⟩
  have hd1 : d ≤ 1 := by omega
  have hnum := num_eq hn hx
  rw [← hd] at hnum
  -- the main inequality after cancelling common factors
  obtain ⟨y, hy⟩ : ∃ y, y = x * ((b : ℝ) - a) := ⟨_, rfl⟩
  have hy0 : x ≤ y := by rw [hy]; nlinarith
  have hy2 : y ≤ π / 2 := by rw [hy]; nlinarith
  have hcy : 0 ≤ cos y := cos_nonneg_of_mem_Icc ⟨by linarith, hy2⟩
  have hdc : cos x ≤ cos (x * d) := by
    apply cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
    have : (d : ℝ) ≤ 1 := by exact_mod_cast hd1
    nlinarith
  have main : sin x * sin (x * ((a : ℝ) + b)) ≤ cos (x * d) * sin y := by
    rcases Nat.lt_or_ge (a + 1) b with h2 | h2
    · have hab2 : (a : ℝ) + 2 ≤ b := by exact_mod_cast h2
      have h3 : sin (2 * x) ≤ sin y := by
        apply sin_le_sin_of_le_of_le_pi_div_two (by linarith) hy2
        rw [hy]; nlinarith
      rw [sin_two_mul] at h3
      have h4 : cos x * (2 * sin x * cos x) ≤ cos (x * d) * sin y :=
        mul_le_mul hdc h3 (by positivity) (by linarith)
      have h5 : sin x * sin (x * ((a : ℝ) + b)) ≤ sin x := mul_le_of_le_one_right hsx.le (sin_le_one _)
      have h6 : sin x ≤ sin x * (2 * cos x ^ 2) := le_mul_of_one_le_right hsx.le hc2
      linarith
    · have hb1 : b = a + 1 := by omega
      have hyx : y = x := by rw [hy, hb1]; push_cast; ring
      rw [hyx, mul_comm]
      apply mul_le_mul_of_nonneg_right _ hsx.le
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · rw [h0]; simpa using sin_le_one _
      · have hd' : d = 1 := by omega
        rw [hd', Nat.cast_one, mul_one, ← cos_pi_div_two_sub, ← cos_abs (π / 2 - _)]
        have e : π / 2 - x * ((a : ℝ) + b) = x * (((n : ℤ) - a - b : ℤ) : ℝ) := by
          push_cast; linear_combination -hxn
        have h6 : (1 : ℝ) ≤ |(((n : ℤ) - a - b : ℤ) : ℝ)| := by
          exact_mod_cast Int.one_le_abs (by omega : (n : ℤ) - a - b ≠ 0)
        apply cos_le_cos_of_nonneg_of_le_pi hx0.le
        · rw [abs_le]; constructor <;> nlinarith
        · rw [e, abs_mul, abs_of_pos hx0]; nlinarith
  rw [minDil, div_mul_eq_mul_div _ (sin (π / n)), le_div_iff₀ hp, hnum, sin_add_sin, hθ, sin_two_mul x,
    show 2 * x * ((b : ℝ) - a) = 2 * y by rw [hy]; ring, sin_two_mul y,
    show (2 * x * (a : ℝ) + 2 * x * b) / 2 = x * (a + b) by ring,
    show (2 * x * (a : ℝ) - 2 * x * b) / 2 = -y by rw [hy]; ring, cos_neg]
  have := mul_le_mul_of_nonneg_left main (by positivity : 0 ≤ 4 * cos x * cos y)
  linarith

lemma one_le_minDil (hn : 2 ≤ n) : 1 ≤ minDil n := by
  rw [minDil, le_div_iff₀ (sin_pos_ngon hn), one_mul]
  have := sin_add_nat (a := n / 2) (b := n - 1 - n / 2) (z := 1) (by omega) le_rfl (by omega)
    (by omega) (by omega)
  simpa using this

/-- Two sides of the triangle `u, z, v` are at most `minDil n` times the third. -/
lemma via_centre (hn : 2 ≤ n) (c : Plane) {r : ℝ} (hr : 0 < r) (φ : ℝ) (z u v : Fin n)
    (hu : u ≠ z) (hv : v ≠ z) (huv : u ≠ v) :
    dist (ngon n c r φ u) (ngon n c r φ z) + dist (ngon n c r φ z) (ngon n c r φ v)
      ≤ minDil n * dist (ngon n c r φ u) (ngon n c r φ v) := by
  have shift : ∀ w : Fin n, w ≠ z → ∃ (a : ℕ) (t : ℤ), a < n ∧ (a : ℤ) = (w : ℤ) - z + n * t := by
    intro w hw
    have := w.2; have := z.2
    rcases lt_or_ge (w : ℕ) z with h | h
    · exact ⟨w + n - z, 1, by omega, by omega⟩
    · exact ⟨w - z, 0, by omega, by omega⟩
  obtain ⟨a, s, ha, has⟩ := shift u hu
  obtain ⟨b, t, hb, hbt⟩ := shift v hv
  have pos : ∀ k : ℕ, k < n → |sin (π / n * ((k : ℤ) : ℝ))| = sin (π / n * k) := by
    intro k hk
    have h1 : (k : ℝ) ≤ n := by exact_mod_cast hk.le
    have h2 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [Int.cast_natCast, abs_of_nonneg]
    apply sin_nonneg_of_nonneg_of_le_pi (by positivity)
    rw [div_mul_eq_mul_div, div_le_iff₀ h2]
    nlinarith [pi_pos]
  rw [dist_comm (ngon n c r φ u) (ngon n c r φ z), dist_mod c hr φ z u a s has,
    dist_mod c hr φ z v b t hbt, pos a ha, pos b hb]
  have hne : a ≠ b := by
    rintro rfl
    have h1 : (u : ℤ) - v = n * (t - s) := by linarith
    have h2 := u.2; have h3 := v.2
    have h4 : t - s = 0 := by
      by_contra h
      rcases lt_or_gt_of_ne h with h | h
      · have : (n : ℤ) * (t - s) ≤ -n := by nlinarith
        omega
      · have : (n : ℤ) ≤ n * (t - s) := by nlinarith
        omega
    rw [h4, mul_zero] at h1
    exact huv (Fin.ext (by omega))
  have h0 : 0 ≤ minDil n := zero_le_one.trans (one_le_minDil hn)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [dist_mod c hr φ u v ((b : ℤ) - a) (t - s) (by linarith)]
    have h1 := star_ineq hn h hb
    have h2 : minDil n * sin (π / n * ((b : ℝ) - a)) ≤ minDil n * |sin (π / n * ((b : ℝ) - a))| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) h0
    push_cast
    nlinarith
  · rw [dist_comm (ngon n c r φ u), dist_mod c hr φ v u ((a : ℤ) - b) (s - t) (by linarith)]
    have h1 := star_ineq hn h ha
    have h2 : minDil n * sin (π / n * ((a : ℝ) - b)) ≤ minDil n * |sin (π / n * ((a : ℝ) - b))| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) h0
    push_cast
    nlinarith

lemma dist_pos_ngon (hn : 2 ≤ n) (c : Plane) {r : ℝ} (hr : 0 < r) (φ : ℝ) {u v : Fin n}
    (huv : u ≠ v) : 0 < dist (ngon n c r φ u) (ngon n c r φ v) := by
  have h1 : (step u v).natAbs ≠ 0 := by
    have h2 := u.2; have h3 := v.2
    have h4 : (u : ℕ) ≠ v := fun h => huv (Fin.ext h)
    unfold step; split_ifs <;> omega
  have hn0 : 0 < n := by omega
  have h5 := angle_le hn0 (step_le u v)
  have h6 : (0 : ℝ) < ((step u v).natAbs : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero h1
  have h7 : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [dist_step c hr]
  have := sin_pos_of_pos_of_lt_pi (x := π / n * ((step u v).natAbs : ℕ)) (by positivity)
    (by linarith [pi_pos])
  positivity

theorem star_le (hn : 2 ≤ n) (c : Plane) {r : ℝ} (hr : 0 < r) (φ : ℝ) (z : Fin n) :
    dilation (ngon n c r φ) (starGraph z) (isTree_starGraph z) ≤ minDil n := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨u, v, huv, e⟩ := dilation_attained (ngon n c r φ) (starGraph z) (isTree_starGraph z)
  have hd := dist_pos_ngon hn c hr φ huv
  rw [e, div_le_iff₀ hd]
  have h1 := mul_le_mul_of_nonneg_right (one_le_minDil hn) hd.le
  by_cases huz : u = z
  · subst huz
    have hadj : (starGraph u).Adj u v := starGraph_center_adj huv
    rw [treeDist_eq _ _ _ (Walk.cons hadj Walk.nil) (by simp [huv])]
    simp only [walkLength, Walk.darts_cons, Walk.darts_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    linarith
  by_cases hvz : v = z
  · subst hvz
    have hadj : (starGraph v).Adj u v := starGraph_center_adj' huv.symm
    rw [treeDist_eq _ _ _ (Walk.cons hadj Walk.nil) (by simp [huv])]
    simp only [walkLength, Walk.darts_cons, Walk.darts_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    linarith
  · have h2 : (starGraph z).Adj u z := starGraph_center_adj' (Ne.symm huz)
    have h3 : (starGraph z).Adj z v := starGraph_center_adj (Ne.symm hvz)
    rw [treeDist_eq _ _ _ (Walk.cons h2 (Walk.cons h3 Walk.nil))
      (by simp [huv, huz, Ne.symm hvz])]
    simp only [walkLength, Walk.darts_cons, Walk.darts_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    exact via_centre hn c hr φ z u v huz hvz huv

theorem star_dilation (hn : 2 ≤ n) (c : Plane) {r : ℝ} (hr : 0 < r) (φ : ℝ) (z : Fin n) :
    dilation (ngon n c r φ) (starGraph z) (isTree_starGraph z) = minDil n :=
  le_antisymm (star_le hn c hr φ z) (lower_bound hn c hr φ _ _)

/-- **Every regular `n`-gon, `n ≥ 2`.** The least dilation of a spanning tree on its vertices is
`minDil n`, and every star centred at a vertex attains it (`star_dilation`). -/
theorem min_dilation_ngon (hn : 2 ≤ n) (c : Plane) {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    IsLeast {d | ∃ (T : SimpleGraph (Fin n)) (hT : T.IsTree), dilation (ngon n c r φ) T hT = d}
      (minDil n) := by
  refine ⟨⟨starGraph ⟨0, by omega⟩, isTree_starGraph _, star_dilation hn c hr φ _⟩, ?_⟩
  rintro d ⟨T, hT, rfl⟩
  exact lower_bound hn c hr φ T hT

end Bounds

/-! ## Closed forms -/

/-- For odd `n` the minimum is `1 / sin (π / (2n))`. -/
theorem minDil_odd {m : ℕ} (hm : 1 ≤ m) :
    minDil (2 * m + 1) = 1 / sin (π / (2 * (2 * m + 1 : ℕ))) := by
  have h := minDil_eq (n := 2 * m + 1) (by omega)
  rw [show (2 * m + 1) / 2 - (2 * m + 1 - 1 - (2 * m + 1) / 2) = 0 by omega] at h
  simpa using h

/-- For even `n` the minimum is `cot (π / (2n))`. -/
theorem minDil_even {m : ℕ} (hm : 1 ≤ m) :
    minDil (2 * m) = cos (π / (2 * (2 * m : ℕ))) / sin (π / (2 * (2 * m : ℕ))) := by
  have h := minDil_eq (n := 2 * m) (by omega)
  rw [show (2 * m) / 2 - (2 * m - 1 - (2 * m) / 2) = 1 by omega] at h
  simpa using h

theorem minDil_nine : minDil 9 = 2 * sin (4 * π / 9) / sin (π / 9) := by
  have e : π / 9 * 4 = 4 * π / 9 := by ring
  norm_num [minDil, e]
  ring

/-! ## The nonagon -/

/-- **TheoremDB P2502, answered yes, for every regular nonagon** (centre `c`, circumradius `r > 0`,
rotation `φ`). The least dilation of a spanning tree on the nine vertices is
`2 sin (4π/9) / sin (π/9)`. -/
theorem nonagon_min_dilation (c : Plane) {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    IsLeast {d | ∃ (T : SimpleGraph (Fin 9)) (hT : T.IsTree), dilation (ngon 9 c r φ) T hT = d}
      (2 * sin (4 * π / 9) / sin (π / 9)) :=
  minDil_nine ▸ min_dilation_ngon (by norm_num) c hr φ

/-- Every star centred at a vertex of the nonagon has exactly this dilation. -/
theorem nonagon_star_dilation (c : Plane) {r : ℝ} (hr : 0 < r) (φ : ℝ) (z : Fin 9) :
    dilation (ngon 9 c r φ) (starGraph z) (isTree_starGraph z)
      = 2 * sin (4 * π / 9) / sin (π / 9) :=
  minDil_nine ▸ star_dilation (by norm_num) c hr φ z

/-- The wording of the source: circumradius one. -/
theorem nonagon_min_dilation_unit :
    IsLeast {d | ∃ (T : SimpleGraph (Fin 9)) (hT : T.IsTree), dilation (ngon 9 0 1 0) T hT = d}
      (2 * sin (4 * π / 9) / sin (π / 9)) :=
  nonagon_min_dilation 0 one_pos 0

/-- The submitted closed form `2 + 4 cos (π/9)`. -/
theorem value_eq : 2 * sin (4 * π / 9) / sin (π / 9) = 2 + 4 * cos (π / 9) := by
  have hs : 0 < sin (π / 9) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have h1 : sin (4 * π / 9) = 4 * sin (π / 9) * cos (π / 9) * (2 * cos (π / 9) ^ 2 - 1) := by
    rw [show 4 * π / 9 = 2 * (2 * (π / 9)) by ring, sin_two_mul, sin_two_mul, cos_two_mul]; ring
  have h2 : (1 : ℝ) / 2 = 4 * cos (π / 9) ^ 3 - 3 * cos (π / 9) := by
    rw [← cos_three_mul, show 3 * (π / 9) = π / 3 by ring, cos_pi_div_three]
  rw [h1, div_eq_iff hs.ne']
  linear_combination (-4 * sin (π / 9)) * h2

/-- The same value once more, as `1 / sin (π/18)`. -/
theorem value_eq' : 2 * sin (4 * π / 9) / sin (π / 9) = 1 / sin (π / 18) := by
  rw [← minDil_nine]
  have h := minDil_odd (m := 4) (by norm_num)
  norm_num at h
  simpa using h

end NonagonTree
