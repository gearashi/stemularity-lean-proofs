module

public import FiveDist.Correct
public import FiveDist.Runs0
public import FiveDist.Runs1
public import FiveDist.Runs2
public import FiveDist.Runs3

@[expose] public section
/-
Problem 075 (TheoremDB P3646): the largest subset of the 10 x 10 grid whose points determine at
most five distances has 9 points.
-/
set_option autoImplicit false
namespace FiveDist

/-! ### Grid points as numbers -/

theorem index_table : ∀ a < 19, ∀ b < 19, ¬(a = 9 ∧ b = 9) →
    valid (40 * a + b + 31) = true ∧
      nsq (40 * a + b + 31) = (((a : ℤ) - 9) ^ 2 + ((b : ℤ) - 9) ^ 2).toNat := by
  decide +kernel

theorem full_table : ∀ a < 19, ∀ b < 19, 400 < 40 * a + b + 31 →
    bt FULL (40 * a + b + 31 - 400) = true := by
  decide +kernel

theorem index_spec {x y : ℤ} (hx : -9 ≤ x ∧ x ≤ 9) (hy : -9 ≤ y ∧ y ≤ 9) (h : ¬(x = 0 ∧ y = 0))
    {j : ℕ} (hj : (j : ℤ) = 40 * x + y + 400) :
    valid j = true ∧ nsq j = (x ^ 2 + y ^ 2).toNat ∧ (400 < j → bt FULL (j - 400) = true) := by
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ x + 9 by omega)
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ y + 9 by omega)
  have hj' : j = 40 * a + b + 31 := by omega
  have ht := index_table a (by omega) b (by omega) (by omega)
  have hf := full_table a (by omega) b (by omega)
  rw [show (a : ℤ) - 9 = x by omega, show (b : ℤ) - 9 = y by omega, ← hj'] at ht
  rw [← hj'] at hf
  exact ⟨ht.1, ht.2, hf⟩

/-- The kernel runs cover every first point. -/
theorem all_rows {u : ℕ} (hu : u < 370) (hF : bt FULL u = true) : row u 370 = true := by
  rcases lt_or_ge u 34 with h | h0
  · exact rows_sound 0 34 run0 u (by omega) (by omega) hF
  rcases lt_or_ge u 45 with h | h1
  · exact rows_sound 34 11 run1 u (by omega) (by omega) hF
  rcases lt_or_ge u 77 with h | h2
  · exact rows_sound 45 32 run2 u (by omega) (by omega) hF
  rcases lt_or_ge u 116 with h | h3
  · exact rows_sound 77 39 run3 u (by omega) (by omega) hF
  rcases lt_or_ge u 154 with h | h4
  · exact rows_sound 116 38 run4 u (by omega) (by omega) hF
  rcases lt_or_ge u 195 with h | h5
  · exact rows_sound 154 41 run5 u (by omega) (by omega) hF
  rcases lt_or_ge u 274 with h | h6
  · exact rows_sound 195 79 run6 u (by omega) (by omega) hF
  · exact rows_sound 274 96 run7 u (by omega) (by omega) hF

/-- The bound for integer points. `E` is any set of at most five numbers that contains all
squared distances. -/
theorem int_bound (A : Finset (ℤ × ℤ))
    (hA : ∀ p ∈ A, (0 ≤ p.1 ∧ p.1 ≤ 9) ∧ (0 ≤ p.2 ∧ p.2 ≤ 9)) (E : Finset ℕ) (hE : E.card ≤ 5)
    (h : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2).toNat ∈ E) :
    A.card ≤ 9 := by
  by_contra hcard
  have hne : A.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨o, ho, hmin⟩ := Finset.exists_min_image A (fun p => 40 * p.1 + p.2) hne
  set c : ℤ × ℤ → ℕ := fun p => (40 * p.1 + p.2 - (40 * o.1 + o.2)).toNat with hc
  have hcv : ∀ p ∈ A, (c p : ℤ) = 40 * p.1 + p.2 - (40 * o.1 + o.2) := by
    intro p hp
    have := hmin p hp
    simp only [hc]
    omega
  have hinj : Set.InjOn c A := by
    intro p hp q hq hpq
    have h1 := hcv p hp
    have h2 := hcv q hq
    have h3 := hA p hp
    have h4 := hA q hq
    rw [hpq] at h1
    ext <;> omega
  have hrange : ∀ p ∈ A, c p < 370 := by
    intro p hp
    have h1 := hcv p hp
    have h3 := hA p hp
    have h4 := hA o ho
    omega
  have hpair : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → valid (c q + 400 - c p) = true ∧
      nsq (c q + 400 - c p) = ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2).toNat ∧
      (400 < c q + 400 - c p → bt FULL (c q + 400 - c p - 400) = true) := by
    intro p hp q hq hpq
    have h1 := hcv p hp
    have h2 := hcv q hq
    have h3 := hA p hp
    have h4 := hA q hq
    have h5 := hrange p hp
    refine index_spec (by omega) (by omega) (fun hz => hpq ?_) (by omega)
    ext <;> omega
  have hco : c o = 0 := by simp [hc]
  set T := A.image c with hT
  have hTcard : T.card = A.card := Finset.card_image_of_injOn hinj
  have hG : Good T E := by
    refine ⟨hE, ?_, ?_, ?_⟩
    · intro u hu
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hu
      have := hrange p hp
      omega
    · intro u hu v hv huv
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hv
      exact (hpair p hp q hq (fun he => huv (he ▸ rfl))).1
    · intro u hu v hv huv
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hv
      have hpq : p ≠ q := fun he => huv (he ▸ rfl)
      rw [(hpair p hp q hq hpq).2.1]
      exact h p hp q hq hpq
  have h0 : 0 ∈ T := Finset.mem_image.2 ⟨o, ho, hco⟩
  have hF : ∀ w ∈ T, w ≠ 0 → bt FULL w = true := by
    intro w hw hw0
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hw
    have hop : o ≠ p := fun he => hw0 (he ▸ hco)
    have := (hpair o ho p hp hop).2.2
    rw [hco] at this
    simpa using this (by omega)
  have hlt : ∀ w ∈ T, w < 370 := by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hw
    exact hrange p hp
  -- nine points and at most five distances from `0`: two of them are equally far from `0`
  obtain ⟨u, hu, v, hv, huv, hn⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := T.erase 0) (t := E) (f := fun w => nsq (w + 400))
    (by rw [Finset.card_erase_of_mem h0]; omega)
    (fun w hw => by
      have hw' := Finset.mem_erase.1 hw
      exact hG.mem 0 h0 w hw'.2 (Ne.symm hw'.1))
  obtain ⟨hu0, huT⟩ := Finset.mem_erase.1 hu
  obtain ⟨hv0, hvT⟩ := Finset.mem_erase.1 hv
  have key : ∀ u ∈ T, ∀ v ∈ T, u ≠ 0 → v ≠ 0 → u < v → nsq (u + 400) = nsq (v + 400) → False := by
    intro u hu v hv hu0 hv0 huv hn
    have hr := all_rows (hlt u hu) (hF u hu hu0)
    have hs := row_sound u 370 hr v (hlt v hv) (hF v hv hv0) huv hn
    have := start_sound hG h0 hF hu hv (Ne.symm hu0) (Ne.symm hv0) (by omega) hs
    omega
  rcases Nat.lt_or_gt_of_ne huv with hlt' | hlt'
  · exact key u huT v hvT hu0 hv0 hlt' hn
  · exact key v hvT u huT hv0 hu0 hlt' hn.symm

/-! ### The exact statement, with Euclidean distances -/

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The grid `{0, ..., 9}²` in the plane. -/
def grid : Set Plane := {p | ∀ i, ∃ n : ℕ, n ≤ 9 ∧ p i = n}

/-- The distances between distinct points of `A`. -/
def distances (A : Finset Plane) : Set ℝ := {d | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q}

theorem dist_sq (p q : Plane) : dist p q ^ 2 = (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  ring

theorem upper (A : Finset Plane) (hA : ↑A ⊆ grid) (hd : (distances A).encard ≤ 5) :
    A.card ≤ 9 := by
  classical
  have hfin : (distances A).Finite := Set.finite_of_encard_le_coe (k := 5) hd
  have hc5 : hfin.toFinset.card ≤ 5 := by
    rw [hfin.encard_eq_coe_toFinset_card] at hd
    exact_mod_cast hd
  set f : Plane → ℤ × ℤ := fun p => (⌊p 0⌋, ⌊p 1⌋) with hf
  have hcoord : ∀ p ∈ A, ∀ i, (0 ≤ ⌊p i⌋ ∧ ⌊p i⌋ ≤ 9) ∧ p i = (⌊p i⌋ : ℝ) := by
    intro p hp i
    obtain ⟨n, hn, he⟩ := hA hp i
    rw [he, Int.floor_natCast]
    refine ⟨by omega, by simp⟩
  have hinj : Set.InjOn f A := by
    intro p hp q hq hpq
    have h0 : ⌊p 0⌋ = ⌊q 0⌋ := congrArg Prod.fst hpq
    have h1 : ⌊p 1⌋ = ⌊q 1⌋ := congrArg Prod.snd hpq
    ext i
    fin_cases i
    · change p 0 = q 0
      rw [(hcoord p hp 0).2, (hcoord q hq 0).2, h0]
    · change p 1 = q 1
      rw [(hcoord p hp 1).2, (hcoord q hq 1).2, h1]
  rw [← Finset.card_image_of_injOn hinj]
  refine int_bound (A.image f) ?_ (hfin.toFinset.image fun d => ⌊d ^ 2⌋.toNat)
    (Finset.card_image_le.trans hc5) ?_
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨(hcoord p hp 0).1, (hcoord p hp 1).1⟩
  · intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    have hpq : p ≠ q := fun he => hxy (he ▸ rfl)
    refine Finset.mem_image.2 ⟨dist p q, hfin.mem_toFinset.2 ⟨p, hp, q, hq, hpq, rfl⟩, ?_⟩
    have : dist p q ^ 2 = (((⌊q 0⌋ - ⌊p 0⌋) ^ 2 + (⌊q 1⌋ - ⌊p 1⌋) ^ 2 : ℤ) : ℝ) := by
      rw [dist_sq, (hcoord p hp 0).2, (hcoord q hq 0).2, (hcoord p hp 1).2, (hcoord q hq 1).2]
      push_cast
      simp
    simp only [this, Int.floor_intCast, hf]

/-- The point `(a, b)`. -/
noncomputable def pt (x : ℕ × ℕ) : Plane := !₂[(x.1 : ℝ), (x.2 : ℝ)]

/-- The 3 x 3 square `{0, 1, 2}²`. -/
noncomputable def square : Finset Plane := (Finset.range 3 ×ˢ Finset.range 3).map
  ⟨pt, fun x y h => by
    have h0 := congrArg (fun p : Plane => p 0) h
    have h1 := congrArg (fun p : Plane => p 1) h
    simp only [pt] at h0 h1
    ext
    · simpa using h0
    · simpa using h1⟩

theorem square_card : square.card = 9 := by simp [square]

theorem square_grid : ↑square ⊆ grid := by
  intro p hp
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hp)
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx
  intro i
  fin_cases i
  · exact ⟨x.1, by omega, by change pt x 0 = _; simp [pt]⟩
  · exact ⟨x.2, by omega, by change pt x 1 = _; simp [pt]⟩

theorem square_table : ∀ x ∈ Finset.range 3 ×ˢ Finset.range 3, ∀ y ∈ Finset.range 3 ×ˢ Finset.range 3,
    x ≠ y → ∃ s ∈ ({1, 2, 4, 5, 8} : Finset ℕ),
      ((y.1 : ℤ) - x.1) ^ 2 + ((y.2 : ℤ) - x.2) ^ 2 = s := by decide

theorem square_distances : (distances square).encard ≤ 5 := by
  have hsub : distances square ⊆
      (({1, 2, 4, 5, 8} : Finset ℕ).image fun s : ℕ => Real.sqrt s : Finset ℝ) := by
    rintro d ⟨p, hp, q, hq, hpq, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hq
    obtain ⟨s, hs, he⟩ := square_table x hx y hy (fun h => hpq (h ▸ rfl))
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨s, hs, ?_⟩)
    have h2 := dist_sq (pt x) (pt y)
    have h3 : dist (pt x) (pt y) ^ 2 = (s : ℝ) := by
      rw [h2]
      simp only [pt]
      have := congrArg (fun z : ℤ => (z : ℝ)) he
      push_cast at this
      simpa using this
    change Real.sqrt s = dist (pt x) (pt y)
    rw [← h3, Real.sqrt_sq dist_nonneg]
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast Finset.card_image_le

/-- **Answer to TheoremDB P3646.** The largest number of points in a subset of `{0, ..., 9}²`
that determines at most five distances is 9. -/
theorem largest_five_distance_subset :
    IsGreatest {m : ℕ | ∃ A : Finset Plane, ↑A ⊆ grid ∧ (distances A).encard ≤ 5 ∧ A.card = m} 9 := by
  refine ⟨⟨square, square_grid, square_distances, square_card⟩, ?_⟩
  rintro m ⟨A, hA, hd, rfl⟩
  exact upper A hA hd

end FiveDist
