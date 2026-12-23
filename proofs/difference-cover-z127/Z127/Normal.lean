module

public import Z127.Sound

@[expose] public section

namespace Z127

open Finset

/-- the multipliers `u` in `1..126` for which `u*a` is not one of the 40 "exact" classes -/
def UM (a : Nat) : Nat :=
  (List.range 127).foldl (fun s u => if u ≠ 0 ∧ DM.testBit (u * a % 127) = false then s + 2 ^ u else s) 0

def UT : List Nat := (List.range 64).map UM

/-- every three difference classes can be moved off the 40 exact classes by one multiplier -/
def threeCheck (T : List Nat) : Bool :=
  T.tail.all fun a => T.tail.all fun b => T.tail.all fun c => !(Nat.beq (Nat.land (Nat.land a b) c) 0)

theorem threeCheck_UT : threeCheck UT = true := by decide +kernel

theorem UM_spec : ∀ a < 64, ∀ u < 127, (UM a).testBit u = true → u ≠ 0 ∧ DM.testBit (u * a % 127) = false := by
  decide +kernel

theorem UM_lt : ∀ a < 64, UM a < 2 ^ 127 := by decide +kernel

theorem DM_symm : ∀ i < 127, i ≠ 0 → DM.testBit (127 - i) = DM.testBit i := by decide +kernel

theorem DM_one : DM.testBit 1 = true := by decide +kernel

theorem DM_zero : DM.testBit 0 = false := by decide +kernel

theorem exists_mult (a b c : Nat) (ha : 0 < a ∧ a < 64) (hb : 0 < b ∧ b < 64) (hc : 0 < c ∧ c < 64) :
    ∃ u < 127, u ≠ 0 ∧ DM.testBit (u * a % 127) = false ∧ DM.testBit (u * b % 127) = false ∧
      DM.testBit (u * c % 127) = false := by
  have mem : ∀ x, 0 < x ∧ x < 64 → UM x ∈ UT.tail := by
    intro x hx
    have e : UT.tail = (List.range 63).map (fun i => UM (i + 1)) := by
      rw [UT, List.range_succ_eq_map]; simp [Function.comp_def]
    rw [e, List.mem_map]
    exact ⟨x - 1, by simp; omega, by congr 1; omega⟩
  have h := threeCheck_UT
  simp only [threeCheck, List.all_eq_true] at h
  have h1 := h _ (mem a ha) _ (mem b hb) _ (mem c hc)
  have h2 : (UM a &&& UM b) &&& UM c ≠ 0 := by
    intro e
    have e' : Nat.land (Nat.land (UM a) (UM b)) (UM c) = 0 := e
    rw [e'] at h1; exact absurd h1 (by decide)
  obtain ⟨u, hu⟩ := Nat.exists_testBit_of_ne_zero h2
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true] at hu
  have hu127 : u < 127 := by
    by_contra hh
    have : UM a < 2 ^ u := lt_of_lt_of_le (UM_lt a ha.2) (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow this] at hu
    exact absurd hu.1.1 (by simp)
  exact ⟨u, hu127, (UM_spec a ha.2 u hu127 hu.1.1).1, (UM_spec a ha.2 u hu127 hu.1.1).2,
    (UM_spec b hb.2 u hu127 hu.1.2).2, (UM_spec c hc.2 u hu127 hu.2).2⟩

/-- number of ways to write `d` as a difference -/
def rr (A : Finset Z) (d : Z) : Nat := (A.filter fun x => x + d ∈ A).card

theorem sum_rr (A : Finset Z) : ∑ d : Z, rr A d = A.card * A.card := by
  rw [← card_product, card_eq_sum_card_fiberwise (f := fun p : Z × Z => p.2 - p.1) (t := univ)
    (fun _ _ => mem_coe.mpr (mem_univ _))]
  refine sum_congr rfl fun d _ => ?_
  refine card_bij (fun x _ => (x, x + d)) ?_ ?_ ?_
  · intro x hx
    rw [mem_filter] at hx
    simp [hx.1, hx.2]
  · intro x _ y _ h; exact (Prod.ext_iff.mp h).1
  · rintro ⟨x, y⟩ h
    rw [mem_filter, mem_product] at h
    have hy : y = x + d := by rw [← h.2]; ring
    refine ⟨x, ?_, by rw [hy]⟩
    rw [mem_filter]; exact ⟨h.1.1, hy ▸ h.1.2⟩

theorem rr_neg (A : Finset Z) (d : Z) : rr A (-d) = rr A d := by
  refine card_bij (fun x _ => x - d) ?_ ?_ ?_
  · intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨by rw [sub_eq_add_neg]; exact hx.2, by simpa using hx.1⟩
  · intro x _ y _ h; simpa using h
  · intro y hy
    rw [mem_filter] at hy
    exact ⟨y + d, by rw [mem_filter]; exact ⟨hy.2, by simpa using hy.1⟩, by ring⟩

/-- the differences that occur at least twice -/
def EE (A : Finset Z) : Finset Z := univ.filter fun d => d ≠ 0 ∧ 2 ≤ rr A d

theorem card_EE {A : Finset Z} (hc : A.card = 12) (h : ∀ d : Z, ∃ x ∈ A, x + d ∈ A) :
    (EE A).card ≤ 6 := by
  have h0 : rr A 0 = 12 := by
    have : (A.filter fun x => x + 0 ∈ A) = A := by
      apply filter_true_of_mem; intro x hx; simpa using hx
    rw [rr, this, hc]
  have hs := sum_rr A
  rw [hc, ← add_sum_erase _ _ (mem_univ (0 : Z)), h0] at hs
  have hle : ∑ d ∈ univ.erase (0 : Z), (1 + if d ∈ EE A then 1 else 0) ≤ ∑ d ∈ univ.erase (0 : Z), rr A d := by
    refine sum_le_sum fun d hd => ?_
    have hd0 : d ≠ 0 := (mem_erase.mp hd).1
    split_ifs with he
    · exact (mem_filter.mp he).2.2
    · obtain ⟨x, hx, hxd⟩ := h d
      exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hxd⟩⟩
  rw [sum_add_distrib, sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card,
    ← card_filter] at hle
  have hEE : (univ.erase (0 : Z)).filter (fun d => d ∈ EE A) = EE A := by
    ext d
    rw [mem_filter, mem_erase]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨⟨(mem_filter.mp h).2.1, mem_univ _⟩, h⟩
  rw [hEE] at hle
  simp only [smul_eq_mul] at hle
  omega

def half : Finset Z := univ.filter fun d => 0 < d.val ∧ d.val < 64

theorem card_half : 3 ≤ half.card := by decide +kernel

theorem val_neg' {d : Z} (hd : d ≠ 0) : (-d).val = 127 - d.val := by
  rw [ZMod.neg_val, ite_eq_right hd]

theorem DM_neg {d : Z} (h : DM.testBit d.val = true) : DM.testBit (-d).val = true := by
  have hd : d ≠ 0 := by
    rintro rfl; rw [ZMod.val_zero, DM_zero] at h; exact absurd h (by simp)
  rw [val_neg' hd, DM_symm _ d.val_lt (by simpa using hd)]; exact h

/-- one multiplier moves all repeated differences off the exact classes -/
theorem exists_unit {A : Finset Z} (hc : A.card = 12) (h : ∀ d : Z, ∃ x ∈ A, x + d ∈ A) :
    ∃ u : Z, u ≠ 0 ∧ ∀ d ∈ EE A, DM.testBit (u * d).val = false := by
  have h6 := card_EE hc h
  set E := EE A with hE
  have hneg : ∀ d ∈ E, -d ∈ E := by
    intro d hd
    have := (mem_filter.mp hd).2
    exact mem_filter.mpr ⟨mem_univ _, by simpa using this.1, by rw [rr_neg]; exact this.2⟩
  set F := E.filter (fun d => d.val < 64) with hF
  have hsplit : F.card + F.card ≤ 6 := by
    have h1 : (E.filter fun d => ¬ d.val < 64).card = F.card := by
      refine card_bij (fun d _ => -d) ?_ ?_ ?_
      · intro d hd
        rw [mem_filter] at hd ⊢
        have hd0 : d ≠ 0 := (mem_filter.mp hd.1).2.1
        have := d.val_lt
        exact ⟨hneg d hd.1, by rw [val_neg' hd0]; omega⟩
      · intro x _ y _ h; simpa using h
      · intro d hd
        rw [mem_filter] at hd
        have hd0 : d ≠ 0 := (mem_filter.mp hd.1).2.1
        have h' : 0 < d.val := Nat.pos_of_ne_zero (by simpa using hd0)
        exact ⟨-d, by rw [mem_filter, val_neg' hd0]; exact ⟨hneg d hd.1, by omega⟩, by simp⟩
    have h2 := card_filter_add_card_filter_not (s := E) (fun d : Z => d.val < 64)
    rw [h1, ← hF] at h2
    omega
  have hFs : F ⊆ half := by
    intro d hd
    rw [mem_filter] at hd
    have hd0 : d ≠ 0 := (mem_filter.mp hd.1).2.1
    exact mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero (by simpa using hd0), hd.2⟩
  obtain ⟨t, hFt, hts, ht3⟩ := exists_subsuperset_card_eq hFs (by omega : F.card ≤ 3) card_half
  obtain ⟨a, b, c, _, _, _, rfl⟩ := card_eq_three.mp ht3
  have hm : ∀ x ∈ ({a, b, c} : Finset Z), 0 < x.val ∧ x.val < 64 := fun x hx =>
    (mem_filter.mp (hts hx)).2
  obtain ⟨u, hu, hu0, h1, h2, h3⟩ := exists_mult a.val b.val c.val (hm a (by simp)) (hm b (by simp))
    (hm c (by simp))
  have hval : ∀ x : Z, ((u : Z) * x).val = u * x.val % 127 := by
    intro x; rw [ZMod.val_mul, ZMod.val_natCast_of_lt hu]
  have hFu : ∀ d ∈ F, DM.testBit ((u : Z) * d).val = false := by
    intro d hd
    have := hFt hd
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl | rfl <;> rw [hval] <;> assumption
  refine ⟨(u : Z), ?_, ?_⟩
  · rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun hh => absurd (Nat.le_of_dvd (by omega) hh) (by omega)
  · intro d hd
    by_cases hd64 : d.val < 64
    · exact hFu d (mem_filter.mpr ⟨hd, hd64⟩)
    · have hd0 : d ≠ 0 := (mem_filter.mp hd).2.1
      have h' := hFu (-d) (mem_filter.mpr ⟨hneg d hd, by rw [val_neg' hd0]; omega⟩)
      by_contra hh
      have hh : DM.testBit ((u : Z) * d).val = true := by simpa using hh
      have := DM_neg hh
      rw [← mul_neg, h'] at this
      exact absurd this (by simp)

instance : Fact (Nat.Prime 127) := ⟨by norm_num⟩

/-- every 12-element difference basis can be normalised -/
theorem exists_valid {A : Finset Z} (hc : A.card = 12) (h : ∀ d : Z, ∃ x ∈ A, x + d ∈ A) :
    ∃ B : Finset Z, Valid B ∧ (0 : Z) ∈ B ∧ (1 : Z) ∈ B := by
  obtain ⟨u, hu, hE⟩ := exists_unit hc h
  obtain ⟨x₀, hx₀, hx₁⟩ := h u⁻¹
  have hinj : Function.Injective fun x : Z => u * (x - x₀) := by
    intro x y hxy
    have := mul_left_cancel₀ hu hxy
    simpa using this
  have mem : ∀ y : Z, y ∈ A.image (fun x : Z => u * (x - x₀)) ↔ u⁻¹ * y + x₀ ∈ A := by
    intro y
    rw [mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← mul_assoc, inv_mul_cancel₀ hu]; simpa using hx
    · intro hy
      exact ⟨_, hy, by rw [add_sub_cancel_right, ← mul_assoc, mul_inv_cancel₀ hu, one_mul]⟩
  refine ⟨A.image (fun x : Z => u * (x - x₀)), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [card_image_of_injective _ hinj, hc]
  · intro d _
    obtain ⟨x, hx, hxd⟩ := h (u⁻¹ * d)
    refine ⟨u * (x - x₀), mem_image_of_mem _ hx, (mem _).mpr ?_⟩
    have : u⁻¹ * (u * (x - x₀) + d) + x₀ = x + u⁻¹ * d := by
      field_simp; ring
    rw [this]; exact hxd
  · intro d hd x hx y hy hxd hyd
    rw [mem] at hx hy hxd hyd
    by_contra hne
    have hd0 : d ≠ 0 := by
      rintro rfl; rw [ZMod.val_zero, DM_zero] at hd; exact absurd hd (by simp)
    have hin : u⁻¹ * d ∈ EE A := by
      refine mem_filter.mpr ⟨mem_univ _, mul_ne_zero (inv_ne_zero hu) hd0, ?_⟩
      refine one_lt_card.mpr ⟨u⁻¹ * x + x₀, mem_filter.mpr ⟨hx, ?_⟩, u⁻¹ * y + x₀,
        mem_filter.mpr ⟨hy, ?_⟩, ?_⟩
      · rw [show u⁻¹ * x + x₀ + u⁻¹ * d = u⁻¹ * (x + d) + x₀ by ring]; exact hxd
      · rw [show u⁻¹ * y + x₀ + u⁻¹ * d = u⁻¹ * (y + d) + x₀ by ring]; exact hyd
      · intro e
        exact hne (mul_left_cancel₀ (inv_ne_zero hu) (add_right_cancel e))
    have := hE _ hin
    rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul, hd] at this
    exact absurd this (by simp)
  · rw [mem]; simpa using hx₀
  · rw [mem, mul_one, add_comm]; exact hx₁

end Z127
