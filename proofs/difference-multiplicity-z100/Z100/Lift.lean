module

public import Z100.Proof

@[expose] public section

/-! # Stage 3 : no good set has the class sizes modulo 20 given by a sequence of the table -/

open Finset

namespace Z100

/-! ### Moving two chosen elements to the smallest representatives of their classes -/

theorem shear' : ∀ r1 r2 k1 k2 : Fin 5, r1 ≠ r2 → ∃ j s : Fin 5,
    (j.val * r1.val + s.val) % 5 = k1.val ∧ (j.val * r2.val + s.val) % 5 = k2.val := by decide +kernel

theorem shear (r1 : ℕ) (h1 : r1 < 5) (r2 : ℕ) (h2 : r2 < 5) (h : r1 ≠ r2) (k1 : ℕ) (h3 : k1 < 5)
    (k2 : ℕ) (h4 : k2 < 5) : ∃ j < 5, ∃ s < 5, (j * r1 + s) % 5 = k1 ∧ (j * r2 + s) % 5 = k2 := by
  obtain ⟨j, s, h5, h6⟩ := shear' ⟨r1, h1⟩ ⟨r2, h2⟩ ⟨k1, h3⟩ ⟨k2, h4⟩ (by simpa using h)
  exact ⟨j, j.2, s, s.2, h5, h6⟩

theorem cast_eq (a : ZMod 100) (n : ℕ) (h : n % 100 = a.val) : (n : ZMod 100) = a := by
  rw [← ZMod.natCast_zmod_val a, ZMod.natCast_eq_natCast_iff', ← h, Nat.mod_mod]

theorem normalize (A : Finset (ZMod 100)) (hA : Good A) (r1 r2 : ℕ) (hr : r1 % 5 ≠ r2 % 5)
    (a1 a2 : ZMod 100) (h1 : a1 ∈ A) (h2 : a2 ∈ A) (e1 : a1.val % 20 = r1) (e2 : a2.val % 20 = r2) :
    ∃ A', Good A' ∧ A'.card = A.card ∧ (∀ i < 20, cnt 20 A' i = cnt 20 A i) ∧
      ((r1 : ℕ) : ZMod 100) ∈ A' ∧ ((r2 : ℕ) : ZMod 100) ∈ A' := by
  have v1 := ZMod.val_lt a1
  have v2 := ZMod.val_lt a2
  obtain ⟨j, hj, s, _, h3, h4⟩ := shear (r1 % 5) (Nat.mod_lt _ (by norm_num)) (r2 % 5) (Nat.mod_lt _ (by norm_num)) hr
    (a1.val / 20) (by omega) (a2.val / 20) (by omega)
  have hu : ((1 + 20 * j) * (1 + 20 * ((5 - j) % 5))) % 100 = 1 := by interval_cases j <;> rfl
  have m1 : (j * r1 + s) % 5 = a1.val / 20 := by
    rw [← h3, Nat.add_mod, Nat.mul_mod, Nat.add_mod (j * (r1 % 5)), Nat.mul_mod j (r1 % 5), Nat.mod_mod]
  have m2 : (j * r2 + s) % 5 = a2.val / 20 := by
    rw [← h4, Nat.add_mod, Nat.mul_mod, Nat.add_mod (j * (r2 % 5)), Nat.mul_mod j (r2 % 5), Nat.mod_mod]
  refine ⟨tr ((1 + 20 * j : ℕ) : ZMod 100) ((20 * s : ℕ) : ZMod 100) A, tr_good _ _ _ (unit_cast _ _ hu) hA,
    tr_card _ _ _ hu A, ?_, ?_, ?_⟩
  · intro i hi
    rw [tr_cnt 20 (by norm_num) _ _ _ hu A i hi]
    congr 1
    have : (1 + 20 * j) * i + 20 * s = i + 20 * (j * i + s) := by ring
    rw [this]
    omega
  · rw [mem_tr, ← Nat.cast_mul, ← Nat.cast_add, cast_eq a1]
    · exact h1
    · have : (1 + 20 * j) * r1 + 20 * s = r1 + 20 * (j * r1 + s) := by ring
      rw [this]
      omega
  · rw [mem_tr, ← Nat.cast_mul, ← Nat.cast_add, cast_eq a2]
    · exact h2
    · have : (1 + 20 * j) * r2 + 20 * s = r2 + 20 * (j * r2 + s) := by ring
      rw [this]
      omega

/-! ### The options in the tables are complete -/

def bsum (b0 b1 b2 b3 b4 : Bool) (g : ℕ → ℕ) : ℕ :=
  cond b0 (g 0) 0 + cond b1 (g 1) 0 + cond b2 (g 2) 0 + cond b3 (g 3) 0 + cond b4 (g 4) 0

theorem class_sum (A : Finset (ZMod 100)) (F : ℕ → ℕ) (r : ℕ) (hr : r < 20) :
    ∑ a ∈ A.filter (fun a => a.val % 20 = r), F a.val =
      bsum (decide (((r + 20 * 0 : ℕ) : ZMod 100) ∈ A)) (decide (((r + 20 * 1 : ℕ) : ZMod 100) ∈ A))
        (decide (((r + 20 * 2 : ℕ) : ZMod 100) ∈ A)) (decide (((r + 20 * 3 : ℕ) : ZMod 100) ∈ A))
        (decide (((r + 20 * 4 : ℕ) : ZMod 100) ∈ A)) (fun k => F (r + 20 * k)) := by
  have h : ∑ a ∈ A.filter (fun a => a.val % 20 = r), F a.val =
      ∑ k ∈ (range 5).filter (fun k => ((r + 20 * k : ℕ) : ZMod 100) ∈ A), F (r + 20 * k) := by
    apply Finset.sum_nbij' (fun a => a.val / 20) (fun k => ((r + 20 * k : ℕ) : ZMod 100))
    · intro a ha
      rw [mem_filter] at ha
      have v := ZMod.val_lt a
      rw [mem_filter, mem_range]
      refine ⟨by omega, ?_⟩
      rw [cast_eq a _ (by omega)]
      exact ha.1
    · intro k hk
      rw [mem_filter, mem_range] at hk
      rw [mem_filter]
      refine ⟨hk.2, ?_⟩
      rw [ZMod.val_natCast]
      omega
    · intro a ha
      rw [mem_filter] at ha
      have v := ZMod.val_lt a
      exact cast_eq a _ (by omega)
    · intro k hk
      rw [mem_filter, mem_range] at hk
      rw [ZMod.val_natCast]
      omega
    · intro a ha
      rw [mem_filter] at ha
      congr 1
      omega
  rw [h, Finset.sum_filter]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bsum, Bool.cond_decide]

def opt (r : ℕ) (b0 b1 b2 b3 b4 : Bool) : ℕ × ℕ :=
  ((K * bsum b0 b1 b2 b3 b4 fun k => 16 ^ (r + 20 * k)) % (16 ^ 100 - 1),
   (K2 * bsum b0 b1 b2 b3 b4 fun k => 16 ^ (100 - (r + 20 * k))) % (16 ^ 100 - 1))

noncomputable def tabchk (r : ℕ) (b0 b1 b2 b3 b4 : Bool) : Bool :=
  (Nat.beq (bsum b0 b1 b2 b3 b4 (fun _ => 1)) 0 || Nat.ble 4 (bsum b0 b1 b2 b3 b4 (fun _ => 1))) ||
    (decide (opt r b0 b1 b2 b3 b4 ∈ look3 tab0 (r, bsum b0 b1 b2 b3 b4 (fun _ => 1))) &&
      (!b0 || decide (opt r b0 b1 b2 b3 b4 ∈ look3 tab1 (r, bsum b0 b1 b2 b3 b4 (fun _ => 1)))))

theorem tabchk_ok : ∀ r : Fin 20, ∀ b0 b1 b2 b3 b4 : Bool, tabchk r.val b0 b1 b2 b3 b4 = true := by
  decide +kernel

theorem tab_ok (r : ℕ) (hr : r < 20) (b0 b1 b2 b3 b4 : Bool) (h0 : 0 < bsum b0 b1 b2 b3 b4 (fun _ => 1))
    (h4 : bsum b0 b1 b2 b3 b4 (fun _ => 1) < 4) :
    opt r b0 b1 b2 b3 b4 ∈ look3 tab0 (r, bsum b0 b1 b2 b3 b4 (fun _ => 1)) ∧
    (b0 = true → opt r b0 b1 b2 b3 b4 ∈ look3 tab1 (r, bsum b0 b1 b2 b3 b4 (fun _ => 1))) := by
  have h := tabchk_ok ⟨r, hr⟩ b0 b1 b2 b3 b4
  unfold tabchk at h
  have e1 : Nat.beq (bsum b0 b1 b2 b3 b4 (fun _ => 1)) 0 = false := by
    rw [Bool.eq_false_iff]
    intro h'
    have := Nat.eq_of_beq_eq_true h'
    omega
  have e2 : Nat.ble 4 (bsum b0 b1 b2 b3 b4 (fun _ => 1)) = false := by
    rw [Bool.eq_false_iff]
    intro h'
    have := Nat.le_of_ble_eq_true h'
    omega
  rw [e1, e2, Bool.false_or, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun hb => ?_⟩
  have h2 := h.2
  rw [hb] at h2 ⊢
  simpa using h2

/-- contribution of the class `r` modulo 20 -/
def pp (A : Finset (ZMod 100)) (r : ℕ) : ℕ := (K * pk 100 16 (A.filter fun a => a.val % 20 = r)) % (16 ^ 100 - 1)
def qq (A : Finset (ZMod 100)) (r : ℕ) : ℕ := (K2 * qk 100 16 (A.filter fun a => a.val % 20 = r)) % (16 ^ 100 - 1)

theorem opt_mem (A : Finset (ZMod 100)) (r m : ℕ) (hr : r < 20) (hm : cnt 20 A r = m) (h0 : 0 < m) (h4 : m < 4) :
    (pp A r, qq A r) ∈ look3 tab0 (r, m) ∧
      (((r : ℕ) : ZMod 100) ∈ A → (pp A r, qq A r) ∈ look3 tab1 (r, m)) := by
  have hc := class_sum A (fun _ => 1) r hr
  have hp := class_sum A (fun x => 16 ^ x) r hr
  have hq := class_sum A (fun x => 16 ^ (100 - x)) r hr
  have hc' : ∑ a ∈ A.filter (fun a => a.val % 20 = r), 1 = m := by
    rw [← hm]; simp [cnt]
  rw [hc'] at hc
  have h := tab_ok r hr (decide (((r + 20 * 0 : ℕ) : ZMod 100) ∈ A)) (decide (((r + 20 * 1 : ℕ) : ZMod 100) ∈ A))
        (decide (((r + 20 * 2 : ℕ) : ZMod 100) ∈ A)) (decide (((r + 20 * 3 : ℕ) : ZMod 100) ∈ A))
        (decide (((r + 20 * 4 : ℕ) : ZMod 100) ∈ A))
  rw [← hc] at h
  have h' := h h0 h4
  unfold opt at h'
  rw [← hp, ← hq] at h'
  have ep : pk 100 16 (A.filter fun a => a.val % 20 = r) = ∑ a ∈ A.filter (fun a => a.val % 20 = r), 16 ^ a.val := by
    unfold pk
    exact Finset.sum_congr rfl fun a _ => by rw [Nat.mod_eq_of_lt (ZMod.val_lt a)]
  have eq : qk 100 16 (A.filter fun a => a.val % 20 = r) =
      ∑ a ∈ A.filter (fun a => a.val % 20 = r), 16 ^ (100 - a.val) := by
    unfold qk
    exact Finset.sum_congr rfl fun a _ => by rw [Nat.mod_eq_of_lt (ZMod.val_lt a)]
  unfold pp qq
  rw [ep, eq]
  refine ⟨h'.1, fun ha => h'.2 ?_⟩
  simpa using ha

theorem sum_mod_blocks (k M : ℕ) (x : ℕ → ℕ) : ∀ l : List ℕ,
    (l.map fun i => (k * x i) % M).sum ≡ k * (l.map x).sum [MOD M] := by
  intro l
  induction l with
  | nil => simp [Nat.ModEq]
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add]
    exact (Nat.mod_modEq _ _).add ih

theorem stage3_sound (s : Seq) (hw : wf s = true) (hr : ref tab0 tab1 s = true)
    (A : Finset (ZMod 100)) (hA : Good A) (hc : A.card = 14) (hs : ∀ x ∈ s, x.1 < 20 → cnt 20 A x.1 = x.2) :
    False := by
  match s, hw, hr, hs with
  | [], hw, _, _ => simp [wf] at hw
  | [_], hw, _, _ => simp [wf] at hw
  | a :: b :: t, hw, hr, hs =>
    unfold wf at hw
    rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨h1, h2⟩, h3⟩ := hw
    have h1' : a.1 % 5 ≠ b.1 % 5 := by
      intro e
      rw [e, Nat.beq_refl] at h1
      simp at h1
    have h2' : ∀ x ∈ a :: b :: t, x.1 < 20 ∧ 0 < x.2 ∧ x.2 < 4 := by
      intro x hx
      have := h2 x hx
      rw [Bool.and_eq_true, Bool.and_eq_true] at this
      exact ⟨Nat.le_of_ble_eq_true this.1.1, Nat.le_of_ble_eq_true this.1.2, Nat.le_of_ble_eq_true this.2⟩
    have ne : ∀ x ∈ a :: b :: t, ∃ y ∈ A, y.val % 20 = x.1 := by
      intro x hx
      have e := hs x hx (h2' x hx).1
      have : 0 < cnt 20 A x.1 := by rw [e]; exact (h2' x hx).2.1
      obtain ⟨y, hy⟩ := Finset.card_pos.1 this
      rw [mem_filter] at hy
      exact ⟨y, hy⟩
    obtain ⟨a1, ha1, ea1⟩ := ne a (by simp)
    obtain ⟨a2, ha2, ea2⟩ := ne b (by simp)
    obtain ⟨B, hB, hBc, hBs, hBa, hBb⟩ := normalize A hA a.1 b.1 h1' a1 a2 ha1 ha2 ea1 ea2
    have hs' : ∀ x ∈ a :: b :: t, cnt 20 B x.1 = x.2 := fun x hx => by
      rw [hBs x.1 (h2' x hx).1, hs x hx (h2' x hx).1]
    -- blocks are indexed by (forced, class, size)
    let o : Bool × ℕ × ℕ → List (ℕ × ℕ) := fun i => cond i.1 (look3 tab1 i.2) (look3 tab0 i.2)
    let idx : List (Bool × ℕ × ℕ) := (true, a) :: (true, b) :: t.map fun x => (false, x)
    have hidx : idx.map o = look3 tab1 a :: look3 tab1 b :: t.map (look3 tab0) := by
      simp only [idx, o, List.map_cons, List.map_map, Bool.cond_true]
      rfl
    have hfst : idx.map (fun i => i.2.1) = (a :: b :: t).map Prod.fst := by
      simp only [idx, List.map_cons, List.map_map]
      rfl
    have hmem : ∀ i ∈ idx, i.2 ∈ a :: b :: t := by
      intro i hi
      simp only [idx, List.mem_cons, List.mem_map] at hi
      rcases hi with rfl | rfl | ⟨x, hx, rfl⟩
      · simp
      · simp
      · simp [hx]
    have hforced : ∀ i ∈ idx, i.1 = true → ((i.2.1 : ℕ) : ZMod 100) ∈ B := by
      intro i hi
      simp only [idx, List.mem_cons, List.mem_map] at hi
      rcases hi with rfl | rfl | ⟨x, hx, rfl⟩
      · exact fun _ => hBa
      · exact fun _ => hBb
      · intro h; simp at h
    have hr' : go t3 (fun _ => false) (idx.map o) 0 0 = true := by rw [hidx]; exact hr
    have := go_sound t3 (fun _ => false) o (fun i => pp B i.2.1) (fun i => qq B i.2.1) idx 0 0
      (by
        intro i hi
        have hi2 := hmem i hi
        have h := opt_mem B i.2.1 i.2.2 (h2' _ hi2).1 (hs' _ hi2) (h2' _ hi2).2.1 (h2' _ hi2).2.2
        obtain ⟨f, x⟩ := i
        cases f with
        | false => exact h.1
        | true => exact h.2 (hforced _ hi rfl))
      (by
        intro l _ hl
        have hn : (l.map fun i => i.2.1).Nodup := by
          have h5 : (idx.map fun i => i.2.1).Nodup := by rw [hfst]; exact h3
          exact h5.sublist (hl.sublist.map _)
        rw [zero_add, zero_add]
        have e1 : (l.map fun i => pp B i.2.1) = (l.map fun i => i.2.1).map (pp B) := by
          rw [List.map_map]; rfl
        have e2 : (l.map fun i => qq B i.2.1) = (l.map fun i => i.2.1).map (qq B) := by
          rw [List.map_map]; rfl
        rw [e1, e2]
        generalize (l.map fun i => i.2.1) = l' at hn
        apply t3_pass (B.filter fun a => a.val % 20 ∈ l') (hB.mono (Finset.filter_subset _ _))
          (by rw [← hc, ← hBc]; exact Finset.card_filter_le _ _)
        · have h6 := sum_mod_blocks K (16 ^ 100 - 1) (fun r => pk 100 16 (B.filter fun a => a.val % 20 = r)) l'
          have h7 := sum_blocks B (fun a => a.val % 20) (fun a => 16 ^ (a.val % 100)) l' hn
          rw [show (l'.map fun r => pk 100 16 (B.filter fun a => a.val % 20 = r)).sum = 
            pk 100 16 (B.filter fun a => a.val % 20 ∈ l') from h7] at h6
          exact h6
        · have h6 := sum_mod_blocks K2 (16 ^ 100 - 1) (fun r => qk 100 16 (B.filter fun a => a.val % 20 = r)) l'
          have h7 := sum_blocks B (fun a => a.val % 20) (fun a => 16 ^ (100 - a.val % 100)) l' hn
          rw [show (l'.map fun r => qk 100 16 (B.filter fun a => a.val % 20 = r)).sum = 
            qk 100 16 (B.filter fun a => a.val % 20 ∈ l') from h7] at h6
          exact h6)
      hr'
    simp at this

end Z100
