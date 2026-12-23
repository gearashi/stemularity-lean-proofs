module

public import Z100.Tables

@[expose] public section

/-! # What the three searches prove -/

open Finset

namespace Z100

/-! ### Class sizes modulo `m` are digits of `pk` -/

theorem pk_class (m b : ℕ) (A : Finset (ZMod 100)) (i : ℕ) :
    ∑ a ∈ A.filter (fun a => a.val % m = i), b ^ (a.val % m) = cnt m A i * b ^ i := by
  rw [Finset.sum_congr rfl (g := fun _ => b ^ i)]
  · rw [Finset.sum_const, smul_eq_mul]; rfl
  · intro a ha; rw [(mem_filter.1 ha).2]

theorem qk_class (m b : ℕ) (A : Finset (ZMod 100)) (i : ℕ) :
    ∑ a ∈ A.filter (fun a => a.val % m = i), b ^ (m - a.val % m) = cnt m A i * b ^ (m - i) := by
  rw [Finset.sum_congr rfl (g := fun _ => b ^ (m - i))]
  · rw [Finset.sum_const, smul_eq_mul]; rfl
  · intro a ha; rw [(mem_filter.1 ha).2]

theorem pk_digits (m b : ℕ) (hm : 0 < m) (A : Finset (ZMod 100)) :
    pk m b A = ∑ t ∈ range m, cnt m A t * b ^ t := by
  unfold pk
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : ZMod 100 => a.val % m)
      (t := range m) (fun a _ => Finset.mem_range.2 (Nat.mod_lt _ hm))]
  exact Finset.sum_congr rfl fun t _ => pk_class m b A t

theorem cnt_le_card (m : ℕ) (A : Finset (ZMod 100)) (i : ℕ) : cnt m A i ≤ A.card :=
  Finset.card_filter_le _ _

theorem dig_pk (m : ℕ) (hm : 0 < m) (A : Finset (ZMod 100)) (hc : A.card < 256) (i : ℕ) (hi : i < m) :
    dig (pk m 256 A) i = cnt m A i := by
  have := digit_eq 256 (by norm_num) (fun t => cnt m A t) m
    (fun t _ => lt_of_le_of_lt (cnt_le_card m A t) hc) i hi
  rw [← pk_digits m 256 hm A] at this
  exact this

theorem pk_mod (m : ℕ) (A : Finset (ZMod 100)) (hc : A.card < 255) : pk m 256 A % 255 = A.card := by
  have h : pk m 256 A ≡ ∑ a ∈ A, 1 [MOD 255] := by
    unfold pk
    apply Nat.ModEq.sum
    intro a _
    have : 256 ≡ 1 [MOD 255] := by decide
    simpa using this.pow (a.val % m)
  unfold Nat.ModEq at h
  rw [h]
  simp [Nat.mod_eq_of_lt hc]

theorem cnt_sq_le (m : ℕ) (hm : 0 < m) (hd : m ∣ 100) (A : Finset (ZMod 100)) (i : ℕ) (hi : i < m) :
    cnt m A i * cnt m A i ≤ c m A 0 := by
  unfold cnt c
  rw [← Finset.card_product]
  apply Finset.card_le_card
  rintro ⟨x, y⟩ h
  simp only [mem_product, mem_filter] at h ⊢
  refine ⟨⟨h.1.1, h.2.1⟩, ?_⟩
  rw [← sub_val_mod m hm hd, h.1.2, h.2.2]
  have : i + (m - i) = m := by omega
  rw [this, Nat.mod_self]

/-! ### The digit tests never cut a valid branch -/

theorem fib10 : ∀ t < 10, ((univ : Finset (ZMod 100)).filter (fun u => u.val % 10 = t)).card = 10 := by
  decide +kernel
theorem fib20 : ∀ t < 20, ((univ : Finset (ZMod 100)).filter (fun u => u.val % 20 = t)).card = 5 := by
  decide +kernel
theorem fib100 : ∀ t < 100, ((univ : Finset (ZMod 100)).filter (fun u => u.val % 100 = t)).card = 1 := by
  decide +kernel

theorem land128 : ∀ x < 128, x &&& 128 = 0 := by decide +kernel

theorem t1_pass (B : Finset (ZMod 100)) (hB : Good B) (hc : B.card ≤ 14) :
    t1 (pk 10 256 B) (qk 10 256 B) = true := by
  have h0 := c_zero_le 10 10 (by norm_num) fib10 B hB
  have ht := fun t h h' => c_le 10 10 fib10 B hB t h h'
  have hb : ∀ t < 10, c 10 B t + (if t = 0 then 95 else 107) < 128 := by
    intro t h
    split_ifs with e
    · subst e; omega
    · have := ht t h e; omega
  apply dt_pass 8 10 _ _ _ _ (c 10 B) (fun t => if t = 0 then 95 else 107) (fun _ => 128)
  · norm_num
  · decide +kernel
  · decide +kernel
  · norm_num
  · exact pk_mul_qk 10 256 (by norm_num) (by norm_num) (by norm_num) B
  · intro t h; have := hb t h; norm_num; omega
  · intro t _; norm_num
  · intro t h; exact land128 _ (hb t h)

theorem t2_pass (B : Finset (ZMod 100)) (hB : Good B) (hc : B.card ≤ 14) :
    t2 (pk 20 256 B) (qk 20 256 B) = true := by
  have h0 := c_zero_le 20 5 (by norm_num) fib20 B hB
  have ht := fun t h h' => c_le 20 5 fib20 B hB t h h'
  have hb : ∀ t < 20, c 20 B t + (if t = 0 then 105 else 117) < 128 := by
    intro t h
    split_ifs with e
    · subst e; omega
    · have := ht t h e; omega
  apply dt_pass 8 20 _ _ _ _ (c 20 B) (fun t => if t = 0 then 105 else 117) (fun _ => 128)
  · norm_num
  · decide +kernel
  · decide +kernel
  · norm_num
  · exact pk_mul_qk 20 256 (by norm_num) (by norm_num) (by norm_num) B
  · intro t h; have := hb t h; norm_num; omega
  · intro t _; norm_num
  · intro t h; exact land128 _ (hb t h)

theorem land8 : ∀ x < 8, x &&& 8 = 0 := by decide +kernel

/-- here the numbers are multiplied by `K` and `K2`, with `K * K2 = 1` modulo `16^100 - 1` -/
theorem t3_pass (B : Finset (ZMod 100)) (hB : Good B) (hc : B.card ≤ 14) (P Q : ℕ)
    (hP : P ≡ K * pk 100 16 B [MOD 16 ^ 100 - 1]) (hQ : Q ≡ K2 * qk 100 16 B [MOD 16 ^ 100 - 1]) :
    t3 P Q = true := by
  have h0 := c_zero_le 100 1 (by norm_num) fib100 B hB
  have ht := fun t h h' => c_le 100 1 fib100 B hB t h h'
  apply dt_pass 4 100 _ _ _ _ (c 100 B) (fun t => if t = 0 then 0 else 5) (fun t => if t = 0 then 0 else 8)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num
  · have e : (16 : ℕ) ^ 100 - 1 = 
        2582249878086908589655919172003011874329705792829223512830659356540647622016841194629645353280137831435903171972747493375 := by
      norm_num
    rw [← e]
    have h1 := pk_mul_qk 100 16 (by norm_num) (by norm_num) (by norm_num) B
    have h2 : K * K2 ≡ 1 [MOD 16 ^ 100 - 1] := by unfold Nat.ModEq K K2; decide +kernel
    have h3 : Nat.mul P Q ≡ (K * pk 100 16 B) * (K2 * qk 100 16 B) [MOD 16 ^ 100 - 1] := hP.mul hQ
    have h4 : (K * pk 100 16 B) * (K2 * qk 100 16 B) = (K * K2) * (pk 100 16 B * qk 100 16 B) := by ring
    rw [h4] at h3
    have h5 := h3.trans (h2.mul h1)
    rw [one_mul] at h5
    exact h5
  · intro t h
    split_ifs with e
    · subst e; norm_num; omega
    · have := ht t h e; norm_num; omega
  · intro t _; split_ifs <;> norm_num
  · intro t h
    split_ifs with e
    · exact Nat.and_zero _
    · have := ht t h e
      exact land8 _ (by omega)

/-! ### Stage 1 -/

theorem mem_idx10 (i : ℕ) : i ∈ idx10 ↔ i < 10 := by
  unfold idx10
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem idx10_nodup : idx10.Nodup := by decide

/-- `A'` has the class sizes modulo 10 given by the digits of `e` -/
theorem stage1_sound (tab : List ℕ) (cert : Tree)
    (hgo : go t1 (leaf1 tab cert) (idx10.map o1) 0 0 = true)
    (A : Finset (ZMod 100)) (hA : Good A) (hc : A.card = 14) :
    ∃ e, (e ∈ tab ∨ e = 0) ∧ ∃ A', Good A' ∧ A'.card = 14 ∧ ∀ i < 10, cnt 10 A' i = dig e i := by
  have hle : ∀ i < 10, cnt 10 A i ≤ 5 := by
    intro i hi
    have h1 := cnt_sq_le 10 (by norm_num) (by norm_num) A i hi
    have h2 := c_zero_le 10 10 (by norm_num) fib10 A hA
    by_contra h
    have h3 : 6 ≤ cnt 10 A i := by omega
    have h4 := Nat.mul_le_mul h3 h3
    omega
  have hs : ∀ l : List ℕ, l.Nodup →
      (l.map fun i => cnt 10 A i * 256 ^ i).sum = pk 10 256 (A.filter fun a => a.val % 10 ∈ l) ∧
      (l.map fun i => cnt 10 A i * 256 ^ (10 - i)).sum = qk 10 256 (A.filter fun a => a.val % 10 ∈ l) := by
    intro l hl
    constructor
    · rw [show (fun i => cnt 10 A i * 256 ^ i) = fun i => _ from funext fun i => (pk_class 10 256 A i).symm]
      exact sum_blocks A (fun a => a.val % 10) (fun a => 256 ^ (a.val % 10)) l hl
    · rw [show (fun i => cnt 10 A i * 256 ^ (10 - i)) = fun i => _ from
        funext fun i => (qk_class 10 256 A i).symm]
      exact sum_blocks A (fun a => a.val % 10) (fun a => 256 ^ (10 - a.val % 10)) l hl
  have h := go_sound t1 (leaf1 tab cert) o1 (fun i => cnt 10 A i * 256 ^ i)
    (fun i => cnt 10 A i * 256 ^ (10 - i)) idx10 0 0
    (by
      intro i hi
      have h5 := hle i ((mem_idx10 i).1 hi)
      unfold o1
      rw [List.mem_map]
      refine ⟨cnt 10 A i, ?_, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega)
    (by
      intro l _ hl
      have hn : l.Nodup := idx10_nodup.sublist hl.sublist
      rw [zero_add, zero_add, (hs l hn).1, (hs l hn).2]
      apply t1_pass _ (hA.mono (Finset.filter_subset _ _))
      rw [← hc]
      exact Finset.card_filter_le _ _)
    hgo
  rw [zero_add, (hs idx10 idx10_nodup).1] at h
  have hall : (A.filter fun a => a.val % 10 ∈ idx10) = A := by
    apply Finset.filter_true_of_mem
    intro a _
    rw [mem_idx10]
    exact Nat.mod_lt _ (by norm_num)
  rw [hall] at h
  have h14 : Nat.beq (Nat.mod (pk 10 256 A) 255) 14 = true := by
    have : Nat.mod (pk 10 256 A) 255 = 14 := by rw [← hc]; exact pk_mod 10 A (by omega)
    rw [this]; rfl
  unfold leaf1 at h
  rw [h14] at h
  change ok1 tab (pk 10 256 A) (look cert (pk 10 256 A)) = true at h
  generalize look cert (pk 10 256 A) = z at h
  unfold ok1 at h
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨_, h2⟩, h3⟩ := h
  have hu : (cu z * cw z) % 100 = 1 := Nat.eq_of_beq_eq_true h2
  refine ⟨nth 0 tab (cj z), nth_mem 0 tab _, tr (cu z) (cv z) A, tr_good _ _ _ (unit_cast _ _ hu) hA, ?_, ?_⟩
  · rw [tr_card _ _ _ hu, hc]
  · intro i hi
    have h4 := Nat.eq_of_beq_eq_true (h3 i ((mem_idx10 i).2 hi))
    rw [tr_cnt 10 (by norm_num) (cu z) (cw z) (cv z) hu A i hi, ← h4]
    exact (dig_pk 10 (by norm_num) A (by omega) _ (Nat.mod_lt _ (by norm_num))).symm

/-! ### Stage 2 -/

theorem split20 (A : Finset (ZMod 100)) (F : ZMod 100 → ℕ) (i : ℕ) (hi : i < 10) :
    ∑ a ∈ A.filter (fun a => a.val % 10 = i), F a =
      ∑ a ∈ A.filter (fun a => a.val % 20 = i), F a + ∑ a ∈ A.filter (fun a => a.val % 20 = i + 10), F a := by
  have h := sum_blocks A (fun a => a.val % 20) F [i, i + 10] (by simp)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  rw [h]
  congr 1
  apply Finset.filter_congr
  intro a _
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem stage2_sound (S : List (List Seq)) (cert : Tree) (e : ℕ) (hgo : stage2 S cert e = true)
    (A : Finset (ZMod 100)) (hA : Good A) (hc : A.card = 14) (he : ∀ i < 10, cnt 10 A i = dig e i) :
    ∃ s, (∃ ch ∈ S, s ∈ ch) ∧ ∃ A', Good A' ∧ A'.card = 14 ∧ ∀ x ∈ s, x.1 < 20 → cnt 20 A' x.1 = x.2 := by
  have hadd : ∀ i < 10, cnt 20 A i + cnt 20 A (i + 10) = dig e i := by
    intro i hi
    rw [← he i hi]
    have := split20 A (fun _ => 1) i hi
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at this
    exact this.symm
  have hp : ∀ i < 10, ∑ a ∈ A.filter (fun a => a.val % 10 = i), 256 ^ (a.val % 20) =
      cnt 20 A i * 256 ^ i + cnt 20 A (i + 10) * 256 ^ (i + 10) := by
    intro i hi
    rw [split20 A _ i hi, pk_class, pk_class]
  have hq : ∀ i < 10, ∑ a ∈ A.filter (fun a => a.val % 10 = i), 256 ^ (20 - a.val % 20) =
      cnt 20 A i * 256 ^ (20 - i) + cnt 20 A (i + 10) * 256 ^ (10 - i) := by
    intro i hi
    rw [split20 A _ i hi, qk_class, qk_class]
    congr 3
    omega
  have hs : ∀ l : List ℕ, l.Nodup →
      (l.map fun i => ∑ a ∈ A.filter (fun a => a.val % 10 = i), 256 ^ (a.val % 20)).sum =
        pk 20 256 (A.filter fun a => a.val % 10 ∈ l) ∧
      (l.map fun i => ∑ a ∈ A.filter (fun a => a.val % 10 = i), 256 ^ (20 - a.val % 20)).sum =
        qk 20 256 (A.filter fun a => a.val % 10 ∈ l) := by
    intro l hl
    exact ⟨sum_blocks A (fun a => a.val % 10) (fun a => 256 ^ (a.val % 20)) l hl,
      sum_blocks A (fun a => a.val % 10) (fun a => 256 ^ (20 - a.val % 20)) l hl⟩
  have h := go_sound t2 (leaf2 S cert) (o2 e)
    (fun i => ∑ a ∈ A.filter (fun a => a.val % 10 = i), 256 ^ (a.val % 20))
    (fun i => ∑ a ∈ A.filter (fun a => a.val % 10 = i), 256 ^ (20 - a.val % 20)) idx10 0 0
    (by
      intro i hi
      have hi' := (mem_idx10 i).1 hi
      have h5 := hadd i hi'
      rw [hp i hi', hq i hi']
      unfold o2
      rw [List.mem_map]
      refine ⟨cnt 20 A i, ?_, ?_⟩
      · rw [List.mem_range]
        exact Nat.lt_succ_of_le (by omega)
      · have h6 : Nat.sub (dig e i) (cnt 20 A i) = cnt 20 A (i + 10) := by
          change dig e i - cnt 20 A i = _
          omega
        rw [h6]
        rfl)
    (by
      intro l _ hl
      have hn : l.Nodup := idx10_nodup.sublist hl.sublist
      rw [zero_add, zero_add, (hs l hn).1, (hs l hn).2]
      apply t2_pass _ (hA.mono (Finset.filter_subset _ _))
      rw [← hc]
      exact Finset.card_filter_le _ _)
    hgo
  rw [zero_add, (hs idx10 idx10_nodup).1] at h
  have hall : (A.filter fun a => a.val % 10 ∈ idx10) = A := by
    apply Finset.filter_true_of_mem
    intro a _
    rw [mem_idx10]
    exact Nat.mod_lt _ (by norm_num)
  rw [hall] at h
  unfold leaf2 at h
  generalize look cert (pk 20 256 A) = z at h
  unfold ok2 at h
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hu : (cu z * cw z) % 100 = 1 := Nat.eq_of_beq_eq_true h2
  refine ⟨seqAt S (cj z), ?_, tr (cu z) (cv z) A, tr_good _ _ _ (unit_cast _ _ hu) hA, ?_, ?_⟩
  · have hne : seqAt S (cj z) ≠ [] := by
      intro e'
      rw [e'] at h1
      simp at h1
    unfold seqAt at hne ⊢
    rcases nth_mem [] S (Nat.div (cj z) 32) with h4 | h4
    · refine ⟨_, h4, ?_⟩
      rcases nth_mem [] (nth [] S (Nat.div (cj z) 32)) (Nat.mod (cj z) 32) with h5 | h5
      · exact h5
      · exact absurd h5 hne
    · rw [h4] at hne
      exact absurd rfl hne
  · rw [tr_card _ _ _ hu, hc]
  · intro x hx hi
    have h4 := Nat.eq_of_beq_eq_true (h3 x hx)
    rw [tr_cnt 20 (by norm_num) (cu z) (cw z) (cv z) hu A x.1 hi, ← h4]
    exact (dig_pk 20 (by norm_num) A (by omega) _ (Nat.mod_lt _ (by norm_num))).symm

end Z100
