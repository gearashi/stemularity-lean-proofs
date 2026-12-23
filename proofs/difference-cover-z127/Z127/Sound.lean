module

public import Z127.Checker
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section

namespace Z127

abbrev Z := ZMod 127

/-- A normalised hypothetical 12-element difference basis of `Z/127`. -/
structure Valid (A : Finset Z) : Prop where
  card : A.card = 12
  cov : ∀ d : Z, d ≠ 0 → ∃ x ∈ A, x + d ∈ A
  uniq : ∀ d : Z, DM.testBit d.val = true → ∀ x ∈ A, ∀ y ∈ A, x + d ∈ A → y + d ∈ A → x = y

/-- What the numbers in a state mean. `T` is the set of elements chosen so far. -/
structure Inv (A T : Finset Z) (k : Nat) (L : List Nat) (P R S Av : Nat) : Prop where
  sub : T ⊆ A
  count : T.card + k = 12
  hL : ∀ q ∈ L, ∃ p ∈ T, q + p.val = 127
  hP : ∀ i : Nat, P.testBit i = true → (i : Z) ∈ T
  hP' : ∀ i : Nat, i < 254 → (i : Z) ∈ T → P.testBit i = true
  hR : ∀ i : Nat, R.testBit i = true → (-(i : Z)) ∈ T
  hS : ∀ i : Nat, S.testBit i = true → DM.testBit i = true ∧ ∃ u ∈ T, ∃ v ∈ T, v + (i : Z) = u
  hA : ∀ i : Nat, i < 254 → (i : Z) ∈ A → Av.testBit i = true

def Pass (f : Step) : Prop :=
  ∀ k L P R S Av c cont, f k L P R S Av c cont = true → ∃ c', cont c' = true

def Refutes (A : Finset Z) (f : Step) : Prop :=
  ∀ T k L P R S Av c cont, Inv A T k L P R S Av → f k L P R S Av c cont = true → False

theorem ite'_eq {α : Type} (b : Bool) (t e : α) : ite' b t e = if b = true then t else e := by
  cases b <;> rfl

theorem bit_eq (P x : Nat) : bit P x = P.testBit x := by
  have h : bit P x = Nat.beq ((P >>> x) &&& 1) 1 := rfl
  rw [h, Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (P >>> x) with h | h <;> rw [h] <;> rfl

theorem DM_lt {i : Nat} (h : DM.testBit i = true) : i < 127 := by
  by_contra hi
  have : DM < 2 ^ i := lt_of_lt_of_le (by decide +kernel : DM < 2 ^ 127)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [Nat.testBit_lt_two_pow this] at h
  exact absurd h (by simp)

theorem two_testBit (j : Nat) : TWO.testBit j = true ↔ j = 0 ∨ j = 127 := by
  have h : TWO = 2 ^ 127 * 1 + 1 := by decide +kernel
  rw [h, Nat.testBit_two_pow_mul_add 1 (by norm_num : 1 < 2 ^ 127)]
  split_ifs with hj
  · rw [Nat.testBit_one_eq_true_iff_self_eq_zero]; omega
  · rw [Nat.testBit_one_eq_true_iff_self_eq_zero]; omega

theorem two_mul_testBit {m : Nat} (hm : m < 2 ^ 127) (i : Nat) :
    (TWO * m).testBit i = if i < 127 then m.testBit i else m.testBit (i - 127) := by
  have h : TWO * m = 2 ^ 127 * m + m := by
    have : TWO = 2 ^ 127 + 1 := by decide +kernel
    rw [this]; ring
  rw [h, Nat.testBit_two_pow_mul_add m hm]

theorem blk_testBit (S2 : Nat) (L : List Nat) (i : Nat) (h : (blk S2 L).testBit i = true) :
    ∃ q ∈ L, S2.testBit (q + i) = true := by
  induction L with
  | nil => exact absurd h (by simp [blk])
  | cons q L ih =>
    have e : blk S2 (q :: L) = (S2 >>> q) ||| blk S2 L := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at h
    rcases h with h | h
    · exact ⟨q, by simp, h⟩
    · obtain ⟨q', h1, h2⟩ := ih h
      exact ⟨q', by simp [h1], h2⟩

theorem cast_eq_of_lt {i y : Nat} (hi : i < 254) (hy : y < 127) (h : (i : Z) = (y : Z)) :
    i = y ∨ i = y + 127 := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  omega

theorem cast127 : ((127 : Nat) : Z) = 0 := ZMod.natCast_self 127

theorem full_testBit (i : Nat) : FULL.testBit i = decide (i < 127) := by
  have : FULL = 2 ^ 127 - 1 := by decide +kernel
  rw [this, Nat.testBit_two_pow_sub_one]

/-- The state after adding a new element of `A` keeps its meaning. -/
theorem inv_add {A T : Finset Z} (hA : Valid A) {k' : Nat} {L : List Nat} {P R S Av y : Nat}
    (hy : y < 127) (hyA : (y : Z) ∈ A) (hyT : (y : Z) ∉ T)
    (h : Inv A T (k' + 1) L P R S Av) :
    Inv A (insert (y : Z) T) k' ((127 - y) :: L) (P ||| TWO <<< y) (R ||| TWO <<< (127 - y))
      (DM &&& (S ||| ((P >>> y) ||| (R >>> (127 - y)))))
      (Nat.rec (motive := fun _ => Nat) (P ||| TWO <<< y) (fun _ _ => (P ||| TWO <<< y) |||
          (TWO * (FULL ^^^ (FULL &&& (blk (TWO * (DM &&& (S ||| ((P >>> y) ||| (R >>> (127 - y))))))
            ((127 - y) :: L)))))) k') := by
  set T' := insert (y : Z) T with hT'
  set P' := P ||| TWO <<< y with hP'
  set S' := DM &&& (S ||| ((P >>> y) ||| (R >>> (127 - y)))) with hS'
  have sub : T' ⊆ A := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hyA
    · exact h.sub ha
  have cnt : T'.card + k' = 12 := by
    rw [hT', Finset.card_insert_of_notMem hyT]; have := h.count; omega
  have L1 : ∀ q ∈ (127 - y) :: L, ∃ p ∈ T', q + p.val = 127 := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · refine ⟨(y : Z), Finset.mem_insert_self _ _, ?_⟩
      rw [ZMod.val_natCast_of_lt hy]; omega
    · obtain ⟨p, h1, h2⟩ := h.hL q hq
      exact ⟨p, Finset.mem_insert_of_mem h1, h2⟩
  have P1 : ∀ i : Nat, i < 254 → (i : Z) ∈ T' → P'.testBit i = true := by
    intro i hi hiT
    rw [hP', Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true, two_testBit]
    rcases Finset.mem_insert.mp hiT with e | hiT
    · right
      rcases cast_eq_of_lt hi hy e with e | e <;> subst e <;> simp
    · exact Or.inl (h.hP' i hi hiT)
  have S1 : ∀ i : Nat, S'.testBit i = true →
      DM.testBit i = true ∧ ∃ u ∈ T', ∃ v ∈ T', v + (i : Z) = u := by
    intro i hi
    rw [hS', Nat.testBit_and, Bool.and_eq_true, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_or,
      Bool.or_eq_true, Nat.testBit_shiftRight, Nat.testBit_shiftRight] at hi
    refine ⟨hi.1, ?_⟩
    rcases hi.2 with h1 | h1 | h1
    · obtain ⟨_, u, hu, v, hv, e⟩ := h.hS i h1
      exact ⟨u, Finset.mem_insert_of_mem hu, v, Finset.mem_insert_of_mem hv, e⟩
    · refine ⟨_, Finset.mem_insert_of_mem (h.hP _ h1), (y : Z), Finset.mem_insert_self _ _, ?_⟩
      push_cast; ring
    · refine ⟨(y : Z), Finset.mem_insert_self _ _, _, Finset.mem_insert_of_mem (h.hR _ h1), ?_⟩
      have := cast127
      push_cast [Nat.cast_sub hy.le] at this ⊢
      linear_combination -this
  refine ⟨sub, cnt, L1, ?_, P1, ?_, S1, ?_⟩
  · intro i hi
    rw [hP', Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      two_testBit] at hi
    rcases hi with hi | ⟨h1, h2⟩
    · exact Finset.mem_insert_of_mem (h.hP i hi)
    · have h1 : y ≤ i := by simpa using h1
      rcases h2 with h2 | h2
      · have : i = y := by omega
        subst this; exact Finset.mem_insert_self _ _
      · have : i = y + 127 := by omega
        subst this
        push_cast [cast127]
        have : ((127 : Z)) = 0 := cast127
        rw [this, add_zero]; exact Finset.mem_insert_self _ _
  · intro i hi
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      two_testBit] at hi
    rcases hi with hi | ⟨h1, h2⟩
    · exact Finset.mem_insert_of_mem (h.hR i hi)
    · have h1 : 127 - y ≤ i := by simpa using h1
      have e : (-(i : Z)) = (y : Z) := by
        have : ((i + y : Nat) : Z) = 0 := by
          rw [ZMod.natCast_eq_zero_iff]
          rcases h2 with h2 | h2
          · exact ⟨1, by omega⟩
          · exact ⟨2, by omega⟩
        push_cast at this
        linear_combination -this
      rw [e]; exact Finset.mem_insert_self _ _
  · intro i hi hiA
    cases k' with
    | zero =>
      have : T' = A := Finset.eq_of_subset_of_card_le sub (by rw [hA.card]; omega)
      exact P1 i hi (this ▸ hiA)
    | succ k'' =>
      change (P' ||| (TWO * (FULL ^^^ (FULL &&& (blk (TWO * S') ((127 - y) :: L)))))).testBit i = true
      rw [Nat.testBit_or, Bool.or_eq_true]
      by_cases hiT : (i : Z) ∈ T'
      · exact Or.inl (P1 i hi hiT)
      right
      have hfl : FULL < 2 ^ 127 := by decide +kernel
      have hm : (FULL ^^^ (FULL &&& (blk (TWO * S') ((127 - y) :: L)))) < 2 ^ 127 :=
        Nat.xor_lt_two_pow hfl (lt_of_le_of_lt Nat.and_le_left hfl)
      rw [two_mul_testBit hm]
      have key : ∀ j : Nat, j < 127 → (j : Z) = (i : Z) →
          (FULL ^^^ (FULL &&& (blk (TWO * S') ((127 - y) :: L)))).testBit j = true := by
        intro j hj hji
        rw [Nat.testBit_xor, Nat.testBit_and, full_testBit]
        simp only [hj, decide_true, Bool.true_and, Bool.true_bne, Bool.not_eq_true']
        by_contra hb
        have hb : (blk (TWO * S') ((127 - y) :: L)).testBit j = true := by simpa using hb
        obtain ⟨q, hq, hb⟩ := blk_testBit _ _ _ hb
        obtain ⟨p, hp, hpq⟩ := L1 q hq
        have hSl : S' < 2 ^ 127 := lt_of_le_of_lt Nat.and_le_left (by decide +kernel : DM < 2 ^ 127)
        rw [two_mul_testBit hSl] at hb
        -- the difference `s = j - p`
        have hs : ∃ s, S'.testBit s = true ∧ p + (s : Z) = (j : Z) := by
          have hpc : ((p.val : Nat) : Z) = p := ZMod.natCast_zmod_val p
          split_ifs at hb with hlt
          · refine ⟨q + j, hb, ?_⟩
            have : ((q + p.val : Nat) : Z) = 0 := by rw [hpq]; exact cast127
            push_cast [hpc] at this ⊢
            linear_combination this
          · refine ⟨q + j - 127, hb, ?_⟩
            have : ((q + p.val : Nat) : Z) = 0 := by rw [hpq]; exact cast127
            have h7 : ((127 : Nat) : Z) = 0 := cast127
            rw [Nat.cast_sub (by omega)]
            push_cast [hpc] at this h7 ⊢
            linear_combination this - h7
        obtain ⟨s, hsS, hps⟩ := hs
        obtain ⟨hsD, u, hu, v, hv, huv⟩ := S1 s hsS
        have hsv : ((s : Z)).val = s := ZMod.val_natCast_of_lt (DM_lt hsD)
        have := hA.uniq (s : Z) (by rw [hsv]; exact hsD) p (sub hp) v (sub hv)
          (by rw [hps, hji]; exact hiA) (by rw [huv]; exact sub hu)
        subst this
        exact hiT (by rw [← hji, ← hps, huv]; exact hu)
      split_ifs with hlt
      · exact key i hlt rfl
      · refine key (i - 127) (by omega) ?_
        rw [Nat.cast_sub (by omega), cast127, sub_zero]

theorem inc_pass {f : Step} (hf : Pass f) (y : Nat) : Pass (inc f y) := by
  intro k L P R S Av c cont h
  simp only [inc, ite'_eq] at h
  split_ifs at h with h1 h2
  · exact hf _ _ _ _ _ _ _ _ h
  · cases k with
    | zero => exact ⟨c, h⟩
    | succ k' => exact hf _ _ _ _ _ _ _ _ h
  · exact ⟨c, h⟩

theorem inc_refutes {A : Finset Z} (hA : Valid A) {f : Step} (hf : Refutes A f) {y : Nat}
    (hy : y < 127) (hyA : (y : Z) ∈ A) : Refutes A (inc f y) := by
  intro T k L P R S Av c cont hI h
  simp only [inc, ite'_eq, bit_eq] at h
  rw [ite_eq_left (hI.hA y (by omega) hyA)] at h
  split_ifs at h with h2
  · exact hf _ _ _ _ _ _ _ _ _ hI h
  · have hyT : (y : Z) ∉ T := fun hh => h2 (hI.hP' y (by omega) hh)
    cases k with
    | zero =>
      have : T = A := Finset.eq_of_subset_of_card_le hI.sub (by rw [hA.card]; have := hI.count; omega)
      exact hyT (this ▸ hyA)
    | succ k' => exact hf _ _ _ _ _ _ _ _ _ (inv_add hA hy hyA hyT hI) h

theorem loop_succ (g : Nat → Nat → (Nat → Bool) → Bool) (m M c : Nat) (cont : Nat → Bool) :
    loop g (m + 1) M c cont = if Nat.beq M 0 = true then cont c else
      g (Nat.log2 M) c (fun c' => loop g m (M ^^^ (1 <<< Nat.log2 M)) c' cont) := by
  rw [← ite'_eq]; rfl

theorem loop_pass {g : Nat → Nat → (Nat → Bool) → Bool}
    (hg : ∀ x c cont, g x c cont = true → ∃ c', cont c' = true) (m : Nat) :
    ∀ M c cont, loop g m M c cont = true → ∃ c', cont c' = true := by
  induction m with
  | zero => intro M c cont h; exact absurd h (by simp [loop])
  | succ m ih =>
    intro M c cont h
    rw [loop_succ] at h
    split_ifs at h with h1
    · exact ⟨c, h⟩
    · obtain ⟨c', h'⟩ := hg _ _ _ h
      exact ih _ _ _ h'

theorem loop_refutes {g : Nat → Nat → (Nat → Bool) → Bool}
    (hg : ∀ x c cont, g x c cont = true → ∃ c', cont c' = true) {x₀ : Nat}
    (hx : ∀ c cont, g x₀ c cont = true → False) (m : Nat) :
    ∀ M c cont, M.testBit x₀ = true → loop g m M c cont = true → False := by
  induction m with
  | zero => intro M c cont _ h; exact absurd h (by simp [loop])
  | succ m ih =>
    intro M c cont hM h
    rw [loop_succ] at h
    split_ifs at h with h1
    · have : M = 0 := Nat.eq_of_beq_eq_true h1
      subst this; simp at hM
    · by_cases he : Nat.log2 M = x₀
      · rw [he] at h; exact hx _ _ h
      · obtain ⟨c', h'⟩ := hg _ _ _ h
        refine ih _ _ _ ?_ h'
        rw [Nat.testBit_xor, hM, Nat.one_shiftLeft, Nat.testBit_two_pow]
        simp [he]

theorem node_eq (f : Step) (k L P R S Av c cont) :
    node f k L P R S Av c cont = if Nat.beq ((c &&& 127) % 127) 0 = true then false else
      loop (fun x c' cont' => inc (inc f ((x + (c &&& 127)) % 127)) x k L P R S Av c' cont') 128
        (FULL &&& (Av &&& (Av >>> (c &&& 127)))) (c >>> 7) cont := by
  rw [← ite'_eq]; rfl

theorem node_pass {f : Step} (hf : Pass f) : Pass (node f) := by
  intro k L P R S Av c cont h
  rw [node_eq] at h
  split_ifs at h with h1
  exact loop_pass (fun x c cont h => inc_pass (inc_pass hf _) _ _ _ _ _ _ _ _ _ h) _ _ _ _ h

theorem node_refutes {A : Finset Z} (hA : Valid A) {f : Step} (hp : Pass f) (hf : Refutes A f) :
    Refutes A (node f) := by
  intro T k L P R S Av c cont hI h
  rw [node_eq] at h
  split_ifs at h with h1
  set d := c &&& 127 with hd
  have hd1 : d % 127 ≠ 0 := fun h => h1 (by rw [h]; rfl)
  have hd2 : d ≤ 127 := Nat.and_le_right
  have hd0 : (d : Z) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; omega
  obtain ⟨a, ha, had⟩ := hA.cov d hd0
  have hav : a.val < 127 := a.val_lt
  have hac : ((a.val : Nat) : Z) = a := ZMod.natCast_zmod_val a
  refine loop_refutes (x₀ := a.val)
    (fun x c cont h => inc_pass (inc_pass hp _) _ _ _ _ _ _ _ _ _ h) ?_ _ _ _ _ ?_ h
  · intro c cont h
    refine inc_refutes hA (inc_refutes hA hf (Nat.mod_lt _ (by norm_num)) ?_) hav ?_
      _ _ _ _ _ _ _ _ _ hI h
    · rw [ZMod.natCast_mod]; push_cast [hac]; exact had
    · rw [hac]; exact ha
  · rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, full_testBit,
      hI.hA a.val (by omega) (by rw [hac]; exact ha),
      hI.hA (d + a.val) (by omega) (by push_cast [hac]; rw [add_comm]; exact had)]
    simp [hav]

theorem search_pass (n : Nat) : Pass (search n) := by
  induction n with
  | zero => intro k L P R S Av c cont h; exact absurd h (by simp [search])
  | succ n ih => exact node_pass ih

theorem search_refutes {A : Finset Z} (hA : Valid A) (n : Nat) : Refutes A (search n) := by
  induction n with
  | zero => intro T k L P R S Av c cont _ h; exact absurd h (by simp [search])
  | succ n ih => exact node_refutes hA (search_pass n) ih

/-- no normalised basis contains all of `X` -/
def Closed (X : List Nat) : Prop :=
  ∀ A : Finset Z, Valid A → (∀ a ∈ X, a < 127 ∧ (a : Z) ∈ A) → False

theorem incAll_refutes {A : Finset Z} (hA : Valid A) {f : Step} (hf : Refutes A f) (X : List Nat)
    (hX : ∀ a ∈ X, a < 127 ∧ (a : Z) ∈ A) : Refutes A (incAll f X) := by
  induction X with
  | nil => exact hf
  | cons x X ih =>
    exact inc_refutes hA (ih fun a ha => hX a (by simp [ha])) (hX x (by simp)).1 (hX x (by simp)).2

/-- Soundness of the certificate check. -/
theorem closed_of_chk {X : List Nat} {c : Nat} (h : chk X c = true) : Closed X := by
  intro A hA hX
  refine incAll_refutes hA (search_refutes hA 12) X hX ∅ _ _ _ _ _ _ _ _ ?_ h
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, ?_⟩
  intro i hi _
  have hfl : FULL < 2 ^ 127 := by decide +kernel
  change (TWO * FULL).testBit i = true
  rw [two_mul_testBit hfl, full_testBit, full_testBit]
  split_ifs with h1
  · simpa using h1
  · simp; omega

theorem closed_branch {X : List Nat} (d : Nat) (h0 : 0 < d) (h1 : d < 127)
    (h : ∀ x < 127, Closed (X ++ [x, (x + d) % 127])) : Closed X := by
  intro A hA hX
  have hd0 : (d : Z) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun hh => absurd (Nat.le_of_dvd h0 hh) (by omega)
  obtain ⟨a, ha, had⟩ := hA.cov d hd0
  have hac : ((a.val : Nat) : Z) = a := ZMod.natCast_zmod_val a
  refine h a.val a.val_lt A hA ?_
  intro b hb
  rcases List.mem_append.mp hb with hb | hb
  · exact hX b hb
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨a.val_lt, by rw [hac]; exact ha⟩
    · refine ⟨Nat.mod_lt _ (by norm_num), ?_⟩
      rw [ZMod.natCast_mod]; push_cast [hac]; exact had

theorem closed_refl {a b : Nat} (h : Closed [0, 1, a, b]) :
    Closed [0, 1, (128 - b) % 127, (128 - a) % 127] ∨ ¬ (a < 127 ∧ b < 127) := by
  by_cases hab : a < 127 ∧ b < 127
  swap
  · exact Or.inr hab
  left
  intro A hA hX
  have inj : Function.Injective (fun x : Z => 1 - x) := fun x y h => by simpa using h
  have mem : ∀ x : Z, x ∈ A.image (fun x : Z => 1 - x) ↔ 1 - x ∈ A := by
    intro x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hx; exact ⟨1 - x, hx, by ring⟩
  refine h (A.image (fun x : Z => 1 - x)) ⟨?_, ?_, ?_⟩ ?_
  · rw [Finset.card_image_of_injective _ inj, hA.card]
  · intro d hd
    obtain ⟨x, hx, hxd⟩ := hA.cov d hd
    refine ⟨1 - (x + d), (mem _).mpr (by simpa using hxd), (mem _).mpr ?_⟩
    ring_nf; exact hx
  · intro d hd x hx y hy hxd hyd
    rw [mem] at hx hy hxd hyd
    have := hA.uniq d hd _ hxd _ hyd (by rw [show 1 - (x + d) + d = 1 - x by ring]; exact hx)
      (by rw [show 1 - (y + d) + d = 1 - y by ring]; exact hy)
    linear_combination -this
  · have ca : (((128 - a) % 127 : Nat) : Z) = 1 - (a : Z) := by
      have h7 : ((127 : Nat) : Z) = 0 := cast127
      rw [ZMod.natCast_mod, Nat.cast_sub (by omega)]
      push_cast at h7 ⊢
      linear_combination h7
    have cb : (((128 - b) % 127 : Nat) : Z) = 1 - (b : Z) := by
      have h7 : ((127 : Nat) : Z) = 0 := cast127
      rw [ZMod.natCast_mod, Nat.cast_sub (by omega)]
      push_cast at h7 ⊢
      linear_combination h7
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    have h0 := (hX 0 (by simp)).2
    have h1 := (hX 1 (by simp)).2
    have h2 := (hX _ (by simp : (128 - b) % 127 ∈ _)).2
    have h3 := (hX _ (by simp : (128 - a) % 127 ∈ _)).2
    rw [cb] at h2; rw [ca] at h3
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, (mem _).mpr (by simpa using h1)⟩
    · exact ⟨by norm_num, (mem _).mpr (by simpa using h0)⟩
    · exact ⟨hab.1, (mem _).mpr h3⟩
    · exact ⟨hab.2, (mem _).mpr h2⟩

end Z127
