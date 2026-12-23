module

public import MiddleBitOBDD.Table

@[expose] public section

/-!
# The finite check

A set `S` of variables and an assignment are coded by natural numbers below `4096`, bit `j`
standing for variable number `j`.  `checkFrom` is a Boolean function that the kernel evaluates;
`good_of_checkFrom` says what a successful run proves.
-/

namespace MiddleBitOBDD

/-- Bits `0, ..., n - 1` all set. -/
def allOnes (n : ℕ) : ℕ := Nat.sub (Nat.pow 2 n) 1

/-- Bits `0, ..., 4095` all set. -/
def full : ℕ := allOnes 4096

/-- The numbers below `4096` whose bit `v` is `0`. -/
def zeroAt (v : ℕ) : ℕ := Nat.div full (Nat.succ (Nat.pow 2 (Nat.pow 2 v)))

/-- The numbers below `4096` that share none of the first `k` bits with `S`. -/
def freeMask (S : ℕ) : ℕ → ℕ :=
  @Nat.rec (fun _ => ℕ) full fun k ih => cond (Nat.testBit S k) (Nat.land ih (zeroAt k)) ih

/-- Potential of the set `S`. -/
def pot (S : ℕ) : ℕ := Nat.mod (Nat.shiftRight potTable (Nat.mul 8 S)) 256

/-- Unpack base-`4096` digits. -/
def digits (fuel : ℕ) : ℕ → List ℕ :=
  @Nat.rec (fun _ => ℕ → List ℕ) (fun _ => [])
    (fun _ ih P => cond (Nat.ble P 4095) [] (Nat.mod P 4096 :: ih (Nat.div P 4096))) fuel

/-- Table of the function that remains after the assignment `a` to `S`, where `M = freeMask S 12`. -/
def residual (M a : ℕ) : ℕ := Nat.land (Nat.shiftRight truth a) M

/-- Does the residual table `r` stay the same when the variable of weight `w` is flipped? -/
def sameAt (M' w r : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight r w) M') (Nat.land r M')

/-- All `a` in the list are assignments to `S`, and their residual tables strictly increase. -/
def sortedCheck (S M : ℕ) (l : List ℕ) : ℕ → Bool :=
  @List.rec ℕ (fun _ => ℕ → Bool) (fun _ => true)
    (fun a _ ih p => cond (Nat.beq (Nat.land a S) a)
      (cond (Nat.ble (Nat.succ p) (residual M a)) (ih (residual M a)) false) false) l

/-- `acc` plus the number of residual tables in the list that depend on the variable of weight `w`. -/
def countDep (M M' w : ℕ) (l : List ℕ) : ℕ → ℕ :=
  @List.rec ℕ (fun _ => ℕ → ℕ) (fun acc => acc)
    (fun a _ ih acc => cond (sameAt M' w (residual M a)) (ih acc) (ih (Nat.succ acc))) l

/-- The check for the set `S` and the next variable `v`. -/
def checkVar (S M : ℕ) (l : List ℕ) (v : ℕ) : Bool :=
  cond (Nat.testBit S v) true
    (cond (Nat.ble (pot (Nat.add S (Nat.pow 2 v))) (pot S)) true
      (Nat.ble (pot (Nat.add S (Nat.pow 2 v)))
        (countDep M (Nat.land M (zeroAt v)) (Nat.pow 2 v) l (pot S))))

/-- The check for the set `S` with packed witnesses `P`. -/
def checkSet (S P : ℕ) : Bool :=
  cond (sortedCheck S (freeMask S 12) (digits 134 P) 0)
    (@Nat.rec (fun _ => Bool) true
      (fun v ih => cond (checkVar S (freeMask S 12) (digits 134 P) v) ih false) 12) false

/-- The checks for `S`, `S + 1`, ... with the listed witnesses. -/
def checkFrom (S : ℕ) (l : List ℕ) : Bool :=
  @List.rec ℕ (fun _ => ℕ → Bool) (fun _ => true)
    (fun P _ ih S => cond (checkSet S P) (ih (Nat.succ S)) false) l S

/-- What the check proves for `S`: for every variable `v` outside `S` there are enough
assignments `a` to `S` whose residual functions are different and depend on `v`. -/
def Good (S : ℕ) : Prop :=
  ∀ v < 12, S.testBit v = false → ∃ A : Finset ℕ, pot (S + 2 ^ v) ≤ pot S + A.card ∧
    (∀ a ∈ A, a &&& S = a ∧ ∃ x < 4096, x &&& S = 0 ∧ x.testBit v = false ∧
      truth.testBit (a + x) ≠ truth.testBit (a + (x + 2 ^ v))) ∧
    (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ∃ x < 4096, x &&& S = 0 ∧
      truth.testBit (a + x) ≠ truth.testBit (a' + x))

theorem all_below {p : ℕ → Bool} : ∀ n : ℕ,
    @Nat.rec (fun _ => Bool) true (fun v ih => cond (p v) ih false) n = true →
      ∀ v < n, p v = true := by
  intro n
  induction n with
  | zero => intro _ v hv; omega
  | succ n ih =>
    intro h v hv
    change cond (p n) (@Nat.rec (fun _ => Bool) true (fun v ih => cond (p v) ih false) n) false
      = true at h
    cases hp : p n with
    | false => rw [hp] at h; cases h
    | true =>
      rw [hp, Bool.cond_true] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with h' | rfl
      · exact ih h v h'
      · exact hp

/-- Compare the bits of `zeroAt v` below `n` with their description. -/
def zeroAtCheck (v n : ℕ) : Bool :=
  @Nat.rec (fun _ => Bool) true
    (fun i ih => cond (!Bool.xor (Nat.testBit (zeroAt v) i) (!Nat.testBit i v)) ih false) n

set_option maxRecDepth 100000 in
theorem zeroAtCheck_true : ∀ v < 12, zeroAtCheck v 4096 = true := by decide +kernel

theorem zeroAt_spec (v : ℕ) (hv : v < 12) (i : ℕ) (hi : i < 4096) :
    (zeroAt v).testBit i = !i.testBit v := by
  have h := all_below (p := fun i => !Bool.xor (Nat.testBit (zeroAt v) i) (!Nat.testBit i v)) 4096
    (zeroAtCheck_true v hv) i hi
  revert h
  cases (zeroAt v).testBit i <;> cases i.testBit v <;> simp

theorem testBit_allOnes (n i : ℕ) : (allOnes n).testBit i = decide (i < n) :=
  Nat.testBit_two_pow_sub_one n i

theorem testBit_full (i : ℕ) : full.testBit i = decide (i < 4096) :=
  testBit_allOnes 4096 i

theorem freeMask_succ (S k : ℕ) :
    freeMask S (k + 1) = cond (S.testBit k) (freeMask S k &&& zeroAt k) (freeMask S k) := rfl

theorem freeMask_spec (S : ℕ) : ∀ k ≤ 12, ∀ i, (freeMask S k).testBit i = true ↔
    i < 4096 ∧ ∀ j < k, S.testBit j = true → i.testBit j = false := by
  intro k
  induction k with
  | zero =>
    intro _ i
    change full.testBit i = true ↔ _
    rw [testBit_full]
    simp
  | succ k ih =>
    intro hk i
    have ih := ih (by omega) i
    rw [freeMask_succ]
    cases hS : S.testBit k with
    | false =>
      rw [Bool.cond_false, ih]
      refine and_congr_right fun _ => ⟨fun h2 j hj hjS => ?_, fun h2 j hj => h2 j (by omega)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
      · exact h2 j h hjS
      · simp [hS] at hjS
    | true =>
      rw [Bool.cond_true, Nat.testBit_and, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, fun j hj hjS => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
        · exact h2 j h hjS
        · rw [zeroAt_spec j (by omega) i h1] at h3
          simpa using h3
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, fun j hj => h2 j (by omega)⟩, ?_⟩
        rw [zeroAt_spec k (by omega) i h1, h2 k (by omega) hS]
        rfl

theorem testBit_ge_twelve {S j : ℕ} (hS : S < 4096) (hj : 12 ≤ j) : S.testBit j = false :=
  Nat.testBit_lt_two_pow
    (lt_of_lt_of_le hS (by simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) hj))

/-- `freeMask S 12` consists of the numbers below `4096` that are disjoint from `S`. -/
theorem freeMask_iff {S i : ℕ} (hS : S < 4096) :
    (freeMask S 12).testBit i = true ↔ i < 4096 ∧ i &&& S = 0 := by
  rw [freeMask_spec S 12 le_rfl i]
  refine and_congr_right fun _ => ⟨fun h2 => Nat.eq_of_testBit_eq fun j => ?_, fun h j _ hSj => ?_⟩
  · rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hj : j < 12
    · cases hSj : S.testBit j with
      | false => simp
      | true => simp [h2 j hj hSj]
    · simp [testBit_ge_twelve hS (not_lt.mp hj)]
  · have h3 := congrArg (fun n => n.testBit j) h
    simpa [hSj] using h3

theorem add_eq_or_of_disjoint : ∀ a b : ℕ, a &&& b = 0 → a + b = a ||| b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b h
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    have h1 : a / 2 &&& b / 2 = 0 := by rw [← Nat.and_div_two, h]
    have h2 : a % 2 &&& b % 2 = 0 := by rw [← Nat.and_mod_two_pow (n := 1), h]
    have h3 := ih (a / 2) (by omega) (b / 2) h1
    have h4 : (a ||| b) / 2 = a / 2 ||| b / 2 := Nat.or_div_two
    have h5 : (a ||| b) % 2 = a % 2 + b % 2 := by
      rw [Nat.or_mod_two]
      rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2 <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2 <;>
        rw [ha2, hb2] at h2 ⊢ <;> revert h2 <;> decide
    omega

/-- Adding a new variable `v` to an assignment that does not contain it. -/
theorem add_two_pow {S x v : ℕ} (hv : v < 12) (hvS : S.testBit v = false) (hx : x < 4096)
    (hxS : x &&& S = 0) (hxv : x.testBit v = false) :
    x + 2 ^ v < 4096 ∧ (x + 2 ^ v) &&& S = 0 ∧
      ∀ j, (x + 2 ^ v).testBit j = (x.testBit j || decide (v = j)) := by
  have h0 : x &&& 2 ^ v = 0 := Nat.eq_of_testBit_eq fun j => by
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hj : v = j
    · subst hj; simp [hxv]
    · simp [hj]
  have h1 := add_eq_or_of_disjoint x (2 ^ v) h0
  have h2 : ∀ j, (x + 2 ^ v).testBit j = (x.testBit j || decide (v = j)) := fun j => by
    rw [h1, Nat.testBit_or, Nat.testBit_two_pow]
  refine ⟨?_, ?_, h2⟩
  · rw [h1]
    exact Nat.or_lt_two_pow (n := 12) hx (Nat.pow_lt_pow_right (by norm_num) hv)
  · refine Nat.eq_of_testBit_eq fun j => ?_
    have h3 := congrArg (fun n => n.testBit j) hxS
    simp only [Nat.testBit_and, Nat.zero_testBit] at h3 ⊢
    rw [h2]
    by_cases hj : v = j
    · subst hj; simp [hvS]
    · simpa [hj] using h3

theorem residual_testBit (M a i : ℕ) :
    (residual M a).testBit i = (truth.testBit (a + i) && M.testBit i) := by
  change ((truth >>> a) &&& M).testBit i = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight]

theorem sortedCheck_spec (S M : ℕ) : ∀ (l : List ℕ) (p : ℕ), sortedCheck S M l p = true →
    (∀ a ∈ l, a &&& S = a ∧ p < residual M a) ∧
      l.Pairwise fun a b => residual M a < residual M b := by
  intro l
  induction l with
  | nil => intro p _; simp
  | cons a l ih =>
    intro p h
    change cond (Nat.beq (Nat.land a S) a)
      (cond (Nat.ble (Nat.succ p) (residual M a)) (sortedCheck S M l (residual M a)) false)
      false = true at h
    cases h1 : Nat.beq (Nat.land a S) a with
    | false => rw [h1] at h; cases h
    | true =>
      cases h2 : Nat.ble (Nat.succ p) (residual M a) with
      | false => rw [h1, h2] at h; cases h
      | true =>
        rw [h1, h2] at h
        obtain ⟨h3, h4⟩ := ih _ h
        have h5 : p < residual M a := Nat.le_of_ble_eq_true h2
        refine ⟨?_, List.pairwise_cons.mpr ⟨fun b hb => (h3 b hb).2, h4⟩⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨Nat.eq_of_beq_eq_true h1, h5⟩
        · exact ⟨(h3 b hb).1, h5.trans (h3 b hb).2⟩

theorem countDep_spec (M M' w : ℕ) : ∀ (l : List ℕ) (acc : ℕ),
    countDep M M' w l acc = acc + (l.filter fun a => !sameAt M' w (residual M a)).length := by
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons a l ih =>
    intro acc
    change cond (sameAt M' w (residual M a)) (countDep M M' w l acc)
      (countDep M M' w l (Nat.succ acc)) = _
    cases h : sameAt M' w (residual M a) with
    | true => simp [h, ih]
    | false => simp [h, ih]; omega

theorem checkVar_spec {S : ℕ} (hS : S < 4096) {l : List ℕ}
    (hl : ∀ a ∈ l, a &&& S = a)
    (hp : l.Pairwise fun a b => residual (freeMask S 12) a < residual (freeMask S 12) b)
    {v : ℕ} (hv : v < 12) (hvS : S.testBit v = false)
    (h : checkVar S (freeMask S 12) l v = true) :
    ∃ A : Finset ℕ, pot (S + 2 ^ v) ≤ pot S + A.card ∧
    (∀ a ∈ A, a &&& S = a ∧ ∃ x < 4096, x &&& S = 0 ∧ x.testBit v = false ∧
      truth.testBit (a + x) ≠ truth.testBit (a + (x + 2 ^ v))) ∧
    (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ∃ x < 4096, x &&& S = 0 ∧
      truth.testBit (a + x) ≠ truth.testBit (a' + x)) := by
  change cond (S.testBit v) true (cond (Nat.ble (pot (S + 2 ^ v)) (pot S)) true
    (Nat.ble (pot (S + 2 ^ v)) (countDep (freeMask S 12) (freeMask S 12 &&& zeroAt v) (2 ^ v) l
      (pot S)))) = true at h
  rw [hvS, Bool.cond_false] at h
  cases h1 : Nat.ble (pot (S + 2 ^ v)) (pot S) with
  | true => exact ⟨∅, by simpa using Nat.le_of_ble_eq_true h1, by simp, by simp⟩
  | false =>
    rw [h1, Bool.cond_false, countDep_spec] at h
    have hle := Nat.le_of_ble_eq_true h
    have hnd : l.Nodup := hp.imp fun {a b} hab => by rintro rfl; exact lt_irrefl _ hab
    refine ⟨(l.filter fun a => !sameAt (freeMask S 12 &&& zeroAt v) (2 ^ v)
      (residual (freeMask S 12) a)).toFinset, ?_, ?_, ?_⟩
    · rwa [List.toFinset_card_of_nodup (hnd.filter _)]
    · intro a ha
      rw [List.mem_toFinset, List.mem_filter] at ha
      refine ⟨hl a ha.1, ?_⟩
      have hne : (residual (freeMask S 12) a >>> 2 ^ v) &&& (freeMask S 12 &&& zeroAt v) ≠
          residual (freeMask S 12) a &&& (freeMask S 12 &&& zeroAt v) := by
        intro heq
        have h2 : sameAt (freeMask S 12 &&& zeroAt v) (2 ^ v) (residual (freeMask S 12) a) = true := by
          change Nat.beq ((residual (freeMask S 12) a >>> 2 ^ v) &&& (freeMask S 12 &&& zeroAt v))
            (residual (freeMask S 12) a &&& (freeMask S 12 &&& zeroAt v)) = true
          rw [heq]
          exact Nat.beq_refl _
        rw [h2] at ha
        simp at ha
      obtain ⟨x, hx⟩ := Nat.exists_testBit_ne_of_ne hne
      simp only [Nat.testBit_and, Nat.testBit_shiftRight, residual_testBit] at hx
      have hxM : (freeMask S 12).testBit x = true := by
        by_contra hc
        simp [Bool.eq_false_iff.mpr hc] at hx
      have hxv : (zeroAt v).testBit x = true := by
        by_contra hc
        simp [Bool.eq_false_iff.mpr hc] at hx
      obtain ⟨hx1, hx2⟩ := (freeMask_iff hS).mp hxM
      have hxv' : x.testBit v = false := by
        rw [zeroAt_spec v hv x hx1] at hxv
        simpa using hxv
      obtain ⟨h3, h4, -⟩ := add_two_pow hv hvS hx1 hx2 hxv'
      have hxM' : (freeMask S 12).testBit (2 ^ v + x) = true := by
        rw [add_comm]
        exact (freeMask_iff hS).mpr ⟨h3, h4⟩
      refine ⟨x, hx1, hx2, hxv', fun hc => hx ?_⟩
      rw [hxM', hc, add_comm (2 ^ v) x, hxM]
    · intro a ha a' ha' haa
      rw [List.mem_toFinset, List.mem_filter] at ha ha'
      have hsymm : Std.Symm fun a b : ℕ =>
          residual (freeMask S 12) a ≠ residual (freeMask S 12) b := ⟨fun _ _ h => h.symm⟩
      have hne : residual (freeMask S 12) a ≠ residual (freeMask S 12) a' :=
        List.Pairwise.forall (R := fun a b => residual (freeMask S 12) a ≠ residual (freeMask S 12) b)
          (hp.imp fun {_ _} hab => ne_of_lt hab) ha.1 ha'.1 haa
      obtain ⟨x, hx⟩ := Nat.exists_testBit_ne_of_ne hne
      simp only [residual_testBit] at hx
      have hxM : (freeMask S 12).testBit x = true := by
        by_contra hc
        simp [Bool.eq_false_iff.mpr hc] at hx
      obtain ⟨hx1, hx2⟩ := (freeMask_iff hS).mp hxM
      exact ⟨x, hx1, hx2, by simpa [hxM] using hx⟩

theorem good_of_checkSet {S P : ℕ} (hS : S < 4096) (h : checkSet S P = true) : Good S := by
  unfold checkSet at h
  cases h1 : sortedCheck S (freeMask S 12) (digits 134 P) 0 with
  | false => rw [h1] at h; cases h
  | true =>
    rw [h1, Bool.cond_true] at h
    obtain ⟨h2, h3⟩ := sortedCheck_spec _ _ _ _ h1
    intro v hv hvS
    exact checkVar_spec hS (fun a ha => (h2 a ha).1) h3 hv hvS
      (all_below (p := checkVar S (freeMask S 12) (digits 134 P)) 12 h v hv)

theorem checkFrom_spec : ∀ (l : List ℕ) (s : ℕ), checkFrom s l = true →
    ∀ i < l.length, ∃ P, checkSet (s + i) P = true := by
  intro l
  induction l with
  | nil => intro s _ i hi; simp at hi
  | cons P l ih =>
    intro s h i hi
    change cond (checkSet s P) (checkFrom (s + 1) l) false = true at h
    cases h1 : checkSet s P with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1, Bool.cond_true] at h
      cases i with
      | zero => exact ⟨P, h1⟩
      | succ i =>
        obtain ⟨Q, hQ⟩ := ih (s + 1) h i (by simpa using hi)
        exact ⟨Q, by rwa [show s + (i + 1) = s + 1 + i by omega]⟩

theorem good_of_checkFrom {s e S : ℕ} {l : List ℕ} (h : checkFrom s l = true) (h1 : s ≤ S)
    (h2 : S < e) (he : Nat.ble e (s + l.length) = true := by decide +kernel)
    (he' : Nat.ble e 4096 = true := by decide +kernel) : Good S := by
  have h3 := Nat.le_of_ble_eq_true he
  have h4 := Nat.le_of_ble_eq_true he'
  obtain ⟨P, hP⟩ := checkFrom_spec l s h (S - s) (by omega)
  rw [show s + (S - s) = S by omega] at hP
  exact good_of_checkSet (by omega) hP

end MiddleBitOBDD
