module

public import Mathlib
public import FiveDist.Table

@[expose] public section
/-
The search program is right: if `go` answers `true`, then a set of points with at most five
distances that contains `pts` has at most `pts.length + k` points.
-/
set_option autoImplicit false
namespace FiveDist

theorem ble_true {a b : ℕ} (h : a ≤ b) : Nat.ble a b = true := by rw [Nat.ble_eq]; exact h

theorem bt_eq (M i : ℕ) : bt M i = M.testBit i := by
  have h : bt M i = Nat.beq ((M >>> i) &&& 1) 1 := rfl
  rw [h, Nat.testBit_eq_decide_div_mod_eq, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]

theorem addv_nil (v : ℕ) (k : ℕ → ℕ → Bool) (n M : ℕ) : addv v k [] n M = k n M := rfl

theorem addv_cons (v : ℕ) (k : ℕ → ℕ → Bool) (p : ℕ) (ps : List ℕ) (n M : ℕ) :
    addv v k (p :: ps) n M = cond (bt M (v + 400 - p)) (addv v k ps n M)
      (cond (valid (v + 400 - p) && Nat.ble n 4)
        (addv v k ps (n + 1) (M ||| vm (nsq (v + 400 - p)))) true) := by
  have h : addv v k (p :: ps) n M = force (v + 400 - p) fun i =>
      cond (bt M i) (addv v k ps n M)
        (cond (valid i && Nat.ble n 4) (force (M ||| vm (nsq i)) fun M' => addv v k ps (n + 1) M') true) := rfl
  rw [h, force_eq, force_eq]

theorem filt_nil (M : ℕ) (k : ℕ → Bool) (Q : ℕ) : filt M k [] Q = k Q := by
  have h : filt M k [] Q = force Q k := rfl
  rw [h, force_eq]

theorem filt_cons (M : ℕ) (k : ℕ → Bool) (p : ℕ) (ps : List ℕ) (Q : ℕ) :
    filt M k (p :: ps) Q = filt M k ps (Q &&& (M >>> (400 - p))) := rfl

theorem go_zero (n M : ℕ) (pts : List ℕ) (k P : ℕ) : go 0 n M pts k P = false := rfl

/-- What happens after the point `v` was added. -/
noncomputable def next (f v : ℕ) (pts : List ℕ) (P' : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k' + 1, n', M' => cond (Nat.beq n' 5)
      (filt M' (fun Q => go f n' M' (v :: pts) k' Q) (v :: pts) P') (go f n' M' (v :: pts) k' P')

theorem go_succ (f n M : ℕ) (pts : List ℕ) (k P : ℕ) :
    go (f + 1) n M pts k P = cond (Nat.beq P 0) true
      (go f n M pts k (P ^^^ 2 ^ Nat.log2 P) &&
        addv (Nat.log2 P) (next f (Nat.log2 P) pts (P ^^^ 2 ^ Nat.log2 P) k) pts n M) := by
  have h : go (f + 1) n M pts k P = cond (Nat.beq P 0) true
      (force (Nat.log2 P) fun v => force (P ^^^ 2 ^ v) fun P' =>
        go f n M pts k P' && addv v (fun n' M' =>
          @Nat.rec (fun _ => Bool) false (fun k' _ =>
            cond (Nat.beq n' 5)
              (filt M' (fun Q => go f n' M' (v :: pts) k' Q) (v :: pts) P')
              (go f n' M' (v :: pts) k' P')) k) pts n M) := rfl
  rw [h, force_eq, force_eq]
  cases k <;> rfl

theorem vm_spec {i j : ℕ} (hi : valid i = true) (hj : valid j = true) :
    bt (vm (nsq i)) j = true ↔ nsq j = nsq i := by
  rw [vm_table _ (nsq_lt_table i (valid_lt hi) hi) j (valid_lt hj) hj, Nat.beq_eq]

/-- `T` is a set of points (as numbers), `E` contains all squared distances, and `|E| ≤ 5`. -/
structure Good (T E : Finset ℕ) : Prop where
  card : E.card ≤ 5
  le : ∀ u ∈ T, u ≤ 400
  valid : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → valid (v + 400 - u) = true
  mem : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → nsq (v + 400 - u) ∈ E

/-- `M` stores the set `D ⊆ E` of `n` squared distances. -/
def Inv (E : Finset ℕ) (n M : ℕ) : Prop :=
  ∃ D ⊆ E, D.card = n ∧ ∀ j, valid j = true → (bt M j = true ↔ nsq j ∈ D)

theorem inv_zero (E : Finset ℕ) : Inv E 0 0 :=
  ⟨∅, by simp, by simp, fun j _ => by simp [bt_eq]⟩

theorem inv_five {E : Finset ℕ} {M : ℕ} (hE : E.card ≤ 5) (h : Inv E 5 M) {j : ℕ}
    (hj : valid j = true) (hm : nsq j ∈ E) : bt M j = true := by
  obtain ⟨D, hD, hc, hs⟩ := h
  have : D = E := Finset.eq_of_subset_of_card_le hD (by omega)
  rw [hs j hj, this]; exact hm

theorem addv_sound {T E : Finset ℕ} (hG : Good T E) {v : ℕ} (hv : v ∈ T) (k : ℕ → ℕ → Bool) :
    ∀ (ps : List ℕ) (n M : ℕ), (∀ p ∈ ps, p ∈ T ∧ p ≠ v) → Inv E n M →
      addv v k ps n M = true → ∃ n' M', Inv E n' M' ∧ k n' M' = true := by
  intro ps
  induction ps with
  | nil => intro n M _ hI h; exact ⟨n, M, hI, h⟩
  | cons p ps ih =>
    intro n M hps hI h
    have hps' : ∀ q ∈ ps, q ∈ T ∧ q ≠ v := fun q hq => hps q (List.mem_cons_of_mem _ hq)
    obtain ⟨hpT, hpv⟩ := hps p List.mem_cons_self
    have hval := hG.valid p hpT v hv hpv
    have hmem := hG.mem p hpT v hv hpv
    rw [addv_cons] at h
    generalize hidef : v + 400 - p = i at h hval hmem
    cases hb : bt M i with
    | true => rw [hb] at h; exact ih n M hps' hI h
    | false =>
      obtain ⟨D, hD, hc, hs⟩ := hI
      have hnot : nsq i ∉ D := fun hin => by
        rw [(hs i hval).2 hin] at hb; exact Bool.noConfusion hb
      have hI' : Inv E (n + 1) (M ||| vm (nsq i)) := by
        refine ⟨insert (nsq i) D, Finset.insert_subset hmem hD, ?_, fun j hj => ?_⟩
        · rw [Finset.card_insert_of_notMem hnot, hc]
        · have h1 := hs j hj
          have h2 := vm_spec hval hj
          rw [bt_eq] at h1 h2 ⊢
          rw [Nat.testBit_or, Bool.or_eq_true, h1, h2, Finset.mem_insert, or_comm]
      have hn : n ≤ 4 := by
        obtain ⟨D', hD', hc', _⟩ := hI'
        have := Finset.card_le_card hD'
        have := hG.card
        omega
      rw [hb, hval, ble_true hn] at h
      exact ih (n + 1) _ hps' hI' h

theorem filt_sound (S : Finset ℕ) (M : ℕ) (k : ℕ → Bool) :
    ∀ (ps : List ℕ) (Q : ℕ), (∀ p ∈ ps, p ≤ 400 ∧ ∀ w ∈ S, bt M (w + 400 - p) = true) →
      (∀ w ∈ S, bt Q w = true) → filt M k ps Q = true →
      ∃ Q', (∀ w ∈ S, bt Q' w = true) ∧ k Q' = true := by
  intro ps
  induction ps with
  | nil => intro Q _ hQ h; rw [filt_nil] at h; exact ⟨Q, hQ, h⟩
  | cons p ps ih =>
    intro Q hps hQ h
    rw [filt_cons] at h
    refine ih _ (fun q hq => hps q (List.mem_cons_of_mem _ hq)) (fun w hw => ?_) h
    obtain ⟨hp, hb⟩ := hps p List.mem_cons_self
    have h1 := hQ w hw
    have h2 := hb w hw
    rw [bt_eq] at h1 h2 ⊢
    rw [Nat.testBit_and, h1, Nat.testBit_shiftRight, Bool.true_and]
    rwa [show 400 - p + w = w + 400 - p by omega]

theorem go_sound {T E : Finset ℕ} (hG : Good T E) :
    ∀ (f n M : ℕ) (pts : List ℕ) (k P : ℕ), Inv E n M → (∀ p ∈ pts, p ∈ T) →
      (∀ w ∈ T, w ∉ pts → bt P w = true) → go f n M pts k P = true → T.card ≤ pts.length + k := by
  intro f
  induction f with
  | zero => intro n M pts k P _ _ _ h; rw [go_zero] at h; exact Bool.noConfusion h
  | succ f ih =>
    intro n M pts k P hI hpts hP h
    rw [go_succ] at h
    cases hP0 : Nat.beq P 0 with
    | true =>
      have hP0' : P = 0 := Nat.eq_of_beq_eq_true hP0
      subst hP0'
      have hsub : T ⊆ pts.toFinset := by
        intro w hw
        by_contra hc
        have := hP w hw (fun hm => hc (List.mem_toFinset.2 hm))
        simp [bt_eq] at this
      have := (Finset.card_le_card hsub).trans pts.toFinset_card_le
      omega
    | false =>
      rw [hP0] at h
      generalize Nat.log2 P = v at h
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
      have hstay : ∀ w ∈ T, w ∉ pts → w ≠ v → bt (P ^^^ 2 ^ v) w = true := by
        intro w hw hwp hwv
        have := hP w hw hwp
        rw [bt_eq] at this ⊢
        rw [Nat.testBit_xor, this, Nat.testBit_two_pow_of_ne (Ne.symm hwv)]; rfl
      by_cases hv : v ∈ T ∧ v ∉ pts
      · obtain ⟨hvT, hvp⟩ := hv
        obtain ⟨n', M', hI', hk⟩ := addv_sound hG hvT _ pts n M
          (fun p hp => ⟨hpts p hp, fun he => hvp (he ▸ hp)⟩) hI h2
        have hpts' : ∀ p ∈ v :: pts, p ∈ T := by
          intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          exacts [hvT, hpts p hp]
        have hstay' : ∀ w ∈ T, w ∉ v :: pts → bt (P ^^^ 2 ^ v) w = true := by
          intro w hw hwn
          rw [List.mem_cons, not_or] at hwn
          exact hstay w hw hwn.2 hwn.1
        cases k with
        | zero => exact Bool.noConfusion hk
        | succ k' =>
          have hfin : ∀ Q, (∀ w ∈ T, w ∉ v :: pts → bt Q w = true) →
              go f n' M' (v :: pts) k' Q = true → T.card ≤ pts.length + (k' + 1) := by
            intro Q hQ hg
            have := ih n' M' (v :: pts) k' Q hI' hpts' hQ hg
            rw [List.length_cons] at this
            omega
          rw [next] at hk
          cases h5 : Nat.beq n' 5 with
          | false => rw [h5] at hk; exact hfin _ hstay' hk
          | true =>
            rw [h5] at hk
            have h5' : n' = 5 := Nat.eq_of_beq_eq_true h5
            subst h5'
            obtain ⟨Q', hQ', hg⟩ := filt_sound (T.filter fun w => w ∉ v :: pts) M' _ (v :: pts) _
              (fun p hp => ⟨hG.le p (hpts' p hp), fun w hw => by
                rw [Finset.mem_filter] at hw
                have hne : p ≠ w := fun he => hw.2 (he ▸ hp)
                exact inv_five hG.card hI' (hG.valid p (hpts' p hp) w hw.1 hne)
                  (hG.mem p (hpts' p hp) w hw.1 hne)⟩)
              (fun w hw => by
                rw [Finset.mem_filter] at hw
                exact hstay' w hw.1 hw.2) hk
            exact hfin Q' (fun w hw hwn => hQ' w (Finset.mem_filter.2 ⟨hw, hwn⟩)) hg
      · refine ih n M pts k _ hI hpts (fun w hw hwp => hstay w hw hwp ?_) h1
        rintro rfl
        exact hv ⟨hw, hwp⟩

theorem start_sound {T E : Finset ℕ} (hG : Good T E) (h0 : 0 ∈ T)
    (hF : ∀ w ∈ T, w ≠ 0 → bt FULL w = true) {u v : ℕ} (hu : u ∈ T) (hv : v ∈ T)
    (hu0 : 0 ≠ u) (hv0 : 0 ≠ v) (huv : u ≠ v) (h : start u v = true) : T.card ≤ 9 := by
  obtain ⟨n, M, hI, h⟩ := addv_sound hG hu _ [0] 0 0 (by simpa using ⟨h0, hu0⟩) (inv_zero E) h
  obtain ⟨n', M', hI', h⟩ := addv_sound hG hv _ [u, 0] n M
    (by simpa using ⟨⟨hu, huv⟩, h0, hv0⟩) hI h
  refine go_sound hG 200 n' M' [v, u, 0] 6 FULL hI' (by simpa using ⟨hv, hu, h0⟩)
    (fun w hw hwn => hF w hw ?_) h
  rintro rfl
  simp at hwn

theorem row_sound (u : ℕ) : ∀ b, row u b = true → ∀ v < b, bt FULL v = true → u < v →
    nsq (u + 400) = nsq (v + 400) → start u v = true := by
  intro b
  induction b with
  | zero => intro _ v hv; omega
  | succ b ih =>
    intro h v hv hF huv hn
    have h' : (row u b && cond ((bt FULL b && Nat.ble (u + 1) b) &&
        Nat.beq (nsq (u + 400)) (nsq (b + 400))) (start u b) true) = true := h
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hlt | rfl
    · exact ih h1 v hlt hF huv hn
    · rw [hF, ble_true (show u + 1 ≤ v from huv), hn, Nat.beq_refl] at h2
      simpa only [Bool.and_self, Bool.cond_true] using h2

theorem rows_sound (a : ℕ) : ∀ b, rows a b = true → ∀ u, a ≤ u → u < a + b → bt FULL u = true →
    row u 370 = true := by
  intro b
  induction b with
  | zero => intro _ u h1 h2; omega
  | succ b ih =>
    intro h u h1 h2 hF
    have h' : (rows a b && cond (bt FULL (a + b)) (row (a + b) 370) true) = true := h
    obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp h'
    by_cases hlt : u < a + b
    · exact ih h3 u h1 hlt hF
    · have : u = a + b := by omega
      subst this
      rwa [hF, Bool.cond_true] at h4

end FiveDist
