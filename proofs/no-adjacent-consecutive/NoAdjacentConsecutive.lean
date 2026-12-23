module

public import Mathlib

@[expose] public section

/-!
# TheoremDB P2536: permutations without neighbouring consecutive values

Let `p n` be the probability that a uniformly random permutation `π` of `{1, ..., n}` satisfies
`|π (i+1) - π i| ≠ 1` for every `i`. We prove `p n < p (n+1)` for every `n ≥ 4`
(`theoremDB_P2536`), directly from the definition. No recurrence or generating function is quoted.

Let `a n` be the number of such ("good") permutations. The claim is `(n+1) * a n < a (n+1)`.

* Step A. Add a last entry to a permutation of `n` numbers, moving the values above it up by one.
  From a good permutation this gives `n - 1` good ones. From a permutation with exactly one bad
  place, not at the end, it gives at least one more. So `a (n+1) ≥ (n-1) * a n + c n`, where `c n`
  counts the permutations with exactly one bad place, not at the end.
* Step B. By taking inverses, `c n` also counts the permutations with exactly one bad place that
  does not use the largest value (we only need one inequality).
* Step C. From a good permutation, take the largest value away and put a new value next to the value
  of a neighbour (`Rule`). There are two ways, all results are different, each has exactly one bad
  place that does not use the largest value, and `4, 6, 8, ..., 0, 2, 1, 3, 5, 7, ...` is never
  reached. So `c n > 2 * a n`.
-/

open Equiv Finset

namespace NoAdjacentConsecutive

/-- Two natural numbers differ by exactly one. -/
def Adj (a b : ℕ) : Prop := a + 1 = b ∨ b + 1 = a

instance (a b : ℕ) : Decidable (Adj a b) := by unfold Adj; infer_instance

/-- No two neighbouring entries of `σ` differ by one. -/
def Good {n : ℕ} (σ : Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, (i : ℕ) + 1 = j → ¬ Adj (σ i) (σ j)

/-- Exactly one bad place, and it does not use the last position. -/
def OnePos {n : ℕ} (σ : Perm (Fin n)) : Prop :=
  ∃ i j : Fin n, (i : ℕ) + 1 = j ∧ (j : ℕ) + 1 < n ∧ Adj (σ i) (σ j) ∧
    ∀ i' j' : Fin n, (i' : ℕ) + 1 = j' → Adj (σ i') (σ j') → i' = i

/-- Exactly one bad place, and it does not use the largest value. -/
def OneVal {n : ℕ} (σ : Perm (Fin n)) : Prop :=
  ∃ i j : Fin n, (i : ℕ) + 1 = j ∧ (σ i : ℕ) + 1 < n ∧ (σ j : ℕ) + 1 < n ∧ Adj (σ i) (σ j) ∧
    ∀ i' j' : Fin n, (i' : ℕ) + 1 = j' → Adj (σ i') (σ j') → i' = i

open Classical in
/-- Number of permutations without bad places. -/
noncomputable def a (n : ℕ) : ℕ := (univ.filter fun σ : Perm (Fin n) => Good σ).card

lemma val_ne {n : ℕ} (σ : Perm (Fin n)) {i j : Fin n} (h : (i : ℕ) ≠ j) : (σ i : ℕ) ≠ σ j :=
  fun e => h (congrArg Fin.val (σ.injective (Fin.ext e)))

/-! ### Changing the largest value -/

/-- Replace the largest value of `s` by `k`; the values `≥ k` move up by one. -/
def mv {n : ℕ} (s : Perm (Fin (n + 1))) (k : Fin (n + 1)) : Perm (Fin (n + 1)) :=
  (s.trans finSuccEquivLast).trans (finSuccEquiv' k).symm

lemma mv_spec {n : ℕ} (s : Perm (Fin (n + 1))) (k i : Fin (n + 1)) :
    ((s i : ℕ) = n ∧ (mv s k i : ℕ) = k) ∨
    ((s i : ℕ) < n ∧ (s i : ℕ) < k ∧ (mv s k i : ℕ) = s i) ∨
    ((s i : ℕ) < n ∧ (k : ℕ) ≤ s i ∧ (mv s k i : ℕ) = s i + 1) := by
  unfold mv
  simp only [Equiv.trans_apply]
  generalize s i = c
  induction c using Fin.lastCases with
  | last => left; simp
  | cast c =>
    right
    have hc := c.isLt
    by_cases h : (c : ℕ) < k
    · left
      refine ⟨by simp, by simpa using h, ?_⟩
      simp [Fin.succAbove, Fin.lt_def, h]
    · right
      refine ⟨by simp, by simpa using h, ?_⟩
      simp [Fin.succAbove, Fin.lt_def, h]

lemma mv_inj {n : ℕ} {s s' : Perm (Fin (n + 1))} {k k' v : Fin (n + 1)}
    (hv : (s v : ℕ) = n) (hv' : (s' v : ℕ) = n) (h : mv s k = mv s' k') : s = s' ∧ k = k' := by
  have hk : k = k' := by
    apply Fin.ext
    have h1 := mv_spec s k v
    have h2 := mv_spec s' k' v
    rw [h] at h1
    omega
  subst hk
  refine ⟨?_, rfl⟩
  ext i
  have h1 := mv_spec s k i
  have h2 := mv_spec s' k i
  rw [h] at h1
  omega

/-! ### Step A: adding a last entry -/

/-- Add the largest value at the end. -/
def ext {n : ℕ} (τ : Perm (Fin n)) : Perm (Fin (n + 1)) :=
  (finSuccEquivLast.trans (optionCongr τ)).trans finSuccEquivLast.symm

lemma ext_last {n : ℕ} (τ : Perm (Fin n)) : (ext τ (Fin.last n) : ℕ) = n := by simp [ext]

lemma ext_cast {n : ℕ} (τ : Perm (Fin n)) (i : Fin n) : (ext τ i.castSucc : ℕ) = τ i := by
  simp [ext]

lemma ext_inj {n : ℕ} {τ τ' : Perm (Fin n)} (h : ext τ = ext τ') : τ = τ' := by
  apply Equiv.ext
  intro i
  apply Fin.ext
  rw [← ext_cast τ i, ← ext_cast τ' i, h]

lemma good_app {n : ℕ} (τ : Perm (Fin (n + 1))) (hτ : Good τ) (k : Fin (n + 2))
    (h1 : (k : ℕ) ≠ τ (Fin.last n)) (h2 : (k : ℕ) ≠ τ (Fin.last n) + 1) :
    Good (mv (ext τ) k) := by
  intro i j hij hadj
  unfold Adj at hadj
  have mi := mv_spec (ext τ) k i
  have mj := mv_spec (ext τ) k j
  induction i using Fin.lastCases with
  | last => simp at hij; omega
  | cast i =>
    rw [ext_cast] at mi
    have hi := (τ i).isLt
    induction j using Fin.lastCases with
    | last =>
      rw [ext_last] at mj
      have : i = Fin.last n := by apply Fin.ext; simp at hij ⊢; omega
      subst this
      omega
    | cast j =>
      rw [ext_cast] at mj
      have hj := (τ j).isLt
      have := hτ i j (by simpa using hij)
      have hne := val_ne τ (i := i) (j := j) (by simp at hij; omega)
      unfold Adj at this
      omega

lemma exists_good_app {n : ℕ} (τ : Perm (Fin (n + 1))) (hτ : OnePos τ) :
    ∃ k : Fin (n + 2), Good (mv (ext τ) k) := by
  obtain ⟨i₀, j₀, h0, hlt, hadj0, huniq⟩ := hτ
  have hi0 := (τ i₀).isLt
  have hj0 := (τ j₀).isLt
  refine ⟨⟨max (τ i₀ : ℕ) (τ j₀), by omega⟩, ?_⟩
  set k : Fin (n + 2) := ⟨max (τ i₀ : ℕ) (τ j₀), by omega⟩ with hk
  have hkv : (k : ℕ) = max (τ i₀ : ℕ) (τ j₀) := rfl
  intro i j hij hadj
  unfold Adj at hadj hadj0
  have mi := mv_spec (ext τ) k i
  have mj := mv_spec (ext τ) k j
  induction i using Fin.lastCases with
  | last => simp at hij; omega
  | cast i =>
    rw [ext_cast] at mi
    have hi := (τ i).isLt
    induction j using Fin.lastCases with
    | last =>
      rw [ext_last] at mj
      have hil : (i : ℕ) = n := by simp at hij; omega
      have e1 := val_ne τ (i := i) (j := i₀) (by omega)
      have e2 := val_ne τ (i := i) (j := j₀) (by omega)
      omega
    | cast j =>
      rw [ext_cast] at mj
      have hj := (τ j).isLt
      have hij' : (i : ℕ) + 1 = j := by simpa using hij
      have hne := val_ne τ (i := i) (j := j) (by omega)
      by_cases hc : Adj (τ i) (τ j)
      · have e1 := huniq i j hij' hc
        subst e1
        have e2 : j = j₀ := Fin.ext (by omega)
        subst e2
        omega
      · unfold Adj at hc
        omega

open Classical in
lemma stepA (n : ℕ) :
    n * a (n + 1) + (univ.filter fun σ : Perm (Fin (n + 1)) => OnePos σ).card ≤ a (n + 2) := by
  set K : Perm (Fin (n + 1)) → Finset (Fin (n + 2)) :=
    fun τ => univ.filter fun k => Good (mv (ext τ) k) with hK
  have hinj : (univ.sigma K).card ≤ a (n + 2) := by
    refine Finset.card_le_card_of_injOn (fun x => mv (ext x.1) x.2) ?_ ?_
    · rintro ⟨τ, k⟩ h
      simp [hK] at h ⊢
      exact h
    · rintro ⟨τ, k⟩ - ⟨τ', k'⟩ - h
      obtain ⟨h1, h2⟩ := mv_inj (ext_last τ) (ext_last τ') h
      have h3 := ext_inj h1
      subst h3 h2
      rfl
  refine le_trans ?_ hinj
  rw [Finset.card_sigma]
  have hdisj : Disjoint (univ.filter fun σ : Perm (Fin (n + 1)) => Good σ)
      (univ.filter fun σ : Perm (Fin (n + 1)) => OnePos σ) := by
    rw [Finset.disjoint_filter]
    rintro σ - hg ⟨i, j, hij, -, hadj, -⟩
    exact hg i j hij hadj
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ
    ((univ.filter fun σ : Perm (Fin (n + 1)) => Good σ) ∪
      (univ.filter fun σ : Perm (Fin (n + 1)) => OnePos σ))))
  rw [Finset.sum_union hdisj]
  refine Nat.add_le_add ?_ ?_
  · unfold a
    rw [mul_comm, ← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ ?_
    intro τ hτ
    have hg : Good τ := by simpa using hτ
    have hsub : (univ \ {(τ (Fin.last n)).castSucc, (τ (Fin.last n)).succ} : Finset (Fin (n + 2)))
        ⊆ K τ := by
      intro k hk
      simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hk
      simp only [hK, mem_filter, mem_univ, true_and]
      refine good_app τ hg k ?_ ?_
      · intro e; exact hk.1 (Fin.ext (by simpa using e))
      · intro e; exact hk.2 (Fin.ext (by simpa using e))
    refine le_trans ?_ (Finset.card_le_card hsub)
    have h2 := Finset.card_le_two (a := (τ (Fin.last n)).castSucc) (b := (τ (Fin.last n)).succ)
    have h3 := Finset.le_card_sdiff ({(τ (Fin.last n)).castSucc, (τ (Fin.last n)).succ})
      (univ : Finset (Fin (n + 2)))
    simp only [Finset.card_univ, Fintype.card_fin] at h3
    omega
  · rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum ?_
    intro τ hτ
    obtain ⟨k, hk⟩ := exists_good_app τ (by simpa using hτ)
    exact Finset.card_pos.2 ⟨k, by simpa [hK] using hk⟩

/-! ### Step B: passing to the inverse permutation -/

lemma oneVal_inv {n : ℕ} (σ : Perm (Fin n)) (h : OneVal σ) : OnePos σ⁻¹ := by
  obtain ⟨i, j, hij, hi, hj, hadj, hu⟩ := h
  have key : ∀ a' b' : Fin n, (a' : ℕ) + 1 = b' → Adj (σ⁻¹ a' : Fin n) (σ⁻¹ b' : Fin n) →
      (a' = σ i ∧ b' = σ j) ∨ (a' = σ j ∧ b' = σ i) := by
    intro a' b' hab had
    rcases had with had | had
    · have e := hu _ _ had (by simp [Adj, hab])
      have e2 : σ⁻¹ b' = j := Fin.ext (by rw [← had, e, hij])
      left; constructor
      · rw [← e]; simp
      · rw [← e2]; simp
    · have e := hu _ _ had (by simp [Adj, hab])
      have e2 : σ⁻¹ a' = j := Fin.ext (by rw [← had, e, hij])
      right; constructor
      · rw [← e2]; simp
      · rw [← e]; simp
  rcases hadj with h1 | h1
  · refine ⟨σ i, σ j, h1, hj, by simp [Adj, hij], ?_⟩
    intro a' b' hab had
    rcases key a' b' hab had with ⟨e1, -⟩ | ⟨e1, e2⟩
    · exact e1
    · subst e1 e2; omega
  · refine ⟨σ j, σ i, h1, hi, by simp [Adj, hij], ?_⟩
    intro a' b' hab had
    rcases key a' b' hab had with ⟨e1, e2⟩ | ⟨e1, -⟩
    · subst e1 e2; omega
    · exact e1

open Classical in
lemma stepB (n : ℕ) : (univ.filter fun σ : Perm (Fin n) => OneVal σ).card ≤
    (univ.filter fun σ : Perm (Fin n) => OnePos σ).card := by
  refine Finset.card_le_card_of_injOn (fun σ => σ⁻¹) ?_ ?_
  · intro σ h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h ⊢
    exact oneVal_inv σ h
  · intro σ _ τ _ h
    exact inv_injective h

/-! ### Step C: twice as many permutations with one bad place -/

/-- The rule for replacing the largest value of a good permutation `s` (at position `v`, with the
second largest value at position `u`). The position `x` is the neighbour of `v` on the side of `u`.
The new value is next to `s x`, or next to `s y` if the other neighbour `y` of `v` holds a value
that differs from `s x` by one. -/
def Rule {n : ℕ} (s : Perm (Fin (n + 1))) (k : Fin (n + 1)) : Prop :=
  OneVal (mv s k) ∧ ∃ v u x : Fin (n + 1), (s v : ℕ) = n ∧ (s u : ℕ) + 1 = n ∧
    (((u : ℕ) < x ∧ (x : ℕ) + 1 = v) ∨ ((x : ℕ) < u ∧ (x : ℕ) = v + 1)) ∧
    (((k : ℕ) = s x ∨ (k : ℕ) = s x + 1) ∨
      ∃ y : Fin (n + 1), (x : ℕ) + y = 2 * v ∧ Adj (s x) (s y) ∧
        ((k : ℕ) = s y ∨ (k : ℕ) = s y + 1))

/-- What the rule says in terms of the new permutation `t`: the bad pair is `{v, z}`. -/
lemma rule_bad {n : ℕ} {s : Perm (Fin (n + 1))} {k v z : Fin (n + 1)}
    (hv : (s v : ℕ) = n) (hz : (z : ℕ) ≠ v) (h : (k : ℕ) = s z ∨ (k : ℕ) = s z + 1) :
    Adj (mv s k v) (mv s k z) := by
  have h1 := mv_spec s k v
  have h2 := mv_spec s k z
  have h3 := val_ne s hz
  have h4 := (s z).isLt
  unfold Adj
  omega

lemma good_pair {n : ℕ} {s : Perm (Fin n)} (hs : Good s) {i j : Fin n}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) : ¬ Adj (s i) (s j) := by
  rcases h with h | h
  · exact hs i j h
  · intro ha
    exact hs j i h (by unfold Adj at ha ⊢; omega)

/-- The bad pair of a permutation with one bad place is unique as an unordered pair. -/
lemma bad_unique {n : ℕ} {t : Perm (Fin n)} (ht : OneVal t) {v z v' z' : Fin n}
    (h : (v : ℕ) + 1 = z ∨ (z : ℕ) + 1 = v) (hb : Adj (t v) (t z))
    (h' : (v' : ℕ) + 1 = z' ∨ (z' : ℕ) + 1 = v') (hb' : Adj (t v') (t z')) :
    (v = v' ∧ z = z') ∨ (v = z' ∧ z = v') := by
  obtain ⟨i, j, hij, -, -, -, hu⟩ := ht
  have key : ∀ a b : Fin n, ((a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a) → Adj (t a) (t b) →
      (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
    intro a b hab had
    rcases hab with hab | hab
    · have e := hu a b hab had
      subst e
      exact Or.inl ⟨rfl, Fin.ext (by omega)⟩
    · have e := hu b a hab (by unfold Adj at had ⊢; omega)
      subst e
      exact Or.inr ⟨Fin.ext (by omega), rfl⟩
  rcases key _ _ h hb with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases key _ _ h' hb' with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;>
    subst e1 e2 e3 e4 <;> simp

/-- Side conditions of the rule: `x` is the neighbour of `v` on the side of `u`. -/
def Side (u x v : ℕ) : Prop := (u < x ∧ x + 1 = v) ∨ (x < u ∧ x = v + 1)

/-- The partner `z` of the changed position `v`. -/
lemma partner {n : ℕ} {s : Perm (Fin (n + 1))} {k : Fin (n + 1)} (h : Rule s k) :
    ∃ v u x z : Fin (n + 1), (s v : ℕ) = n ∧ (s u : ℕ) + 1 = n ∧ Side u x v ∧
      ((v : ℕ) + 1 = z ∨ (z : ℕ) + 1 = v) ∧ ((k : ℕ) = s z ∨ (k : ℕ) = s z + 1) ∧
      (z = x ∨ ((x : ℕ) + z = 2 * v ∧ Adj (s x) (s z))) := by
  obtain ⟨-, v, u, x, hv, hu, hx, hk⟩ := h
  rcases hk with hk | ⟨y, hy, hadj, hk⟩
  · refine ⟨v, u, x, x, hv, hu, hx, ?_, hk, Or.inl rfl⟩
    omega
  · refine ⟨v, u, x, y, hv, hu, hx, ?_, hk, Or.inr ⟨hy, hadj⟩⟩
    omega

/-- The case "both partners by the first rule" is impossible. -/
lemma core_far {n : ℕ} {s s' : Perm (Fin (n + 1))}
    {k k' v w u u' : Fin (n + 1)} (e : mv s k = mv s' k')
    (hu : (s u : ℕ) + 1 = n) (hu' : (s' u' : ℕ) + 1 = n)
    (hx : Side u w v) (hx' : Side u' v w)
    (hk : (k : ℕ) = s w ∨ (k : ℕ) = s w + 1) (hk' : (k' : ℕ) = s' v ∨ (k' : ℕ) = s' v + 1)
    (hv : (s v : ℕ) = n) (hw : (s' w : ℕ) = n) : False := by
  unfold Side at hx hx'
  have h1 := mv_spec s k u
  have h2 := mv_spec s' k' u'
  rw [← e] at h2
  have h3 := val_ne s (i := u) (j := w) (by omega)
  have h4 := val_ne s' (i := u') (j := v) (by omega)
  have h5 := val_ne s (i := v) (j := w) (by omega)
  have h6 := val_ne s' (i := v) (j := w) (by omega)
  have h7 := (s w).isLt
  have h8 := (s' v).isLt
  have h9 := val_ne (mv s k) (i := u) (j := u') (by omega)
  omega

/-- If `v` got its new value from the second rule, then the other candidate is not good. -/
lemma core_near {n : ℕ} {s s' : Perm (Fin (n + 1))} (hs : Good s)
    {k k' v w x' : Fin (n + 1)} (e : mv s k = mv s' k') (hone : OneVal (mv s k))
    (hvw : (v : ℕ) + 1 = w ∨ (w : ℕ) + 1 = v)
    (hk : (k : ℕ) = s w ∨ (k : ℕ) = s w + 1) (hk' : (k' : ℕ) = s' v ∨ (k' : ℕ) = s' v + 1)
    (hv : (s v : ℕ) = n) (hw : (s' w : ℕ) = n)
    (hsum : (x' : ℕ) + v = 2 * w) (hadj : Adj (s' x') (s' v)) : False := by
  have b1 := rule_bad hv (z := w) (by omega) hk
  have hnb : ¬ Adj (mv s k w) (mv s k x') := by
    intro hb
    rcases bad_unique hone hvw b1 (v' := w) (z' := x') (by omega) hb with ⟨e1, -⟩ | ⟨e1, -⟩
    · subst e1; omega
    · subst e1; omega
  have hg := good_pair hs (i := w) (j := x') (by omega)
  have a1 := mv_spec s k v
  have a2 := mv_spec s k w
  have a3 := mv_spec s k x'
  have a4 := mv_spec s' k' v
  have a5 := mv_spec s' k' w
  have a6 := mv_spec s' k' x'
  rw [← e] at a4 a5 a6
  have d1 := val_ne s (i := v) (j := w) (by omega)
  have d2 := val_ne s (i := v) (j := x') (by omega)
  have d3 := val_ne s (i := x') (j := w) (by omega)
  have l1 := (s w).isLt
  have l2 := (s x').isLt
  unfold Adj at *
  omega

lemma rule_inj {n : ℕ} {s s' : Perm (Fin (n + 1))} (hs : Good s) (hs' : Good s')
    {k k' : Fin (n + 1)} (h : Rule s k) (h' : Rule s' k') (e : mv s k = mv s' k') :
    s = s' ∧ k = k' := by
  have hone := h.1
  have hone' := h'.1
  obtain ⟨v, u, x, z, hv, hu, hx, hz, hk, hzx⟩ := partner h
  obtain ⟨v', u', x', z', hv', hu', hx', hz', hk', hzx'⟩ := partner h'
  by_cases hvv : v = v'
  · subst hvv
    exact mv_inj hv hv' e
  exfalso
  have b1 := rule_bad hv (z := z) (by omega) hk
  have b2 := rule_bad hv' (z := z') (by omega) hk'
  rw [← e] at b2
  rcases bad_unique hone hz b1 hz' b2 with ⟨e1, -⟩ | ⟨e1, e2⟩
  · exact hvv e1
  rw [← e1] at hzx' hk'
  rw [e2] at hzx hk hz
  rcases hzx with hzx | ⟨hsum, hadj⟩
  · rcases hzx' with hzx' | ⟨hsum', hadj'⟩
    · rw [← hzx] at hx
      rw [← hzx'] at hx'
      exact core_far e hu hu' hx hx' hk hk' hv hv'
    · exact core_near hs e hone hz hk hk' hv hv' hsum' hadj'
  · exact core_near hs' e.symm hone' hz.symm hk' hk hv' hv hsum hadj

lemma oneVal_of {n : ℕ} {s : Perm (Fin (n + 1))} (hs : Good s) {k v z : Fin (n + 1)}
    (hv : (s v : ℕ) = n) (hvz : (v : ℕ) + 1 = z ∨ (z : ℕ) + 1 = v)
    (hk : (k : ℕ) = s z ∨ (k : ℕ) = s z + 1) (hz : (s z : ℕ) + 2 ≤ n)
    (hother : ∀ y : Fin (n + 1), y ≠ z → ((v : ℕ) + 1 = y ∨ (y : ℕ) + 1 = v) →
      ¬ Adj (mv s k v) (mv s k y)) : OneVal (mv s k) := by
  have b := rule_bad hv (z := z) (by omega) hk
  have a1 := mv_spec s k v
  have a2 := mv_spec s k z
  -- a bad pair of neighbours contains `v`, and then the other one is `z`
  have key : ∀ i j : Fin (n + 1), (i : ℕ) + 1 = j → Adj (mv s k i) (mv s k j) →
      (i = v ∧ j = z) ∨ (i = z ∧ j = v) := by
    intro i j hij hadj
    by_cases hi : i = v
    · subst hi
      by_cases hj : j = z
      · exact Or.inl ⟨rfl, hj⟩
      · exact absurd hadj (hother j hj (Or.inl hij))
    by_cases hj : j = v
    · subst hj
      by_cases hi' : i = z
      · exact Or.inr ⟨hi', rfl⟩
      · exact absurd (by unfold Adj at hadj ⊢; omega) (hother i hi' (Or.inr hij))
    exfalso
    have hiv : (i : ℕ) ≠ v := fun h => hi (Fin.ext h)
    have hjv : (j : ℕ) ≠ v := fun h => hj (Fin.ext h)
    have m1 := mv_spec s k i
    have m2 := mv_spec s k j
    have d1 := val_ne s hiv
    have d2 := val_ne s hjv
    have d3 := val_ne s (i := i) (j := j) (by omega)
    have g := hs i j hij
    unfold Adj at g hadj
    omega
  rcases hvz with h | h
  · refine ⟨v, z, h, by omega, by omega, b, ?_⟩
    intro i j hij hadj
    rcases key i j hij hadj with ⟨e, -⟩ | ⟨e1, e2⟩
    · exact e
    · subst e1 e2; omega
  · refine ⟨z, v, h, by omega, by omega, by unfold Adj at b ⊢; omega, ?_⟩
    intro i j hij hadj
    rcases key i j hij hadj with ⟨e1, e2⟩ | ⟨e, -⟩
    · subst e1 e2; omega
    · exact e

/-- Every good permutation of at least two numbers has two values allowed by the rule. -/
lemma rule_two {n : ℕ} (hn : 1 ≤ n) (s : Perm (Fin (n + 1))) (hs : Good s) :
    ∃ k₁ k₂ : Fin (n + 1), k₁ ≠ k₂ ∧ Rule s k₁ ∧ Rule s k₂ := by
  obtain ⟨v, hv⟩ : ∃ v, s v = Fin.last n := s.surjective _
  obtain ⟨u, hu⟩ : ∃ u, s u = ⟨n - 1, by omega⟩ := s.surjective _
  replace hv : (s v : ℕ) = n := by rw [hv]; rfl
  replace hu : (s u : ℕ) + 1 = n := by rw [hu]; simp; omega
  have huv : (u : ℕ) ≠ v := fun h => by have := Fin.ext h; subst this; omega
  have hnadj : ∀ y : Fin (n + 1), ((v : ℕ) + 1 = y ∨ (y : ℕ) + 1 = v) → (s y : ℕ) + 2 ≤ n := by
    intro y hy
    have h1 := good_pair hs hy
    have h2 := val_ne s (i := y) (j := v) (by omega)
    have h3 := (s y).isLt
    unfold Adj at h1
    omega
  have huv2 : ¬ ((v : ℕ) + 1 = u ∨ (u : ℕ) + 1 = v) := fun h => by have := hnadj u h; omega
  obtain ⟨x, hx⟩ : ∃ x : Fin (n + 1), ((u : ℕ) < x ∧ (x : ℕ) + 1 = v) ∨
      ((x : ℕ) < u ∧ (x : ℕ) = v + 1) := by
    have h1 := v.isLt
    have h2 := u.isLt
    rcases Nat.lt_or_gt_of_ne huv with h | h
    · exact ⟨⟨v - 1, by omega⟩, Or.inl ⟨by simp only; omega, by simp only; omega⟩⟩
    · exact ⟨⟨v + 1, by omega⟩, Or.inr ⟨by simp only; omega, rfl⟩⟩
  have hvx : (v : ℕ) + 1 = x ∨ (x : ℕ) + 1 = v := by omega
  have hsx := hnadj x hvx
  by_cases hy : ∃ y : Fin (n + 1), (x : ℕ) + y = 2 * v ∧ Adj (s x) (s y)
  · obtain ⟨y, hxy, hadj⟩ := hy
    have hvy : (v : ℕ) + 1 = y ∨ (y : ℕ) + 1 = v := by omega
    have hsy := hnadj y hvy
    -- the two values around the pair `s x`, `s y`
    have build : ∀ (k z w : Fin (n + 1)), ((z = x ∧ w = y) ∨ (z = y ∧ w = x)) →
        (((k : ℕ) = s z ∧ (s w : ℕ) = s z + 1) ∨ ((k : ℕ) = s z + 1 ∧ (s w : ℕ) + 1 = s z)) →
        Rule s k := by
      intro k z w hzw hk
      have hvz : (v : ℕ) + 1 = z ∨ (z : ℕ) + 1 = v := by
        rcases hzw with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rw [e1] <;> assumption
      refine ⟨oneVal_of hs hv hvz (by omega) (hnadj z hvz) ?_, v, u, x, hv, hu, hx, ?_⟩
      · intro y' hy' hvy' hadj'
        have e : y' = w := by
          have h1 : (y' : ℕ) ≠ z := fun h => hy' (Fin.ext h)
          apply Fin.ext
          rcases hzw with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e2] <;> rw [e1] at h1 <;> omega
        subst e
        have m1 := mv_spec s k v
        have m2 := mv_spec s k y'
        have := hnadj y' hvy'
        unfold Adj at hadj'
        omega
      · rcases hzw with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · subst e1; left; omega
        · subst e1; right; exact ⟨z, hxy, hadj, by omega⟩
    unfold Adj at hadj
    rcases hadj with h | h
    · refine ⟨⟨s x, by omega⟩, ⟨s y + 1, by omega⟩, ?_, ?_, ?_⟩
      · intro e; have := congrArg Fin.val e; simp only at this; omega
      · exact build _ x y (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, by omega⟩)
      · exact build _ y x (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, by omega⟩)
    · refine ⟨⟨s y, by omega⟩, ⟨s x + 1, by omega⟩, ?_, ?_, ?_⟩
      · intro e; have := congrArg Fin.val e; simp only at this; omega
      · exact build _ y x (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, by omega⟩)
      · exact build _ x y (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, by omega⟩)
  · have build : ∀ k : Fin (n + 1), ((k : ℕ) = s x ∨ (k : ℕ) = s x + 1) → Rule s k := by
      intro k hk
      refine ⟨oneVal_of hs hv hvx hk hsx ?_, v, u, x, hv, hu, hx, Or.inl hk⟩
      intro y hyx hvy hadj
      have h1 : (y : ℕ) ≠ x := fun h => hyx (Fin.ext h)
      have h2 : ¬ Adj (s x) (s y) := fun h => hy ⟨y, by omega, h⟩
      have h3 := val_ne s h1
      have h4 := hnadj y hvy
      have m1 := mv_spec s k v
      have m2 := mv_spec s k y
      unfold Adj at hadj h2
      omega
    refine ⟨⟨s x, by omega⟩, ⟨s x + 1, by omega⟩, ?_, build _ (Or.inl rfl), build _ (Or.inr rfl)⟩
    intro e; have := congrArg Fin.val e; simp only at this; omega

/-! ### A permutation that the rule misses -/

/-- `4, 6, 8, ..., 0, 2, 1, 3, 5, 7, ...` -/
def witFun (n i : ℕ) : ℕ :=
  if i < (n - 3) / 2 then 2 * i + 4
  else if i = (n - 3) / 2 then 0
  else if i = (n - 3) / 2 + 1 then 2
  else 2 * (i - (n - 3) / 2) - 3

lemma witFun_spec (n i : ℕ) : ∃ q, 2 * q ≤ n - 3 ∧ n - 3 ≤ 2 * q + 1 ∧ q = (n - 3) / 2 ∧
    ((i < q ∧ witFun n i = 2 * i + 4) ∨ (i = q ∧ witFun n i = 0) ∨
      (i = q + 1 ∧ witFun n i = 2) ∨ (q + 2 ≤ i ∧ witFun n i + 3 = 2 * (i - q))) := by
  refine ⟨(n - 3) / 2, by omega, by omega, rfl, ?_⟩
  unfold witFun
  split_ifs <;> omega

lemma exists_wit {n : ℕ} (hn : 4 ≤ n) : ∃ t : Perm (Fin n), ∀ i, (t i : ℕ) = witFun n i := by
  have hb : ∀ i : Fin n, witFun n i < n := by
    intro i
    obtain ⟨q, h1, h2, -, h3⟩ := witFun_spec n i
    have := i.isLt
    omega
  let f : Fin n → Fin n := fun i => ⟨witFun n i, hb i⟩
  have hf : Function.Injective f := by
    intro i j h
    have h : witFun n i = witFun n j := congrArg Fin.val h
    obtain ⟨q, h1, h2, h3, h4⟩ := witFun_spec n i
    obtain ⟨q', h1', h2', h3', h4'⟩ := witFun_spec n j
    apply Fin.ext
    omega
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), fun i => rfl⟩

lemma wit_oneVal {n : ℕ} (hn : 4 ≤ n) {t : Perm (Fin n)} (ht : ∀ i, (t i : ℕ) = witFun n i) :
    OneVal t := by
  have hq : (n - 3) / 2 + 3 < n := by omega
  have e1 : witFun n ((n - 3) / 2 + 1) = 2 := by simp [witFun]
  have e2 : witFun n ((n - 3) / 2 + 2) = 1 := by simp [witFun]
  refine ⟨⟨(n - 3) / 2 + 1, by omega⟩, ⟨(n - 3) / 2 + 2, by omega⟩, rfl, ?_, ?_, ?_, ?_⟩
  · rw [ht]; simp only [e1]; omega
  · rw [ht]; simp only [e2]; omega
  · rw [ht, ht]; simp only [e1, e2]; right; rfl
  · intro i j hij hadj
    rw [ht, ht] at hadj
    obtain ⟨q, h1, h2, h3, h4⟩ := witFun_spec n i
    obtain ⟨q', h1', h2', h3', h4'⟩ := witFun_spec n j
    unfold Adj at hadj
    apply Fin.ext
    simp only
    omega

lemma wit_missed {n : ℕ} (hn : 3 ≤ n) {t : Perm (Fin (n + 1))}
    (ht : ∀ i, (t i : ℕ) = witFun (n + 1) i) {s : Perm (Fin (n + 1))} (hs : Good s)
    {k : Fin (n + 1)} (h : Rule s k) : mv s k ≠ t := by
  intro e
  obtain ⟨v, u, x, z, hv, hu, hx, hz, hk, -⟩ := partner h
  have b := rule_bad hv (z := z) (by omega) hk
  set q := (n + 1 - 3) / 2 with hq
  have hq3 : q + 3 < n + 1 := by omega
  have f0 : witFun (n + 1) q = 0 := by unfold witFun; split_ifs <;> omega
  have f1 : witFun (n + 1) (q + 1) = 2 := by unfold witFun; split_ifs <;> omega
  have f2 : witFun (n + 1) (q + 2) = 1 := by unfold witFun; split_ifs <;> omega
  have f3 : witFun (n + 1) (q + 3) = 3 := by unfold witFun; split_ifs <;> omega
  let P0 : Fin (n + 1) := ⟨q, by omega⟩
  let P1 : Fin (n + 1) := ⟨q + 1, by omega⟩
  let P2 : Fin (n + 1) := ⟨q + 2, by omega⟩
  let P3 : Fin (n + 1) := ⟨q + 3, by omega⟩
  have t0 : (mv s k P0 : ℕ) = 0 := by rw [e, ht]; exact f0
  have t1 : (mv s k P1 : ℕ) = 2 := by rw [e, ht]; exact f1
  have t2 : (mv s k P2 : ℕ) = 1 := by rw [e, ht]; exact f2
  have t3 : (mv s k P3 : ℕ) = 3 := by rw [e, ht]; exact f3
  have a0 := mv_spec s k P0
  have a1 := mv_spec s k P1
  have a2 := mv_spec s k P2
  have a3 := mv_spec s k P3
  have av := mv_spec s k v
  have g1 := hs P0 P1 rfl
  have g3 := hs P2 P3 rfl
  unfold Adj at g1 g3
  rcases bad_unique h.1 hz b (v' := P1) (z' := P2) (Or.inl rfl) (by unfold Adj; omega) with
    ⟨e1, -⟩ | ⟨e1, -⟩
  · rw [e1] at hv av
    have d := val_ne s (i := P0) (j := P1) (by simp [P0, P1])
    have d2 := val_ne s (i := P2) (j := P1) (by simp [P2, P1])
    have d3 := val_ne s (i := P3) (j := P1) (by simp [P3, P1])
    omega
  · rw [e1] at hv av
    have d := val_ne s (i := P0) (j := P2) (by simp [P0, P2])
    have d2 := val_ne s (i := P1) (j := P2) (by simp [P2, P1])
    omega

open Classical in
lemma stepC {n : ℕ} (hn : 3 ≤ n) :
    2 * a (n + 1) < (univ.filter fun σ : Perm (Fin (n + 1)) => OneVal σ).card := by
  obtain ⟨t, ht⟩ := exists_wit (n := n + 1) (by omega)
  set S : Finset (Perm (Fin (n + 1))) := univ.filter fun σ => Good σ with hS
  set K : Perm (Fin (n + 1)) → Finset (Fin (n + 1)) := fun s => univ.filter fun k => Rule s k
    with hK
  have h1 : 2 * a (n + 1) ≤ (S.sigma K).card := by
    rw [Finset.card_sigma, mul_comm, ← smul_eq_mul]
    refine Finset.card_nsmul_le_sum S _ 2 ?_
    intro s hs
    obtain ⟨k₁, k₂, hne, h1, h2⟩ := rule_two (by omega) s (by simpa [hS] using hs)
    exact Finset.one_lt_card.2 ⟨k₁, by simpa [hK] using h1, k₂, by simpa [hK] using h2, hne⟩
  have h2 : (S.sigma K).card ≤
      ((univ.filter fun σ : Perm (Fin (n + 1)) => OneVal σ).erase t).card := by
    refine Finset.card_le_card_of_injOn (fun x => mv x.1 x.2) ?_ ?_
    · rintro ⟨s, k⟩ h
      simp only [hS, hK, coe_sigma, Set.mem_sigma_iff, coe_filter, mem_univ, true_and,
        Set.mem_ofPred_eq] at h
      simp only [coe_erase, coe_filter, mem_univ, true_and, Set.mem_sdiff, Set.mem_ofPred_eq,
        Set.mem_singleton_iff]
      exact ⟨h.2.1, wit_missed hn ht h.1 h.2⟩
    · rintro ⟨s, k⟩ h ⟨s', k'⟩ h' e
      simp only [hS, hK, coe_sigma, Set.mem_sigma_iff, coe_filter, mem_univ, true_and,
        Set.mem_ofPred_eq] at h h'
      obtain ⟨e1, e2⟩ := rule_inj h.1 h'.1 h.2 h'.2 e
      subst e1 e2
      rfl
  have h3 : t ∈ univ.filter fun σ : Perm (Fin (n + 1)) => OneVal σ := by
    simpa using wit_oneVal (by omega) ht
  have h4 := Finset.card_erase_lt_of_mem h3
  omega

/-- The counting form of the answer. -/
theorem count_lt {n : ℕ} (hn : 4 ≤ n) : (n + 1) * a n < a (n + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := stepA m
  change _ ≤ a (m + 1 + 1) at h1
  have h2 := stepB (m + 1)
  have h3 := stepC (n := m) (by omega)
  have h4 : (m + 1 + 1) * a (m + 1) = m * a (m + 1) + 2 * a (m + 1) := by ring
  omega

/-! ### The question as asked -/

/-- `|π (i+1) - π i| ≠ 1` for all neighbouring positions `i`, `i + 1` of a permutation `π`
of `{1, ..., n}`. -/
def Admissible {n : ℕ} (π : Perm (Finset.Icc 1 n)) : Prop :=
  ∀ (i : ℕ) (h1 : 1 ≤ i) (h2 : i + 1 ≤ n),
    |((π ⟨i + 1, Finset.mem_Icc.2 ⟨by omega, h2⟩⟩ : ℕ) : ℤ) -
      ((π ⟨i, Finset.mem_Icc.2 ⟨h1, by omega⟩⟩ : ℕ) : ℤ)| ≠ 1

/-- Every set of permutations is an event. -/
local instance (n : ℕ) : MeasurableSpace (Perm (Finset.Icc 1 n)) := ⊤

/-- The probability that a uniformly random permutation of `{1, ..., n}` is admissible. -/
noncomputable def p (n : ℕ) : ℝ :=
  (MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Perm (Finset.Icc 1 n)))
    {π | Admissible π}).toReal

/-- `0, ..., n-1` and `1, ..., n`. -/
def shift (n : ℕ) : Fin n ≃ Finset.Icc 1 n where
  toFun i := ⟨i + 1, Finset.mem_Icc.2 ⟨by omega, i.isLt⟩⟩
  invFun j := ⟨j - 1, by have := Finset.mem_Icc.1 j.2; omega⟩
  left_inv i := by simp
  right_inv j := by
    have := Finset.mem_Icc.1 j.2
    apply Subtype.ext
    simp only
    omega

lemma good_iff {n : ℕ} (σ : Perm (Fin n)) : Good σ ↔ Admissible ((shift n).permCongr σ) := by
  have val : ∀ (i : ℕ) (h : i + 1 ∈ Finset.Icc 1 n) (h' : i < n),
      (((shift n).permCongr σ ⟨i + 1, h⟩ : Finset.Icc 1 n) : ℕ) = σ ⟨i, h'⟩ + 1 := by
    intro i h h'
    rfl
  constructor
  · intro hg i h1 h2 habs
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [val (j + 1) _ (by omega), val j _ (by omega)] at habs
    have hj1 : j < n := by omega
    refine hg ⟨j, hj1⟩ ⟨j + 1, h2⟩ rfl ?_
    unfold Adj
    push_cast at habs
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).1 habs with h | h
    · left; omega
    · right; omega
  · intro hA i j hij hadj
    have hj := j.isLt
    refine hA (i + 1) (by omega) (by omega) ?_
    have ej : (⟨(i : ℕ) + 1, by omega⟩ : Fin n) = j := Fin.ext hij
    rw [val (i + 1) _ (by omega), val i _ i.isLt, ej, Fin.eta]
    unfold Adj at hadj
    rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
    push_cast
    omega

open Classical in
lemma p_eq (n : ℕ) : p n = (a n : ℝ) / (n.factorial : ℝ) := by
  have hc : (univ.filter fun π : Perm (Finset.Icc 1 n) => Admissible π).card = a n := by
    unfold a
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact (Fintype.card_congr ((shift n).permCongr.subtypeEquiv fun σ => good_iff σ)).symm
  have hn : Fintype.card (Perm (Finset.Icc 1 n)) = n.factorial := by
    rw [Fintype.card_perm, Fintype.card_coe, Nat.card_Icc, Nat.add_sub_cancel]
  unfold p
  rw [MeasureTheory.Measure.uniformOfFinset_apply]
  simp only [Set.mem_ofPred_eq]
  rw [hc, Finset.card_univ, hn, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

/-- **TheoremDB P2536.** For every `n ≥ 4`, a uniformly random permutation of `{1, ..., n+1}` has
no two neighbouring entries differing by one with strictly larger probability than a uniformly
random permutation of `{1, ..., n}`. -/
theorem theoremDB_P2536 : ∀ n : ℕ, 4 ≤ n → p n < p (n + 1) := by
  intro n hn
  rw [p_eq, p_eq, Nat.factorial_succ]
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hc : ((n : ℝ) + 1) * a n < a (n + 1) := by exact_mod_cast count_lt hn
  push_cast
  rw [div_lt_div_iff₀ hf (by positivity)]
  nlinarith

end NoAdjacentConsecutive

#print axioms NoAdjacentConsecutive.count_lt
#print axioms NoAdjacentConsecutive.theoremDB_P2536
