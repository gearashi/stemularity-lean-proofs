module

public import Mathlib

@[expose] public section

/-!
# The domination number of the circulant graph `C_239(1,7)` is 49

The graph has vertex set `ZMod 239`, and `x` is adjacent to `x ± 1` and `x ± 7` (TheoremDB P3834).

* Upper bound: `{1, 6} ∪ {5, 10, ..., 235}` has 49 elements and dominates.
* Lower bound: a closed neighbourhood has 5 vertices, so 47 vertices reach at most 235 < 239.
  If 48 vertices dominate, they reach `240 = 239 + 1` with repetition, so one vertex `v` is reached
  twice and every other vertex once. Modulo 2 this is a linear system with the circulant matrix of
  `{0, ±1, ±7}`. That matrix is invertible, `E` below is its inverse, and the only solution is
  `x ∈ D ↔ E (x - v) = 0`. This set has 120 elements and not 48.
-/

namespace Circulant239

open Finset

/-! ### Domination -/

/-- `D` is a dominating set of `G`: every vertex is in `D` or adjacent to a vertex of `D`. -/
def IsDominating {V : Type*} (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v, v ∈ D ∨ ∃ u ∈ D, G.Adj u v

/-- The domination number: the least size of a dominating set. -/
noncomputable def dominationNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ D : Finset V, IsDominating G D ∧ D.card = k}

/-- The graph on `ℤ/239ℤ` in which `x` is adjacent to `x ± 1` and `x ± 7`. -/
def C239 : SimpleGraph (ZMod 239) where
  Adj x y := y = x + 1 ∨ y = x - 1 ∨ y = x + 7 ∨ y = x - 7
  symm := by
    constructor
    rintro x y (h | h | h | h) <;> subst h <;> simp
  loopless := by
    constructor
    intro x h
    have h1 : (1 : ZMod 239) ≠ 0 := by decide
    have h7 : (7 : ZMod 239) ≠ 0 := by decide
    rcases h with h | h | h | h
    · exact h1 (by linear_combination -h)
    · exact h1 (by linear_combination h)
    · exact h7 (by linear_combination -h)
    · exact h7 (by linear_combination h)

theorem C239_adj_iff (x y : ZMod 239) :
    C239.Adj x y ↔ y = x + 1 ∨ y = x - 1 ∨ y = x + 7 ∨ y = x - 7 := Iff.rfl

/-- The same graph in Mathlib's notation. -/
theorem C239_eq_circulantGraph : C239 = SimpleGraph.circulantGraph ({1, 7} : Set (ZMod 239)) := by
  ext x y
  rw [SimpleGraph.circulantGraph_adj, C239_adj_iff]
  have h1 : (1 : ZMod 239) ≠ 0 := by decide
  have h7 : (7 : ZMod 239) ≠ 0 := by decide
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h | h | h)
    · exact ⟨fun e => h1 (by linear_combination -h - e), Or.inr (Or.inl (by linear_combination h))⟩
    · exact ⟨fun e => h1 (by linear_combination h + e), Or.inl (Or.inl (by linear_combination -h))⟩
    · exact ⟨fun e => h7 (by linear_combination -h - e), Or.inr (Or.inr (by linear_combination h))⟩
    · exact ⟨fun e => h7 (by linear_combination h + e), Or.inl (Or.inr (by linear_combination -h))⟩
  · rintro ⟨-, (h | h) | (h | h)⟩
    · exact Or.inr (Or.inl (by linear_combination -h))
    · exact Or.inr (Or.inr (Or.inr (by linear_combination -h)))
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (Or.inr (Or.inl (by linear_combination h)))

/-! ### A dominating set with 49 vertices -/

/-- `{1, 6} ∪ {5, 10, ..., 235}`. -/
def D49 : Finset (ZMod 239) :=
  univ.filter fun x => x.val = 1 ∨ x.val = 6 ∨ (x.val % 5 = 0 ∧ x.val ≠ 0)

theorem card_D49 : D49.card = 49 := by decide +kernel

theorem D49_step : ∀ v : ZMod 239,
    v ∈ D49 ∨ v - 1 ∈ D49 ∨ v + 1 ∈ D49 ∨ v - 7 ∈ D49 ∨ v + 7 ∈ D49 := by decide +kernel

theorem isDominating_D49 : IsDominating C239 D49 := by
  intro v
  rcases D49_step v with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr ⟨_, h, Or.inl (by ring)⟩
  · exact Or.inr ⟨_, h, Or.inr (Or.inl (by ring))⟩
  · exact Or.inr ⟨_, h, Or.inr (Or.inr (Or.inl (by ring)))⟩
  · exact Or.inr ⟨_, h, Or.inr (Or.inr (Or.inr (by ring)))⟩

/-! ### The lower bound -/

/-- Sum of `f` over the closed neighbourhood of `x`. -/
def nb {M : Type*} [Add M] (f : ZMod 239 → M) (x : ZMod 239) : M :=
  f x + f (x + 1) + f (x - 1) + f (x + 7) + f (x - 7)

/-- The inverse, modulo 2, of the circulant matrix of the closed neighbourhoods. Binary digit `i`
of the number is the entry at `i`. -/
def E (x : ZMod 239) : ZMod 2 :=
  if Nat.testBit 338560225736793033020995850811530054217146451926776013034685911179702413 x.val
  then 1 else 0

theorem nb_E : ∀ x : ZMod 239, nb E x = if x = 0 then 1 else 0 := by decide +kernel

theorem sum_E : ∑ x, E x = 1 := by decide +kernel

theorem card_E_eq_zero : (univ.filter fun x => E x = 0).card = 120 := by decide +kernel

/-- Summing over all closed neighbourhoods counts every vertex five times. -/
theorem sum_nb (f : ZMod 239 → ℕ) : ∑ x, nb f x = 5 * ∑ x, f x := by
  have h (c : ZMod 239) : ∑ x, f (x + c) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight c) f
  have h' (c : ZMod 239) : ∑ x, f (x - c) = ∑ x, f x := Equiv.sum_comp (Equiv.subRight c) f
  simp only [nb, sum_add_distrib, h, h']
  ring

/-- `E` undoes the neighbourhood sum modulo 2. -/
theorem sum_E_mul_nb (f : ZMod 239 → ZMod 2) (x : ZMod 239) :
    ∑ w, E (x - w) * nb f w = f x := by
  have h (c : ZMod 239) : ∑ w, E (x - w) * f (w + c) = ∑ w, E (x - w + c) * f w := by
    rw [← Equiv.sum_comp (Equiv.addRight c) fun w => E (x - w + c) * f w]
    refine sum_congr rfl fun w _ => ?_
    simp only [Equiv.coe_addRight]
    congr 2
    ring
  have h' (c : ZMod 239) : ∑ w, E (x - w) * f (w - c) = ∑ w, E (x - w - c) * f w := by
    simpa only [sub_eq_add_neg] using h (-c)
  have key : ∑ w, E (x - w) * nb f w = ∑ w, nb E (x - w) * f w := by
    simp only [nb, mul_add, add_mul, sum_add_distrib, h, h']
  rw [key]
  simp only [nb_E, sub_eq_zero, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

/-- A dominating set has at least 49 vertices. -/
theorem le_card_of_isDominating {D : Finset (ZMod 239)} (hD : IsDominating C239 D) :
    49 ≤ D.card := by
  classical
  -- `d` is the indicator function of `D`, and `nb d x` says how often `x` is reached
  set d : ZMod 239 → ℕ := fun x => if x ∈ D then 1 else 0 with hd
  have hsum : ∑ x, d x = D.card := by simp [hd]
  have hpos : ∀ x, 1 ≤ nb d x := by
    intro x
    have aux : ∀ y, y ∈ D → d y = 1 := fun y hy => by simp [hd, hy]
    rcases hD x with h | ⟨u, hu, h | h | h | h⟩
    · have := aux x h; unfold nb; omega
    · have := aux (x - 1) (by rwa [h, add_sub_cancel_right]); unfold nb; omega
    · have := aux (x + 1) (by rwa [h, sub_add_cancel]); unfold nb; omega
    · have := aux (x - 7) (by rwa [h, add_sub_cancel_right]); unfold nb; omega
    · have := aux (x + 7) (by rwa [h, sub_add_cancel]); unfold nb; omega
  -- the excess `nb d x - 1`, summed over all vertices, is `5 |D| - 239`
  have hexc : ∑ x, (nb d x - 1) + 239 = 5 * D.card := by
    rw [← hsum, ← sum_nb]
    have : ∑ x, nb d x = ∑ x, ((nb d x - 1) + 1) :=
      sum_congr rfl fun x _ => (Nat.sub_add_cancel (hpos x)).symm
    rw [this, sum_add_distrib]
    simp [ZMod.card]
  by_contra hlt
  have h48 : D.card = 48 := by omega
  have hone : ∑ x, (nb d x - 1) = 1 := by omega
  -- so exactly one vertex `v` is reached twice
  obtain ⟨v, hv⟩ : ∃ v, nb d v - 1 ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at hone
  have hsplit := add_sum_erase univ (fun x => nb d x - 1) (mem_univ v)
  have hvone : nb d v = 2 := by
    have := hpos v
    omega
  have hrest : ∀ x, x ≠ v → nb d x = 1 := by
    intro x hx
    have h0 : ∑ x ∈ univ.erase v, (nb d x - 1) = 0 := by
      omega
    have := (sum_eq_zero_iff.mp h0) x (mem_erase.mpr ⟨hx, mem_univ x⟩)
    have := hpos x
    omega
  -- the same modulo 2
  have hmod : ∀ w, nb (fun x => (d x : ZMod 2)) w = 1 + if w = v then 1 else 0 := by
    intro w
    have hc : nb (fun x => (d x : ZMod 2)) w = ((nb d w : ℕ) : ZMod 2) := by simp [nb]
    rw [hc]
    by_cases hw : w = v
    · subst hw
      rw [hvone, ite_eq_left rfl]
      decide
    · rw [hrest w hw, ite_eq_right hw]
      decide
  have hsol : ∀ x, (d x : ZMod 2) = 1 + E (x - v) := by
    intro x
    have hs : ∑ w, E (x - w) = 1 := (Equiv.sum_comp (Equiv.subLeft x) E).trans sum_E
    rw [← sum_E_mul_nb (fun x => (d x : ZMod 2)) x]
    simp only [hmod, mul_add, mul_one, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ,
      ite_true, hs]
  have hmem : ∀ x, x ∈ D ↔ E (x - v) = 0 := by
    intro x
    have h2 : ∀ a : ZMod 2, (1 : ZMod 2) = 1 + a ↔ a = 0 := by decide
    have h3 : ∀ a : ZMod 2, (0 : ZMod 2) = 1 + a ↔ ¬ a = 0 := by decide
    have := hsol x
    by_cases hx : x ∈ D
    · simp only [hd, hx, ite_true, Nat.cast_one] at this
      simp only [hx, true_iff]
      exact (h2 _).mp this
    · simp only [hd, hx, ite_false, Nat.cast_zero] at this
      simp only [hx, false_iff]
      exact (h3 _).mp this
  -- a set of this form has 120 elements
  have hcard : D.card = (univ.filter fun x => E x = 0).card := by
    refine card_bij (fun x _ => x - v) ?_ ?_ ?_
    · intro x hx; simpa using (hmem x).mp hx
    · intro x _ y _ h; exact sub_left_injective h
    · intro y hy
      refine ⟨y + v, (hmem _).mpr ?_, add_sub_cancel_right y v⟩
      simpa using hy
  rw [card_E_eq_zero] at hcard
  omega

/-! ### The answer -/

theorem isLeast_card : IsLeast {k | ∃ D, IsDominating C239 D ∧ D.card = k} 49 :=
  ⟨⟨D49, isDominating_D49, card_D49⟩, fun _ ⟨_, hD, hk⟩ => hk ▸ le_card_of_isDominating hD⟩

/-- **The domination number of `C_239(1,7)` is 49.** -/
theorem dominationNumber_C239 : dominationNumber C239 = 49 := isLeast_card.csInf_eq

/-- The same for Mathlib's circulant graph. -/
theorem dominationNumber_circulantGraph :
    dominationNumber (SimpleGraph.circulantGraph ({1, 7} : Set (ZMod 239))) = 49 :=
  C239_eq_circulantGraph ▸ dominationNumber_C239

end Circulant239
