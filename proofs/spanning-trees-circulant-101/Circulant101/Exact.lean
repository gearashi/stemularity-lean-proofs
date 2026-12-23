module

public import Circulant101.Spectrum

@[expose] public section

/-!
# The exact value of `sqrtProd {1, 15, 18, 22, 27}`

Polynomials in `z = exp (2 pi i / 101)` are lists of 101 natural coefficients, and
multiplication by a power of `z` is a rotation of the list. The product of the fifty eigenvalues
is kept as a difference `ev A - ev B`, so that no subtraction is needed. `runs` evaluates the
fifty steps and the final comparison inside Lean's kernel.
-/

open Finset

namespace Circulant101

/-- The maximizing step set. -/
def best : Finset ℕ := {1, 15, 18, 22, 27}

/-- Run `k l` after evaluating all entries of `l` to literals. -/
noncomputable def forceL (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [])
    (fun a _ ih k => ih fun l' =>
      Nat.rec (k ((nat_lit 0) :: l')) (fun m _ => k (Nat.succ m :: l')) a) l k

theorem forceL_eq (l : List ℕ) (k : List ℕ → Bool) : forceL l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    have : forceL (a :: l) k = forceL l fun l' =>
      Nat.rec (k ((nat_lit 0) :: l')) (fun m _ => k (Nat.succ m :: l')) a := rfl
    rw [this, ih]
    cases a <;> rfl

def addL (l m : List ℕ) : List ℕ := List.zipWith Nat.add l m

def rot (l : List ℕ) (t : ℕ) : List ℕ := l.drop t ++ l.take t

/-- Multiplication by `z^t + z^(-t)`. -/
def nbr (l : List ℕ) (t : ℕ) : List ℕ := addL (rot l t) (rot l (101 - t))

/-- Multiplication by the sum of `z^(ks) + z^(-ks)` over the five steps. -/
def nbrs (k : ℕ) (l : List ℕ) : List ℕ :=
  addL (nbr l (k * 1 % 101)) (addL (nbr l (k * 15 % 101)) (addL (nbr l (k * 18 % 101))
    (addL (nbr l (k * 22 % 101)) (nbr l (k * 27 % 101)))))

/-- One step: `(A, B) ↦ (10 A + N B, 10 B + N A)`. -/
noncomputable def runs (fin : List ℕ → List ℕ → Bool) (ks : List ℕ) : List ℕ → List ℕ → Bool :=
  List.rec fin (fun k _ ih A B =>
    forceL (addL (A.map (Nat.mul 10)) (nbrs k B)) fun A' =>
      forceL (addL (B.map (Nat.mul 10)) (nbrs k A)) fun B' => ih A' B') ks

/-- The square root of `101 * maximum`. -/
def sqrtMax : ℕ := 16538915230279890254652750562250871642503235221231

/-- The final comparison: `A - B = sqrtMax` modulo `1 + z + ... + z^100 = 0`. -/
def finalTest (A B : List ℕ) : Bool :=
  decide (addL A (List.replicate 101 (B.getD 1 0)) =
    addL B ((sqrtMax + A.getD 1 0) :: List.replicate 100 (A.getD 1 0)))

theorem runs_true : runs finalTest ((List.range 50).map (· + 1))
    (1 :: List.replicate 100 0) (List.replicate 101 0) = true := by decide +kernel

/-! ### Meaning of the list operations -/

variable {z : ℂ}

/-- Evaluation at `z`. -/
def evL (z : ℂ) : List ℕ → ℂ
  | [] => 0
  | a :: l => a + z * evL z l

theorem evL_append (l m : List ℕ) : evL z (l ++ m) = evL z l + z ^ l.length * evL z m := by
  induction l with
  | nil => simp [evL]
  | cons a l ih => simp only [List.cons_append, evL, ih, List.length_cons, pow_succ]; ring

theorem evL_addL : ∀ (l m : List ℕ), l.length = m.length →
    evL z (addL l m) = evL z l + evL z m
  | [], [], _ => by simp [addL, evL]
  | a :: l, b :: m, h => by
    have ih := evL_addL l m (by simpa using h)
    simp only [addL] at ih
    have h1 : Nat.add a b = a + b := rfl
    simp only [addL, List.zipWith_cons_cons, evL, ih, h1]
    push_cast; ring

theorem evL_map (n : ℕ) (l : List ℕ) : evL z (l.map (Nat.mul n)) = n * evL z l := by
  induction l with
  | nil => simp [evL]
  | cons a l ih =>
    have h1 : Nat.mul n a = n * a := rfl
    simp only [List.map_cons, evL, ih, h1]
    push_cast; ring

theorem length_addL {l m : List ℕ} (hl : l.length = 101) (hm : m.length = 101) :
    (addL l m).length = 101 := by simp [addL, hl, hm]

theorem length_rot {l : List ℕ} (hl : l.length = 101) (t : ℕ) : (rot l t).length = 101 := by
  simp [rot, hl]; omega

theorem evL_rot (hz : z ^ 101 = 1) {l : List ℕ} (hl : l.length = 101) {t : ℕ} (ht : t ≤ 101) :
    evL z (rot l t) = z ^ (101 - t) * evL z l := by
  have h1 : evL z l = evL z (l.take t) + z ^ t * evL z (l.drop t) := by
    conv_lhs => rw [← List.take_append_drop t l, evL_append]
    rw [List.length_take, hl, min_eq_left ht]
  rw [rot, evL_append, List.length_drop, hl, h1, mul_add, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel ht, hz]
  ring

theorem evL_nbr (hz : z ^ 101 = 1) {l : List ℕ} (hl : l.length = 101) {t : ℕ} (ht : t ≤ 101) :
    evL z (nbr l t) = (z ^ t + z ^ (101 - t)) * evL z l := by
  rw [nbr, evL_addL _ _ (by rw [length_rot hl, length_rot hl]), evL_rot hz hl ht,
    evL_rot hz hl (Nat.sub_le _ _), Nat.sub_sub_self ht]
  ring

theorem length_nbr {l : List ℕ} (hl : l.length = 101) (t : ℕ) : (nbr l t).length = 101 :=
  length_addL (length_rot hl _) (length_rot hl _)

theorem length_nbrs {l : List ℕ} (hl : l.length = 101) (k : ℕ) : (nbrs k l).length = 101 :=
  length_addL (length_nbr hl _) (length_addL (length_nbr hl _) (length_addL (length_nbr hl _)
    (length_addL (length_nbr hl _) (length_nbr hl _))))

/-- The eigenvalue in terms of `z`. -/
noncomputable def lam (z : ℂ) (k : ℕ) : ℂ :=
  ∑ s ∈ best, (2 - z ^ (k * s % 101) - z ^ (101 - k * s % 101))

theorem evL_nbrs (hz : z ^ 101 = 1) {l : List ℕ} (hl : l.length = 101) (k : ℕ) :
    evL z (nbrs k l) = (10 - lam z k) * evL z l := by
  have h : ∀ s, k * s % 101 ≤ 101 := fun s => (Nat.mod_lt _ (by norm_num)).le
  have hn := fun t => length_nbr hl t
  rw [nbrs, evL_addL, evL_addL, evL_addL, evL_addL, evL_nbr hz hl (h _), evL_nbr hz hl (h _),
    evL_nbr hz hl (h _), evL_nbr hz hl (h _), evL_nbr hz hl (h _), lam, best]
  · rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_singleton]
    ring
  · rw [hn, hn]
  · rw [hn, length_addL (hn _) (hn _)]
  · rw [hn, length_addL (hn _) (length_addL (hn _) (hn _))]
  · rw [hn, length_addL (hn _) (length_addL (hn _) (length_addL (hn _) (hn _)))]

theorem runs_sound (hz : z ^ 101 = 1) (fin : List ℕ → List ℕ → Bool) (r : ℂ)
    (hfin : ∀ A B : List ℕ, A.length = 101 → B.length = 101 → fin A B = true →
      evL z A - evL z B = r) (ks : List ℕ) :
    ∀ A B : List ℕ, A.length = 101 → B.length = 101 → runs fin ks A B = true →
      (evL z A - evL z B) * (ks.map (lam z)).prod = r := by
  induction ks with
  | nil => intro A B hA hB h; simpa using hfin A B hA hB h
  | cons k ks ih =>
    intro A B hA hB h
    have h1 : runs fin (k :: ks) A B = forceL (addL (A.map (Nat.mul 10)) (nbrs k B)) fun A' =>
      forceL (addL (B.map (Nat.mul 10)) (nbrs k A)) fun B' => runs fin ks A' B' := rfl
    rw [h1, forceL_eq, forceL_eq] at h
    have hA' : (A.map (Nat.mul 10)).length = 101 := by rw [List.length_map, hA]
    have hB' : (B.map (Nat.mul 10)).length = 101 := by rw [List.length_map, hB]
    have h2 := ih _ _ (length_addL hA' (length_nbrs hB k)) (length_addL hB' (length_nbrs hA k)) h
    rw [evL_addL _ _ (by rw [hA', length_nbrs hB]), evL_addL _ _ (by rw [hB', length_nbrs hA]),
      evL_map, evL_map, evL_nbrs hz hB, evL_nbrs hz hA] at h2
    rw [List.map_cons, List.prod_cons, ← h2]
    push_cast; ring

theorem evL_replicate (n a : ℕ) : evL z (List.replicate n a) = a * ∑ i ∈ range n, z ^ i := by
  induction n with
  | zero => simp [evL]
  | succ n ih =>
    rw [List.replicate_succ, evL, ih, sum_range_succ', mul_add, mul_sum, mul_sum, mul_sum]
    simp only [pow_succ, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun i _ => by ring

theorem finalTest_sound (hgeom : ∑ i ∈ range 101, z ^ i = 0) (A B : List ℕ)
    (hA : A.length = 101) (hB : B.length = 101) (h : finalTest A B = true) :
    evL z A - evL z B = (sqrtMax : ℂ) := by
  have h1 := congrArg (evL z) (of_decide_eq_true h)
  rw [evL_addL _ _ (by rw [hA, List.length_replicate]),
    evL_addL _ _ (by rw [hB, List.length_cons, List.length_replicate]), evL_replicate, hgeom] at h1
  have h2 : evL z ((sqrtMax + A.getD 1 0) :: List.replicate 100 (A.getD 1 0)) = sqrtMax := by
    have h3 : evL z (List.replicate 101 (A.getD 1 0)) = 0 := by rw [evL_replicate, hgeom, mul_zero]
    rw [List.replicate_succ, evL] at h3
    rw [evL, Nat.cast_add]
    linear_combination h3
  rw [h2] at h1
  linear_combination h1

theorem e_natCast (k : ℕ) : e (k : ZMod 101) = e 1 ^ k := by
  induction k with
  | zero => simp [e_zero]
  | succ n ih => rw [Nat.cast_succ, e_add, ih, pow_succ]

theorem e_one_pow : e 1 ^ 101 = 1 := by
  rw [← e_natCast, show ((101 : ℕ) : ZMod 101) = 0 from ZMod.natCast_self 101, e_zero]

theorem geom : ∑ i ∈ range 101, e 1 ^ i = 0 := by
  have h1 : e 1 ≠ 1 := by
    intro h
    have : ZMod.stdAddChar (1 : ZMod 101) = ZMod.stdAddChar (0 : ZMod 101) := h.trans e_zero.symm
    exact one_ne_zero (ZMod.injective_stdAddChar this)
  have h2 := geom_sum_mul (e 1) 101
  rw [e_one_pow, sub_self] at h2
  exact (mul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 h1)

theorem lam_eq (k : ℕ) : lam (e 1) k = ((∑ s ∈ best, c (s * (k : ZMod 101)) : ℝ) : ℂ) := by
  rw [lam, Complex.ofReal_sum]
  refine sum_congr rfl fun s _ => ?_
  have h1 : (s * (k : ZMod 101)) = ((k * s % 101 : ℕ) : ZMod 101) := by
    rw [ZMod.natCast_mod]; push_cast; ring
  have h2 : -(s * (k : ZMod 101)) = ((101 - k * s % 101 : ℕ) : ZMod 101) := by
    rw [Nat.cast_sub (Nat.mod_lt _ (by norm_num)).le, ZMod.natCast_self, zero_sub, h1]
  rw [ofReal_c, h2, h1, e_natCast, e_natCast]

theorem list_prod_range (f : ℕ → ℂ) (n : ℕ) :
    ((List.range n).map f).prod = ∏ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih, prod_range_succ]; simp

/-- The exact value at the maximizing step set. -/
theorem sqrtProd_best : sqrtProd best = sqrtMax := by
  have h := runs_sound e_one_pow finalTest _ (finalTest_sound geom) _ _ _ (by simp) (by simp)
    runs_true
  have h1 : evL (e 1) (1 :: List.replicate 100 0) - evL (e 1) (List.replicate 101 0) = 1 := by
    rw [evL, evL_replicate, evL_replicate]; simp
  rw [h1, one_mul, List.map_map] at h
  have h2 : ((sqrtProd best : ℝ) : ℂ) = (sqrtMax : ℂ) := by
    rw [← h, list_prod_range, sqrtProd, Complex.ofReal_prod]
    exact prod_congr rfl fun i _ => (lam_eq (i + 1)).symm
  exact_mod_cast h2

end Circulant101
