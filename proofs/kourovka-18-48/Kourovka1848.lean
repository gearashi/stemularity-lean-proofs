module

public import Mathlib

@[expose] public section

/-!
# Kourovka Notebook 18.48 (S. Kohl)

*Is it true that there are only finitely many integers which occur as orders of products of two
class transpositions?* (For the definition, see 17.57.)

Definition, 17.57: let `r(m) = {r + km | k ∈ ℤ}` for integers `0 ≤ r < m`. For
`r₁(m₁) ∩ r₂(m₂) = ∅` the class transposition `τ_{r₁(m₁), r₂(m₂)}` is the involution which
interchanges `r₁ + k m₁` and `r₂ + k m₂` for each integer `k` and fixes everything else.

The answer is yes (A. Iskra, arXiv:2610.01793v1). This file proves the full result:

* `kourovka_18_48`: only finitely many positive integers occur as orders;
* `orderOf_dvd_840`: a finite order divides 840;
* `order_840_occurs`: the order 840 occurs, for `τ_{0(40),18(28)} * τ_{4(42),5(15)}`;
* `kourovka_18_48_max`: 840 is the largest order that occurs.

`orderOf g = 0` is Mathlib's convention for infinite order.

The reduction to words of length 7 and the forbidden words are Iskra's. The arguments here are
arranged differently: there is no graph and no word alphabet, repeated blocks are excluded by an
explicit integer orbit instead of an induction, and the bound 8 on cycle lengths comes from two
fixed steps at distance at most 8. This file does not use the atlas-lean proof.
-/

namespace Kourovka1848

/-! ## Definitions -/

/-- The residue class `r(m) = {r + k m | k ∈ ℤ}`. -/
def cls (r m : ℤ) : Set ℤ := {x | ∃ k : ℤ, x = r + k * m}

/-- `τ` is the class transposition `τ_{r₁(m₁), r₂(m₂)}` of Kourovka 17.57. -/
structure IsCT (τ : Equiv.Perm ℤ) (r₁ m₁ r₂ m₂ : ℤ) : Prop where
  range₁ : 0 ≤ r₁ ∧ r₁ < m₁
  range₂ : 0 ≤ r₂ ∧ r₂ < m₂
  disj : cls r₁ m₁ ∩ cls r₂ m₂ = ∅
  map₁ : ∀ k : ℤ, τ (r₁ + k * m₁) = r₂ + k * m₂
  map₂ : ∀ k : ℤ, τ (r₂ + k * m₂) = r₁ + k * m₁
  fix : ∀ x : ℤ, x ∉ cls r₁ m₁ → x ∉ cls r₂ m₂ → τ x = x

/-- `τ` is a class transposition. -/
def IsClassTransposition (τ : Equiv.Perm ℤ) : Prop :=
  ∃ r₁ m₁ r₂ m₂ : ℤ, IsCT τ r₁ m₁ r₂ m₂

/-! ## A permutation of finite order cannot move a segment along itself -/

/-- `g` is affine with positive slope on the arithmetic progression through `x` and `y`. -/
def Par (g : Equiv.Perm ℤ) (x y : ℤ) : Prop :=
  0 < (y - x) * (g y - g x) ∧ ∀ t : ℤ, g (x + (y - x) * t) = g x + (g y - g x) * t

theorem Par.comp {g h : Equiv.Perm ℤ} {x y : ℤ} (hh : Par h x y) (hg : Par g (h x) (h y)) :
    Par (g * h) x y := by
  refine ⟨?_, fun t => ?_⟩
  · have h1 := mul_pos hh.1 hg.1
    have h2 : (y - x) * (h y - h x) * ((h y - h x) * (g (h y) - g (h x))) =
        (y - x) * (g (h y) - g (h x)) * (h y - h x) ^ 2 := by ring
    rw [h2] at h1
    exact pos_of_mul_pos_left h1 (sq_nonneg _)
  · simp only [Equiv.Perm.mul_apply]
    rw [hh.2, hg.2]

/-- The key obstruction (Iskra, Lemmas 4.1, 4.2 and 5.1 in one step). With `p/q` the slope, the
points with parameters `(q + pⁱ qⁿ⁻ⁱ w)/(q - p)` form an integer orbit that never closes. -/
theorem not_par_self {g : Equiv.Perm ℤ} {n : ℕ} (hn : 0 < n) (hg : g ^ n = 1) (x : ℤ) :
    ¬ Par g x (g x) := by
  rintro ⟨hpos, hmap⟩
  set B := g x - x with hB
  set D := g (g x) - g x with hD
  have hB0 : B ≠ 0 := by rintro h; rw [h] at hpos; simp at hpos
  obtain ⟨d, p, q, hd, hcop, hp, hq⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right D hB0)
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have hpq : 0 < p * q := by
    have : B * D = p * q * (d : ℤ) ^ 2 := by rw [hp, hq]; ring
    rw [this] at hpos
    exact pos_of_mul_pos_left hpos (sq_nonneg _)
  have hq0 : q ≠ 0 := by rintro rfl; simp at hpq
  -- an integer orbit of parameters closes after `n` steps
  have closes (t : ℕ → ℤ) (ht : ∀ i < n, q * t (i + 1) = q + p * t i) : t n = t 0 := by
    have run : ∀ i ≤ n, (g ^ i) (x + B * t 0) = x + B * t i := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        intro hi
        rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), hmap, hp]
        have hx : g x = x + B := by rw [hB]; ring
        rw [hx, hq]
        linear_combination (-(d : ℤ)) * ht i (by omega)
    have h := run n le_rfl
    rw [hg, Equiv.Perm.one_apply] at h
    exact (mul_left_cancel₀ hB0 (add_left_cancel h)).symm
  by_cases hpe : p = q
  · have h := closes (fun i => i) (fun i _ => by rw [hpe]; push_cast; ring)
    simp at h
    omega
  · set e := q - p with he
    have he0 : e ≠ 0 := by rw [he]; intro h; exact hpe (by omega)
    have hce : IsCoprime e (q ^ n) := by
      apply IsCoprime.pow_right
      have h1 : IsCoprime p q := Int.isCoprime_iff_gcd_eq_one.mpr hcop
      have h2 : IsCoprime (-p) q := h1.neg_left
      have h3 := h2.add_mul_right_left 1
      rw [he]
      convert h3 using 1
      ring
    obtain ⟨a, b, hab⟩ := hce
    obtain ⟨w, hw0, hw⟩ : ∃ w : ℤ, w ≠ 0 ∧ e ∣ q + q ^ n * w := by
      by_cases hz : -(q * b) = 0
      · refine ⟨-(q * b) + e, by rw [hz]; simpa using he0, q * a + q ^ n, ?_⟩
        linear_combination (-q) * hab
      · refine ⟨-(q * b), hz, q * a, ?_⟩
        linear_combination (-q) * hab
    have hdiv : ∀ i ≤ n, e ∣ q + p ^ i * q ^ (n - i) * w := by
      intro i hi
      have h1 : e ∣ q ^ i - p ^ i := sub_dvd_pow_sub_pow q p i
      have h2 : q + p ^ i * q ^ (n - i) * w =
          (q + q ^ n * w) - (q ^ i - p ^ i) * (q ^ (n - i) * w) := by
        have : q ^ n = q ^ i * q ^ (n - i) := by rw [← pow_add]; congr 1; omega
        rw [this]; ring
      rw [h2]
      exact dvd_sub hw (h1.mul_right _)
    choose! t ht using hdiv
    have hc := closes t (fun i hi => by
      apply mul_left_cancel₀ he0
      have h1 := ht i (by omega)
      have h2 := ht (i + 1) (by omega)
      have h3 : q ^ (n - i) = q ^ (n - (i + 1)) * q := by rw [← pow_succ]; congr 1; omega
      rw [h3] at h1
      rw [pow_succ] at h2
      linear_combination (-q) * h2 + p * h1 + q * he)
    have h0 := ht 0 (by omega)
    have h1 := ht n le_rfl
    rw [hc] at h1
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.sub_self, mul_one] at h0 h1
    have h2 : p ^ n = q ^ n := by
      apply mul_right_cancel₀ hw0
      linear_combination h1 - h0
    have h3 : p.natAbs = q.natAbs := by
      apply Nat.pow_left_injective (n := n) (by omega)
      simpa [Int.natAbs_pow] using congrArg Int.natAbs h2
    rcases Int.natAbs_eq_natAbs_iff.mp h3 with h | h
    · exact hpe h
    · rw [h] at hpq
      nlinarith [sq_nonneg q]

theorem exists_bezout {a b c : ℤ} (h : (Int.gcd a b : ℤ) ∣ c) : ∃ x y : ℤ, c = a * x + b * y := by
  obtain ⟨z, rfl⟩ := h
  refine ⟨Int.gcdA a b * z, Int.gcdB a b * z, ?_⟩
  linear_combination z * Int.gcd_eq_gcd_ab a b

/-! ## The data of a class transposition, indexed by the two sides -/

/-- A class transposition with its two classes indexed by `Bool`. -/
structure CT where
  τ : Equiv.Perm ℤ
  r : Bool → ℤ
  m : Bool → ℤ
  pos : ∀ s, 0 < m s
  disj : ∀ k l : ℤ, r false + k * m false ≠ r true + l * m true
  map : ∀ s k, τ (r s + k * m s) = r (!s) + k * m (!s)
  fix : ∀ x, (∀ s k, x ≠ r s + k * m s) → τ x = x

theorem IsClassTransposition.exists_CT {τ : Equiv.Perm ℤ} (h : IsClassTransposition τ) :
    ∃ T : CT, T.τ = τ := by
  obtain ⟨r₁, m₁, r₂, m₂, h⟩ := h
  refine ⟨⟨τ, fun s => if s then r₂ else r₁, fun s => if s then m₂ else m₁, ?_, ?_, ?_, ?_⟩, rfl⟩
  · have := h.range₁
    have := h.range₂
    rintro (_ | _) <;> simp <;> omega
  · intro k l hkl
    have h1 : r₁ + k * m₁ ∈ cls r₁ m₁ ∩ cls r₂ m₂ := ⟨⟨k, rfl⟩, ⟨l, by simpa using hkl⟩⟩
    rw [h.disj] at h1
    exact h1
  · rintro (_ | _) k
    · simpa using h.map₁ k
    · simpa using h.map₂ k
  · intro x hx
    apply h.fix x
    · rintro ⟨k, hk⟩
      exact hx false k (by simpa using hk)
    · rintro ⟨k, hk⟩
      exact hx true k (by simpa using hk)

namespace CT

/-- `x` lies in the class on side `s`. -/
def Mem (T : CT) (s : Bool) (x : ℤ) : Prop := ∃ k : ℤ, x = T.r s + k * T.m s

theorem exists_mem (T : CT) {x : ℤ} (h : T.τ x ≠ x) : ∃ s, T.Mem s x := by
  by_contra hc
  apply h
  apply T.fix
  intro s k hk
  exact hc ⟨s, k, hk⟩

theorem mem_map (T : CT) {s : Bool} {x : ℤ} (h : T.Mem s x) : T.Mem (!s) (T.τ x) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k, T.map s k⟩

theorem invol (T : CT) (x : ℤ) : T.τ (T.τ x) = x := by
  by_cases h : T.τ x = x
  · rw [h, h]
  · obtain ⟨s, k, rfl⟩ := T.exists_mem h
    rw [T.map, T.map, Bool.not_not]

theorem mul_self (T : CT) : T.τ * T.τ = 1 := by
  ext x
  simp [T.invol]

/-- A class transposition is affine on each of its two classes. -/
theorem shift (T : CT) {s : Bool} {x : ℤ} (h : T.Mem s x) (j : ℤ) :
    T.Mem s (x + j * T.m s) ∧ T.τ (x + j * T.m s) = T.τ x + j * T.m (!s) := by
  obtain ⟨k, rfl⟩ := h
  have h1 : T.r s + k * T.m s + j * T.m s = T.r s + (k + j) * T.m s := by ring
  refine ⟨⟨k + j, h1⟩, ?_⟩
  rw [h1, T.map, T.map]
  ring

theorem diff (T : CT) {s : Bool} {x y : ℤ} (hx : T.Mem s x) (hy : T.Mem s y) :
    ∃ j : ℤ, y = x + j * T.m s := by
  obtain ⟨k, rfl⟩ := hx
  obtain ⟨l, rfl⟩ := hy
  exact ⟨l - k, by ring⟩

theorem par (T : CT) {s : Bool} {x y : ℤ} (hx : T.Mem s x) (hy : T.Mem s y) (hxy : x ≠ y) :
    Par T.τ x y := by
  obtain ⟨j, rfl⟩ := T.diff hx hy
  have hj : j ≠ 0 := by rintro rfl; simp at hxy
  constructor
  · rw [(T.shift hx j).2]
    have h1 : 0 < j ^ 2 * (T.m s * T.m (!s)) := by
      have := T.pos s
      have := T.pos (!s)
      positivity
    calc 0 < j ^ 2 * (T.m s * T.m (!s)) := h1
      _ = _ := by ring
  · intro t
    have h1 : x + (x + j * T.m s - x) * t = x + (j * t) * T.m s := by ring
    rw [h1, (T.shift hx _).2, (T.shift hx _).2]
    ring

/-! ## The three kinds of forbidden patterns -/

/-- Repeated block of two letters. -/
theorem no_two (T S : CT) {n : ℕ} (hn : 0 < n) (hf : (S.τ * T.τ) ^ n = 1) {a b : Bool}
    {z0 z1 z2 z3 : ℤ} (e1 : T.τ z0 = z1) (e2 : S.τ z1 = z2) (e3 : T.τ z2 = z3)
    (h0 : T.Mem a z0) (h1 : S.Mem b z1) (h2 : T.Mem a z2) (h3 : S.Mem b z3) : z2 = z0 := by
  by_contra hne
  subst e1 e2 e3
  have hne' : z0 ≠ S.τ (T.τ z0) := fun h => hne h.symm
  have p1 := T.par h0 h2 hne'
  have p2 := S.par h1 h3 (fun h => hne' (T.τ.injective h))
  exact not_par_self hn hf z0 (p1.comp p2)

/-- Repeated block of four letters. -/
theorem no_four (T S : CT) {n : ℕ} (hn : 0 < n) (hf : (S.τ * T.τ) ^ n = 1) {a b c d : Bool}
    {z0 z1 z2 z3 z4 z5 z6 z7 : ℤ} (e1 : T.τ z0 = z1) (e2 : S.τ z1 = z2) (e3 : T.τ z2 = z3)
    (e4 : S.τ z3 = z4) (e5 : T.τ z4 = z5) (e6 : S.τ z5 = z6) (e7 : T.τ z6 = z7)
    (h0 : T.Mem a z0) (h1 : S.Mem b z1) (h2 : T.Mem c z2) (h3 : S.Mem d z3)
    (h4 : T.Mem a z4) (h5 : S.Mem b z5) (h6 : T.Mem c z6) (h7 : S.Mem d z7) : z4 = z0 := by
  by_contra hne
  have hne0 : z0 ≠ z4 := fun h => hne h.symm
  have hne1 : z1 ≠ z5 := by rw [← e1, ← e5]; exact fun h => hne0 (T.τ.injective h)
  have hne2 : z2 ≠ z6 := by rw [← e2, ← e6]; exact fun h => hne1 (S.τ.injective h)
  have hne3 : z3 ≠ z7 := by rw [← e3, ← e7]; exact fun h => hne2 (T.τ.injective h)
  have p1 := T.par h0 h4 hne0
  have p2 := S.par h1 h5 hne1
  have p3 := T.par h2 h6 hne2
  have p4 := S.par h3 h7 hne3
  rw [← e1, ← e5] at p2
  have q1 := p1.comp p2
  have k2 : (S.τ * T.τ) z0 = z2 := by rw [Equiv.Perm.mul_apply, e1, e2]
  have k6 : (S.τ * T.τ) z4 = z6 := by rw [Equiv.Perm.mul_apply, e5, e6]
  rw [← e3, ← e7] at p4
  have q2 := p3.comp p4
  rw [← k2, ← k6] at q2
  have q3 := q1.comp q2
  have k4 : (S.τ * T.τ * (S.τ * T.τ)) z0 = z4 := by
    rw [Equiv.Perm.mul_apply, k2, Equiv.Perm.mul_apply, e3, e4]
  rw [← k4] at q3
  refine not_par_self hn ?_ z0 q3
  rw [← pow_two, ← pow_mul, Nat.mul_comm, pow_mul, hf, one_pow]

/-- Two opposite triples (Iskra, Lemma 5.3). -/
theorem no_opposite (T S : CT) {n : ℕ} (hn : 0 < n) (hf : (S.τ * T.τ) ^ n = 1) {s r : Bool}
    {z0 z1 z2 z4 z5 : ℤ} (e1 : T.τ z0 = z1) (e2 : S.τ z1 = z2) (e5 : T.τ z4 = z5)
    (h0 : T.Mem s z0) (h1 : S.Mem r z1) (h2 : T.Mem s z2)
    (h4 : T.Mem (!s) z4) (h4' : S.Mem r z4) (h5 : S.Mem (!r) z5) : z2 = z0 := by
  have h1' : T.Mem (!s) z1 := by rw [← e1]; exact T.mem_map h0
  have h2' : S.Mem (!r) z2 := by rw [← e2]; exact S.mem_map h1
  have h5' : T.Mem s z5 := by rw [← e5]; simpa using T.mem_map h4
  have e0 : T.τ z1 = z0 := by rw [← e1, T.invol]
  -- the moduli
  have hTns := T.pos (!s)
  have hTs := T.pos s
  have hSr := S.pos r
  have hSnr := S.pos (!r)
  obtain ⟨g, a', m', hg, hcop, ha, hm⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left (S.m r) hTns.ne')
  have hg' : (0 : ℤ) < g := by exact_mod_cast hg
  have ha' : 0 < a' := by rw [ha] at hTns; exact pos_of_mul_pos_left hTns hg'.le
  have hm' : 0 < m' := by rw [hm] at hSr; exact pos_of_mul_pos_left hSr hg'.le
  -- moving inside `T(!s) ∩ S(r)`
  have moveT {z : ℤ} (hz : T.Mem (!s) z) (j : ℤ) :
      T.Mem (!s) (z + a' * m' * g * j) ∧ T.τ (z + a' * m' * g * j) = T.τ z + m' * T.m s * j := by
    have h := T.shift hz (m' * j)
    rw [Bool.not_not] at h
    have k : z + m' * j * T.m (!s) = z + a' * m' * g * j := by rw [ha]; ring
    rw [k] at h
    exact ⟨h.1, by rw [h.2]; ring⟩
  have moveS {z : ℤ} (hz : S.Mem r z) (j : ℤ) :
      S.Mem r (z + a' * m' * g * j) ∧
        S.τ (z + a' * m' * g * j) = S.τ z + a' * S.m (!r) * j := by
    have h := S.shift hz (a' * j)
    have k : z + a' * j * S.m r = z + a' * m' * g * j := by rw [hm]; ring
    rw [k] at h
    exact ⟨h.1, by rw [h.2]; ring⟩
  -- every point `y` of the intersection with `S y = T y'` satisfies `S y = T y`
  have key (i j : ℤ) (hij : S.τ (z1 + a' * m' * g * j) = T.τ (z4 + a' * m' * g * i)) :
      S.τ (z1 + a' * m' * g * j) = T.τ (z1 + a' * m' * g * j) := by
    set y := z1 + a' * m' * g * j with hy
    set y' := z4 + a' * m' * g * i with hy'
    have hyT : T.Mem (!s) y := (moveT h1' j).1
    have hyS : S.Mem r y := (moveS h1 j).1
    have hyT' : T.Mem (!s) y' := (moveT h4 i).1
    have hyS' : S.Mem r y' := (moveS h4' i).1
    refine T.no_two S hn hf (a := s) (b := r) (z0 := T.τ y) (T.invol y) rfl
      (z3 := y') ?_ ?_ hyS ?_ hyS'
    · rw [hij, T.invol]
    · simpa using T.mem_map hyT
    · rw [hij]; simpa using T.mem_map hyT'
  -- existence of such a pair
  obtain ⟨β, hβ⟩ := T.diff h2 h5'
  obtain ⟨δ, hδ⟩ := S.diff h2' h5
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hG : (Int.gcd (a' * S.m (!r)) (m' * T.m s) : ℤ) ∣ z5 - z2 := by
    have k1 : (Int.gcd (a' * S.m (!r)) (m' * T.m s) : ℤ) ∣ a' * (z5 - z2) := by
      refine (Int.gcd_dvd_left _ _).trans ⟨δ, ?_⟩
      rw [hδ]; ring
    have k2 : (Int.gcd (a' * S.m (!r)) (m' * T.m s) : ℤ) ∣ m' * (z5 - z2) := by
      refine (Int.gcd_dvd_right _ _).trans ⟨β, ?_⟩
      rw [hβ]; ring
    have k3 := dvd_add (k1.mul_left u) (k2.mul_left v)
    have k4 : u * (a' * (z5 - z2)) + v * (m' * (z5 - z2)) = z5 - z2 := by
      linear_combination (z5 - z2) * huv
    rwa [k4] at k3
  obtain ⟨j, i, hji⟩ := exists_bezout hG
  have step (c : ℤ) : S.τ (z1 + a' * m' * g * (j + m' * T.m s * c)) =
      T.τ (z4 + a' * m' * g * (-i + a' * S.m (!r) * c)) := by
    rw [(moveS h1 _).2, (moveT h4 _).2, e2, e5]
    linear_combination (-1 : ℤ) * hji
  have k0 := key _ _ (step 0)
  have k1 := key _ _ (step 1)
  rw [(moveS h1 _).2, (moveT h1' _).2, e2, e0] at k0 k1
  have hslope : a' * S.m (!r) = m' * T.m s := by
    have hc : m' * T.m s ≠ 0 := by positivity
    apply mul_right_cancel₀ hc
    linear_combination k1 - k0
  linear_combination k0 - (j + m' * T.m s * 0) * hslope

/-- `S` interchanges a point of its first class on side `i` of `T` with a point of its second
class on side `j` of `T`. -/
def Edge (S T : CT) (i j : Bool) : Prop :=
  ∃ p : ℤ, S.Mem false p ∧ T.Mem i p ∧ T.Mem j (S.τ p)

theorem edge_of_step {S T : CT} {a w b : Bool} {z z' : ℤ} (e : S.τ z = z') (h : S.Mem w z)
    (hz : T.Mem a z) (hz' : T.Mem b z') : Edge S T (if w then b else a) (if w then a else b) := by
  subst e
  cases w
  · exact ⟨z, h, hz, hz'⟩
  · exact ⟨S.τ z, S.mem_map h, hz', by rw [S.invol]; exact hz⟩

/-- Three corners (Iskra, Lemma 6.1). -/
theorem no_corner {S T : CT} {i j k l : Bool} (h1 : Edge S T i j) (h2 : Edge S T (!i) j)
    (h3 : Edge S T k l) (h4 : Edge S T k (!l)) : False := by
  obtain ⟨p1, s1, t1, t1'⟩ := h1
  obtain ⟨p2, s2, t2, t2'⟩ := h2
  obtain ⟨p3, s3, t3, t3'⟩ := h3
  obtain ⟨p4, s4, t4, t4'⟩ := h4
  set G : ℤ := (Int.gcd (T.m false) (T.m true) : ℤ) with hG
  have hGm : ∀ s, G ∣ T.m s := by
    rintro (_ | _)
    · exact Int.gcd_dvd_left _ _
    · exact Int.gcd_dvd_right _ _
  have same {s : Bool} {x y : ℤ} (hx : T.Mem s x) (hy : T.Mem s y) : G ∣ y - x := by
    obtain ⟨c, rfl⟩ := T.diff hx hy
    have := (hGm s).mul_left c
    convert this using 1
    ring
  have opp {s : Bool} {x y : ℤ} (hx : T.Mem s x) (hy : T.Mem (!s) y) (c : ℤ)
      (h : G ∣ c * (y - x)) : G ∣ c * (T.r true - T.r false) := by
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    have k1 := ((hGm s).mul_left (c * u))
    have k2 := ((hGm (!s)).mul_left (c * v))
    have k3 := dvd_sub (dvd_add h k1) k2
    cases s
    · convert k3 using 1
      simp only [Bool.not_false]
      ring
    · rw [← Int.dvd_neg]
      convert k3 using 1
      simp only [Bool.not_true]
      ring
  obtain ⟨g, α, β, hg, hcop, hα, hβ⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left (S.m true) (S.pos false).ne')
  have prop {x y : ℤ} (hx : S.Mem false x) (hy : S.Mem false y) :
      β * (y - x) = α * (S.τ y - S.τ x) := by
    obtain ⟨c, rfl⟩ := S.diff hx hy
    rw [(S.shift hx c).2]
    simp only [Bool.not_false]
    rw [hα, hβ]
    ring
  have r1 : G ∣ β * (T.r true - T.r false) := by
    apply opp t1 t2
    rw [prop s1 s2]
    exact (same t1' t2').mul_left α
  have r2 : G ∣ α * (T.r true - T.r false) := by
    apply opp t3' t4'
    rw [← prop s3 s4]
    exact (same t3 t4).mul_left β
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have r3 : G ∣ T.r true - T.r false := by
    have k := dvd_add (r2.mul_left u) (r1.mul_left v)
    convert k using 1
    linear_combination (-(T.r true - T.r false)) * huv
  obtain ⟨x, y, hxy⟩ := exists_bezout r3
  apply T.disj x (-y)
  linear_combination (-1 : ℤ) * hxy

/-! ## No eight consecutive moving steps -/

/-- Two consecutive entrance sides repeat. -/
def Two (a b c d : Bool) : Prop := c = a ∧ d = b

/-- An opposite triple. -/
def Opp (a b c d e f : Bool) : Prop := c = a ∧ d = !b ∧ e = !a ∧ f = !b

/-- The sides of the two ends of an edge, seen from the other transposition. -/
def nb (a w b : Bool) : Bool × Bool := (if w then b else !a, if w then !a else b)

/-- Three pairs of sides are pairwise different. -/
def Dist3 (p q r : Bool × Bool) : Prop := p ≠ q ∧ p ≠ r ∧ q ≠ r

instance (a b c d : Bool) : Decidable (Two a b c d) := by unfold Two; infer_instance
instance (a b c d e f : Bool) : Decidable (Opp a b c d e f) := by unfold Opp; infer_instance
instance (p q r : Bool × Bool) : Decidable (Dist3 p q r) := by unfold Dist3; infer_instance

/-- Iskra's Lemma 6.3, for the 256 sequences of eight sides. -/
theorem cover : ∀ a b c d e f g h : Bool,
    Two a b c d ∨ Two b c d e ∨ Two c d e f ∨ Two d e f g ∨ Two e f g h ∨
    (e = a ∧ f = b ∧ g = c ∧ h = d) ∨
    Opp a b c d e f ∨ Opp b c d e f g ∨ Opp c d e f g h ∨
    Dist3 (nb a b c) (nb c d e) (nb e f g) ∨ Dist3 (nb b c d) (nb d e f) (nb f g h) := by
  decide +kernel

/-- `x` is one of three pairs. -/
def In3 (x p q r : Bool × Bool) : Prop := x = p ∨ x = q ∨ x = r

instance (x p q r : Bool × Bool) : Decidable (In3 x p q r) := by unfold In3; infer_instance

theorem three_corners : ∀ p q r : Bool × Bool, Dist3 p q r →
    ∃ i j k l : Bool, In3 (i, j) p q r ∧ In3 (!i, j) p q r ∧ In3 (k, l) p q r ∧
      In3 (k, !l) p q r := by
  decide +kernel

theorem no_three {S T : CT} {p q r : Bool × Bool} (hp : Edge S T p.1 p.2)
    (hq : Edge S T q.1 q.2) (hr : Edge S T r.1 r.2) (h : Dist3 p q r) : False := by
  have pick {x : Bool × Bool} (hx : In3 x p q r) : Edge S T x.1 x.2 := by
    rcases hx with rfl | rfl | rfl <;> assumption
  obtain ⟨i, j, k, l, h1, h2, h3, h4⟩ := three_corners p q r h
  exact no_corner (pick h1) (pick h2) (pick h3) (pick h4)

/-- Eight consecutive moving steps force one of the returns `z₂ = z₀`, ..., `z₆ = z₄`,
`z₄ = z₀`. -/
theorem eight_steps (T S : CT) {n : ℕ} (hn : 0 < n) (hf : (S.τ * T.τ) ^ n = 1)
    (hf' : (T.τ * S.τ) ^ n = 1)
    {z0 z1 z2 z3 z4 z5 z6 z7 : ℤ} {w0 w1 w2 w3 w4 w5 w6 w7 : Bool}
    (e1 : T.τ z0 = z1) (e2 : S.τ z1 = z2) (e3 : T.τ z2 = z3) (e4 : S.τ z3 = z4)
    (e5 : T.τ z4 = z5) (e6 : S.τ z5 = z6) (e7 : T.τ z6 = z7)
    (h0 : T.Mem w0 z0) (h1 : S.Mem w1 z1) (h2 : T.Mem w2 z2) (h3 : S.Mem w3 z3)
    (h4 : T.Mem w4 z4) (h5 : S.Mem w5 z5) (h6 : T.Mem w6 z6) (h7 : S.Mem w7 z7) :
    z2 = z0 ∨ z3 = z1 ∨ z4 = z2 ∨ z5 = z3 ∨ z6 = z4 ∨ z4 = z0 := by
  have b1 : T.Mem (!w0) z1 := e1 ▸ T.mem_map h0
  have b2 : S.Mem (!w1) z2 := e2 ▸ S.mem_map h1
  have b3 : T.Mem (!w2) z3 := e3 ▸ T.mem_map h2
  have b4 : S.Mem (!w3) z4 := e4 ▸ S.mem_map h3
  have b5 : T.Mem (!w4) z5 := e5 ▸ T.mem_map h4
  have b6 : S.Mem (!w5) z6 := e6 ▸ S.mem_map h5
  rcases cover w0 w1 w2 w3 w4 w5 w6 w7 with
    ⟨h, i⟩ | ⟨h, i⟩ | ⟨h, i⟩ | ⟨h, i⟩ | ⟨h, i⟩ | ⟨h, i, j, k⟩ |
    ⟨h, i, j, k⟩ | ⟨h, i, j, k⟩ | ⟨h, i, j, k⟩ | h | h
  · subst h i
    exact .inl (T.no_two S hn hf e1 e2 e3 h0 h1 h2 h3)
  · subst h i
    exact .inr (.inl (S.no_two T hn hf' e2 e3 e4 h1 h2 h3 h4))
  · subst h i
    exact .inr (.inr (.inl (T.no_two S hn hf e3 e4 e5 h2 h3 h4 h5)))
  · subst h i
    exact .inr (.inr (.inr (.inl (S.no_two T hn hf' e4 e5 e6 h3 h4 h5 h6))))
  · subst h i
    exact .inr (.inr (.inr (.inr (.inl (T.no_two S hn hf e5 e6 e7 h4 h5 h6 h7)))))
  · subst h i j k
    exact .inr (.inr (.inr (.inr (.inr
      (T.no_four S hn hf e1 e2 e3 e4 e5 e6 e7 h0 h1 h2 h3 h4 h5 h6 h7)))))
  · subst h i j k
    rw [Bool.not_not] at b4
    exact .inl (T.no_opposite S hn hf e1 e2 e5 h0 h1 h2 h4 b4 h5)
  · subst h i j k
    rw [Bool.not_not] at b5
    exact .inr (.inl (S.no_opposite T hn hf' e2 e3 e6 h1 h2 h3 h5 b5 h6))
  · subst h i j k
    rw [Bool.not_not] at b6
    exact .inr (.inr (.inl (T.no_opposite S hn hf e3 e4 e7 h2 h3 h4 h6 b6 h7)))
  · exact (no_three (p := nb w0 w1 w2) (q := nb w2 w3 w4) (r := nb w4 w5 w6)
      (edge_of_step e2 h1 b1 h2) (edge_of_step e4 h3 b3 h4) (edge_of_step e6 h5 b5 h6) h).elim
  · exact (no_three (p := nb w1 w2 w3) (q := nb w3 w4 w5) (r := nb w5 w6 w7)
      (edge_of_step e3 h2 b2 h3) (edge_of_step e5 h4 b4 h5) (edge_of_step e7 h6 b6 h7) h).elim

/-! ## Cycles have length at most eight -/

theorem zpow_apply_zpow (f : Equiv.Perm ℤ) (a b y : ℤ) :
    (f ^ a) ((f ^ b) y) = (f ^ (a + b)) y := by
  rw [zpow_add, Equiv.Perm.mul_apply]

/-- `T fᵏ = f⁻ᵏ T` for `f = S T`. -/
theorem flip_zpow (T S : CT) (k : ℤ) (x : ℤ) :
    T.τ (((S.τ * T.τ) ^ k) x) = ((S.τ * T.τ) ^ (-k)) (T.τ x) := by
  have hT : T.τ⁻¹ = T.τ := inv_eq_of_mul_eq_one_left T.mul_self
  have hS : S.τ⁻¹ = S.τ := inv_eq_of_mul_eq_one_left S.mul_self
  have h1 : T.τ * (S.τ * T.τ) * T.τ⁻¹ = (S.τ * T.τ)⁻¹ := by
    rw [mul_inv_rev, hT, hS, mul_assoc, mul_assoc, T.mul_self, mul_one]
  have h2 : T.τ * (S.τ * T.τ) ^ k * T.τ⁻¹ = (S.τ * T.τ) ^ (-k) := by
    rw [← conj_zpow, h1, inv_zpow, zpow_neg]
  have h3 : T.τ * (S.τ * T.τ) ^ k = (S.τ * T.τ) ^ (-k) * T.τ := by
    rw [← h2, inv_mul_cancel_right]
  exact congrArg (fun g : Equiv.Perm ℤ => g x) h3

/-- Among eight consecutive steps from `x` one is fixed, unless `x` has period 1 or 2. In terms
of `f = S T`, step `i` is fixed exactly when `T x = fⁱ x`. -/
theorem fixed_step (T S : CT) {n : ℕ} (hn : 0 < n) (hf : (S.τ * T.τ) ^ n = 1) (x : ℤ)
    (hx1 : (S.τ * T.τ) x ≠ x) (hx2 : ((S.τ * T.τ) ^ (2 : ℤ)) x ≠ x) :
    ∃ i : ℕ, i < 8 ∧ T.τ x = ((S.τ * T.τ) ^ (i : ℤ)) x := by
  by_contra hc
  push Not at hc
  set f := S.τ * T.τ with hfdef
  have hT : T.τ⁻¹ = T.τ := inv_eq_of_mul_eq_one_left T.mul_self
  have hS : S.τ⁻¹ = S.τ := inv_eq_of_mul_eq_one_left S.mul_self
  have hf' : (T.τ * S.τ) ^ n = 1 := by
    have : T.τ * S.τ = f⁻¹ := by rw [hfdef, mul_inv_rev, hT, hS]
    rw [this, inv_pow, hf, inv_one]
  -- the points `z₂ⱼ = fʲ x`, `z₂ⱼ₊₁ = T fʲ x`
  have next (j : ℤ) : S.τ (T.τ ((f ^ j) x)) = (f ^ (j + 1)) x := by
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hfdef, Equiv.Perm.mul_apply]
  have even (j : ℕ) (hj : j < 4) : T.τ ((f ^ (j : ℤ)) x) ≠ (f ^ (j : ℤ)) x := by
    intro h
    rw [flip_zpow] at h
    apply hc (2 * j) (by omega)
    have h' := congrArg (f ^ (j : ℤ)) h
    rw [← hfdef, zpow_apply_zpow, zpow_apply_zpow] at h'
    simp only [add_neg_cancel, zpow_zero, Equiv.Perm.one_apply] at h'
    rw [h']
    congr 2
    push_cast
    ring
  have odd (j : ℕ) (hj : j < 4) :
      S.τ (T.τ ((f ^ (j : ℤ)) x)) ≠ T.τ ((f ^ (j : ℤ)) x) := by
    intro h
    rw [next, flip_zpow] at h
    apply hc (2 * j + 1) (by omega)
    have h' := congrArg (f ^ (j : ℤ)) h
    rw [← hfdef, zpow_apply_zpow, zpow_apply_zpow] at h'
    simp only [add_neg_cancel, zpow_zero, Equiv.Perm.one_apply] at h'
    rw [← h']
    congr 2
    push_cast
    ring
  obtain ⟨w0, h0⟩ := T.exists_mem (even 0 (by omega))
  obtain ⟨w1, h1⟩ := S.exists_mem (odd 0 (by omega))
  obtain ⟨w2, h2⟩ := T.exists_mem (even 1 (by omega))
  obtain ⟨w3, h3⟩ := S.exists_mem (odd 1 (by omega))
  obtain ⟨w4, h4⟩ := T.exists_mem (even 2 (by omega))
  obtain ⟨w5, h5⟩ := S.exists_mem (odd 2 (by omega))
  obtain ⟨w6, h6⟩ := T.exists_mem (even 3 (by omega))
  obtain ⟨w7, h7⟩ := S.exists_mem (odd 3 (by omega))
  have ne1 (j : ℤ) : (f ^ (j + 1)) x ≠ (f ^ j) x := by
    intro h
    rw [zpow_add, Equiv.Perm.mul_apply, zpow_one] at h
    exact hx1 ((f ^ j).injective h)
  have ne1' (j : ℤ) : T.τ ((f ^ (j + 1)) x) ≠ T.τ ((f ^ j) x) :=
    fun h => ne1 j (T.τ.injective h)
  have ne2 : (f ^ (2 : ℤ)) x ≠ (f ^ (0 : ℤ)) x := by simpa using hx2
  rcases eight_steps T S hn hf hf' rfl (next 0) rfl (next 1) rfl (next 2) rfl
    h0 h1 h2 h3 h4 h5 h6 h7 with h | h | h | h | h | h
  · exact ne1 0 h
  · exact ne1' 0 h
  · exact ne1 1 h
  · exact ne1' 1 h
  · exact ne1 2 h
  · exact ne2 h

/-- If the product has finite order, every cycle has length at most 8. -/
theorem short_cycle (T S : CT) {n : ℕ} (hn : 0 < n) (hf : (S.τ * T.τ) ^ n = 1) (x : ℤ) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ 8 ∧ ((S.τ * T.τ) ^ d) x = x := by
  set f := S.τ * T.τ with hfdef
  by_cases hx1 : f x = x
  · exact ⟨1, le_rfl, by omega, by simpa using hx1⟩
  by_cases hx2 : (f ^ (2 : ℤ)) x = x
  · exact ⟨2, by omega, by omega, by exact_mod_cast hx2⟩
  obtain ⟨i, hi, hTi⟩ := fixed_step T S hn hf x hx1 hx2
  -- the next fixed step is at most eight steps later
  suffices h : ∃ i' : ℕ, i' < 8 ∧ T.τ x = (f ^ ((i : ℤ) + ((i' : ℤ) + 1))) x by
    obtain ⟨i', hi', h⟩ := h
    refine ⟨i' + 1, by omega, by omega, ?_⟩
    rw [← hfdef] at hTi
    rw [hTi, zpow_add, Equiv.Perm.mul_apply] at h
    have h' := (f ^ (i : ℤ)).injective h
    exact_mod_cast h'.symm
  have hT : T.τ⁻¹ = T.τ := inv_eq_of_mul_eq_one_left T.mul_self
  have hS : S.τ⁻¹ = S.τ := inv_eq_of_mul_eq_one_left S.mul_self
  have hinv : T.τ * S.τ = f⁻¹ := by rw [hfdef, mul_inv_rev, hT, hS]
  have back (j k : ℤ) (h : (f ^ k) ((f ^ j) x) = (f ^ j) x) : (f ^ k) x = x := by
    rw [zpow_apply_zpow, add_comm, ← zpow_apply_zpow] at h
    exact (f ^ j).injective h
  have neg (k : ℤ) (h : (f ^ (-k)) x = x) : (f ^ k) x = x := by
    have h3 := congrArg (f ^ k) h
    rw [zpow_apply_zpow, add_neg_cancel, zpow_zero,
      Equiv.Perm.one_apply] at h3
    exact h3.symm
  have back' (j k : ℤ) (h : (f ^ (-k)) (T.τ ((f ^ j) x)) = T.τ ((f ^ j) x)) :
      (f ^ k) x = x := by
    have h1 := flip_zpow T S k ((f ^ j) x)
    rw [← hfdef, h] at h1
    exact back j k (T.τ.injective h1)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, i = 2 * j ∨ i + 1 = 2 * j := by
    rcases Nat.even_or_odd' i with ⟨j, h | h⟩
    · exact ⟨j, .inl h⟩
    · exact ⟨j + 1, .inr (by omega)⟩
  rcases hj with hj | hj
  · -- next start: `T fʲ x`, with the roles exchanged
    obtain ⟨i', hi', h⟩ := fixed_step S T hn (by rw [hinv, inv_pow, hf, inv_one])
      (T.τ ((f ^ (j : ℤ)) x))
      (by
        rw [hinv, ← zpow_neg_one]
        intro h
        exact hx1 (by simpa using back' _ 1 h))
      (by
        rw [hinv, inv_zpow, ← zpow_neg]
        exact fun h => hx2 (back' _ _ h))
    refine ⟨i', hi', ?_⟩
    have h1 : S.τ (T.τ ((f ^ (j : ℤ)) x)) = (f ^ ((j : ℤ) + 1)) x := by
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hfdef, Equiv.Perm.mul_apply]
    rw [h1, hinv, inv_zpow, ← zpow_neg, flip_zpow, ← hfdef, zpow_apply_zpow] at h
    have h2 := congrArg (f ^ ((i' : ℤ) + j)) h
    rw [zpow_apply_zpow, zpow_apply_zpow] at h2
    have k1 : (i' : ℤ) + j + (-(i' : ℤ) + -(j : ℤ)) = 0 := by ring
    rw [k1, zpow_zero, Equiv.Perm.one_apply] at h2
    rw [← h2]
    congr 2
    rw [hj]
    push_cast
    ring
  · -- next start: `fʲ x`
    obtain ⟨i', hi', h⟩ := fixed_step T S hn hf ((f ^ (j : ℤ)) x)
      (by
        rw [← hfdef]
        intro h
        exact hx1 (by simpa using back j 1 (by simpa using h)))
      (fun h => hx2 (back _ _ h))
    refine ⟨i', hi', ?_⟩
    rw [flip_zpow, ← hfdef, zpow_apply_zpow] at h
    have h2 := congrArg (f ^ (j : ℤ)) h
    rw [zpow_apply_zpow, zpow_apply_zpow, add_neg_cancel,
      zpow_zero, Equiv.Perm.one_apply] at h2
    rw [h2]
    congr 2
    have : (i : ℤ) + 1 = 2 * j := by exact_mod_cast hj
    linarith

end CT

/-! ## The upper bound -/

/-- **Iskra's theorem.** If the product of two class transpositions has finite order, the order
divides 840. -/
theorem orderOf_dvd_840 {σ τ : Equiv.Perm ℤ} (hσ : IsClassTransposition σ)
    (hτ : IsClassTransposition τ) (hfin : IsOfFinOrder (σ * τ)) : orderOf (σ * τ) ∣ 840 := by
  obtain ⟨S, rfl⟩ := hσ.exists_CT
  obtain ⟨T, rfl⟩ := hτ.exists_CT
  obtain ⟨n, hn, hf⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  apply orderOf_dvd_of_pow_eq_one
  ext x
  obtain ⟨d, h1, h8, hd⟩ := T.short_cycle S hn hf x
  have hdvd : d ∣ 840 := by interval_cases d <;> decide
  obtain ⟨e, he⟩ := hdvd
  rw [he, pow_mul]
  have : ∀ k : ℕ, (((S.τ * T.τ) ^ d) ^ k) x = x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Equiv.Perm.mul_apply, hd, ih]
  rw [this e, Equiv.Perm.one_apply]

/-- The set of the integers that occur as orders of products of two class transpositions. -/
def orders : Set ℕ :=
  {n | 0 < n ∧ ∃ σ τ : Equiv.Perm ℤ, IsClassTransposition σ ∧ IsClassTransposition τ ∧
    orderOf (σ * τ) = n}

/-- **Kourovka 18.48: yes.** Only finitely many integers occur as orders of products of two class
transpositions. -/
theorem kourovka_18_48 : orders.Finite := by
  apply (Nat.divisors 840).finite_toSet.subset
  rintro n ⟨hn, σ, τ, hσ, hτ, rfl⟩
  simpa using orderOf_dvd_840 hσ hτ (orderOf_pos_iff.mp hn)

/-! ## Class transpositions exist and are determined by their classes -/

/-- The map that interchanges `r₁ + k m₁` and `r₂ + k m₂` and fixes everything else. -/
def ctFun (r₁ m₁ r₂ m₂ x : ℤ) : ℤ :=
  if (x - r₁) % m₁ = 0 then r₂ + (x - r₁) / m₁ * m₂
  else if (x - r₂) % m₂ = 0 then r₁ + (x - r₂) / m₂ * m₁
  else x

section ctFun

variable {r₁ m₁ r₂ m₂ : ℤ}

theorem ctFun_left (h₁ : 0 < m₁) (k : ℤ) :
    ctFun r₁ m₁ r₂ m₂ (r₁ + k * m₁) = r₂ + k * m₂ := by
  have h : r₁ + k * m₁ - r₁ = k * m₁ := by ring
  rw [ctFun, h, ite_eq_left (Int.mul_emod_left _ _), Int.mul_ediv_cancel _ h₁.ne']

theorem ctFun_right (h₂ : 0 < m₂) (hd : cls r₁ m₁ ∩ cls r₂ m₂ = ∅) (k : ℤ) :
    ctFun r₁ m₁ r₂ m₂ (r₂ + k * m₂) = r₁ + k * m₁ := by
  have h : r₂ + k * m₂ - r₂ = k * m₂ := by ring
  have hn : ¬ (r₂ + k * m₂ - r₁) % m₁ = 0 := by
    intro h0
    obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero h0
    have : r₂ + k * m₂ ∈ cls r₁ m₁ ∩ cls r₂ m₂ := ⟨⟨c, by linear_combination hc⟩, ⟨k, rfl⟩⟩
    rw [hd] at this
    exact this
  rw [ctFun, ite_eq_right hn, h, ite_eq_left (Int.mul_emod_left _ _), Int.mul_ediv_cancel _ h₂.ne']

theorem ctFun_fix {x : ℤ} (h1 : x ∉ cls r₁ m₁) (h2 : x ∉ cls r₂ m₂) :
    ctFun r₁ m₁ r₂ m₂ x = x := by
  have n1 : ¬ (x - r₁) % m₁ = 0 := by
    intro h0
    obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero h0
    exact h1 ⟨c, by linear_combination hc⟩
  have n2 : ¬ (x - r₂) % m₂ = 0 := by
    intro h0
    obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero h0
    exact h2 ⟨c, by linear_combination hc⟩
  rw [ctFun, ite_eq_right n1, ite_eq_right n2]

theorem ctFun_invol (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hd : cls r₁ m₁ ∩ cls r₂ m₂ = ∅) :
    Function.Involutive (ctFun r₁ m₁ r₂ m₂) := by
  intro x
  by_cases c1 : x ∈ cls r₁ m₁
  · obtain ⟨k, rfl⟩ := c1
    rw [ctFun_left h₁, ctFun_right h₂ hd]
  by_cases c2 : x ∈ cls r₂ m₂
  · obtain ⟨k, rfl⟩ := c2
    rw [ctFun_right h₂ hd, ctFun_left h₁]
  rw [ctFun_fix c1 c2, ctFun_fix c1 c2]

theorem isCT_ctFun (h₁ : 0 ≤ r₁ ∧ r₁ < m₁) (h₂ : 0 ≤ r₂ ∧ r₂ < m₂)
    (hd : cls r₁ m₁ ∩ cls r₂ m₂ = ∅) :
    IsCT (ctFun_invol (h₁.1.trans_lt h₁.2) (h₂.1.trans_lt h₂.2) hd).toPerm r₁ m₁ r₂ m₂ where
  range₁ := h₁
  range₂ := h₂
  disj := hd
  map₁ := ctFun_left (h₁.1.trans_lt h₁.2)
  map₂ := ctFun_right (h₂.1.trans_lt h₂.2) hd
  fix := fun _ => ctFun_fix

/-- For disjoint classes `r₁(m₁)`, `r₂(m₂)` there is exactly one class transposition. -/
theorem existsUnique_isCT (h₁ : 0 ≤ r₁ ∧ r₁ < m₁) (h₂ : 0 ≤ r₂ ∧ r₂ < m₂)
    (hd : cls r₁ m₁ ∩ cls r₂ m₂ = ∅) : ∃! τ : Equiv.Perm ℤ, IsCT τ r₁ m₁ r₂ m₂ := by
  refine ⟨_, isCT_ctFun h₁ h₂ hd, fun τ hτ => ?_⟩
  have h := isCT_ctFun h₁ h₂ hd
  ext x
  by_cases c1 : x ∈ cls r₁ m₁
  · obtain ⟨k, rfl⟩ := c1
    rw [hτ.map₁, h.map₁]
  by_cases c2 : x ∈ cls r₂ m₂
  · obtain ⟨k, rfl⟩ := c2
    rw [hτ.map₂, h.map₂]
  rw [hτ.fix x c1 c2, h.fix x c1 c2]

/-! ## A checker for the example

`stepC` moves a whole residue class `s + n ℤ`. If the class is neither inside nor outside the two
classes of the transposition, it returns a number of parts to split it into. -/

/-- One step for the class `c.1 + c.2 ℤ`: the image class, or a number of parts to split into. -/
def stepC (r₁ m₁ r₂ m₂ : ℤ) (c : ℤ × ℤ) : ℕ ⊕ (ℤ × ℤ) :=
  if (c.1 - r₁) % (Int.gcd c.2 m₁ : ℤ) = 0 then
    if c.2 % m₁ = 0 then .inr (r₂ + (c.1 - r₁) / m₁ * m₂, c.2 / m₁ * m₂)
    else .inl (m₁.natAbs / Int.gcd c.2 m₁)
  else if (c.1 - r₂) % (Int.gcd c.2 m₂ : ℤ) = 0 then
    if c.2 % m₂ = 0 then .inr (r₁ + (c.1 - r₂) / m₂ * m₁, c.2 / m₂ * m₁)
    else .inl (m₂.natAbs / Int.gcd c.2 m₂)
  else .inr c

theorem not_mem_of_gcd {s n r m : ℤ} (h : ¬ (s - r) % (Int.gcd n m : ℤ) = 0) (k : ℤ) :
    ¬ (s + n * k - r) % m = 0 := by
  intro h0
  apply h
  apply Int.emod_eq_zero_of_dvd
  have h1 : (Int.gcd n m : ℤ) ∣ s + n * k - r :=
    (Int.gcd_dvd_right n m).trans (Int.dvd_of_emod_eq_zero h0)
  have h2 : (Int.gcd n m : ℤ) ∣ n * k := (Int.gcd_dvd_left n m).mul_right k
  have h3 := dvd_sub h1 h2
  convert h3 using 1
  ring

theorem mem_of_gcd {s n r m : ℤ} (hm : m ≠ 0) (h : (s - r) % (Int.gcd n m : ℤ) = 0)
    (hn : n % m = 0) (k : ℤ) :
    (s + n * k - r) % m = 0 ∧ (s + n * k - r) / m = (s - r) / m + n / m * k := by
  obtain ⟨c, rfl⟩ := Int.dvd_of_emod_eq_zero hn
  have hd : m ∣ s - r := by
    have h1 := Int.dvd_of_emod_eq_zero h
    exact (Int.dvd_coe_gcd ⟨c, rfl⟩ dvd_rfl).trans h1
  obtain ⟨d, hd⟩ := hd
  have h2 : m * d + m * c * k = m * (d + c * k) := by ring
  have h3 : s + m * c * k - r = m * (d + c * k) := by linear_combination hd
  rw [h3, hd, Int.mul_ediv_cancel_left _ hm, Int.mul_ediv_cancel_left _ hm,
    Int.mul_ediv_cancel_left _ hm]
  exact ⟨Int.mul_emod_right _ _, rfl⟩

theorem stepC_sound (h₁ : m₁ ≠ 0) (h₂ : m₂ ≠ 0) {c c' : ℤ × ℤ}
    (h : stepC r₁ m₁ r₂ m₂ c = .inr c') (k : ℤ) :
    ctFun r₁ m₁ r₂ m₂ (c.1 + c.2 * k) = c'.1 + c'.2 * k := by
  unfold stepC at h
  split_ifs at h with a1 a2 a3 a4
  · obtain ⟨h3, h4⟩ := mem_of_gcd h₁ a1 a2 k
    rw [ctFun, ite_eq_left h3, h4]
    cases h
    ring
  · obtain ⟨h3, h4⟩ := mem_of_gcd h₂ a3 a4 k
    rw [ctFun, ite_eq_right (not_mem_of_gcd a1 k), ite_eq_left h3, h4]
    cases h
    ring
  · rw [ctFun, ite_eq_right (not_mem_of_gcd a1 k), ite_eq_right (not_mem_of_gcd a3 k)]
    cases h
    rfl

end ctFun

/-- `τ_{0(40),18(28)}` as a function. -/
def fa : ℤ → ℤ := ctFun 0 40 18 28
/-- `τ_{4(42),5(15)}` as a function. -/
def fb : ℤ → ℤ := ctFun 4 42 5 15
/-- The product, `fb` first. -/
def fab (x : ℤ) : ℤ := fa (fb x)

/-- One step of the product on a residue class. -/
def stepAB (c : ℤ × ℤ) : ℕ ⊕ (ℤ × ℤ) :=
  match stepC 4 42 5 15 c with
  | .inl p => .inl p
  | .inr c' => stepC 0 40 18 28 c'

theorem stepAB_sound {c c' : ℤ × ℤ} (h : stepAB c = .inr c') (k : ℤ) :
    fab (c.1 + c.2 * k) = c'.1 + c'.2 * k := by
  unfold stepAB at h
  split at h
  · cases h
  · rename_i c1 h1
    rw [fab, fb, stepC_sound (by decide) (by decide) h1, fa,
      stepC_sound (by decide) (by decide) h]

/-- Follow the class `c` for at most `fuel` steps. `.inl p`: split into `p` parts. `.inr true`: the
class returned to `c0` after `d` steps with `d ∣ 840` (`done` steps are behind). -/
def follow (c0 : ℤ × ℤ) : (fuel done : ℕ) → (c : ℤ × ℤ) → ℕ ⊕ Bool
  | 0, _, _ => .inr false
  | fuel + 1, done, c =>
    match stepAB c with
    | .inl p => .inl p
    | .inr c' =>
      if c' = c0 ∧ 840 % (done + 1) = 0 then .inr true else follow c0 fuel (done + 1) c'

theorem follow_sound {c0 : ℤ × ℤ} : ∀ (fuel done : ℕ) (c : ℤ × ℤ),
    (∀ k, fab^[done] (c0.1 + c0.2 * k) = c.1 + c.2 * k) → follow c0 fuel done c = .inr true →
    ∀ k, fab^[840] (c0.1 + c0.2 * k) = c0.1 + c0.2 * k
  | 0, _, _, _, h => by simp [follow] at h
  | fuel + 1, done, c, hc, h => by
    unfold follow at h
    split at h
    · cases h
    · rename_i c' hc'
      have hc1 : ∀ k, fab^[done + 1] (c0.1 + c0.2 * k) = c'.1 + c'.2 * k := by
        intro k
        rw [Function.iterate_succ_apply', hc, stepAB_sound hc']
      split_ifs at h with hd
      · intro k
        obtain ⟨e, he⟩ := Nat.dvd_of_mod_eq_zero hd.2
        rw [he, Function.iterate_mul]
        have hf : Function.IsFixedPt fab^[done + 1] (c0.1 + c0.2 * k) := by
          rw [Function.IsFixedPt, hc1, hd.1]
        exact hf.iterate e
      · exact follow_sound fuel (done + 1) c' hc1 h

/-- Split the class `c` until every part returns. -/
def chk : (depth : ℕ) → (c : ℤ × ℤ) → Bool
  | 0, _ => false
  | depth + 1, c =>
    match follow c 8 0 c with
    | .inr b => b
    | .inl p => decide (0 < p) && (List.range p).all fun i => chk depth (c.1 + c.2 * i, c.2 * p)

theorem chk_sound : ∀ (depth : ℕ) (c : ℤ × ℤ), chk depth c = true →
    ∀ k, fab^[840] (c.1 + c.2 * k) = c.1 + c.2 * k
  | 0, _, h => by simp [chk] at h
  | depth + 1, c, h => by
    unfold chk at h
    split at h
    · rename_i b hb
      subst h
      exact follow_sound 8 0 c (fun k => rfl) hb
    · rename_i p hp
      rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨hp0, hall⟩ := h
      have hp1 : (0 : ℤ) < p := by exact_mod_cast hp0
      intro k
      have hi0 := Int.emod_nonneg k hp1.ne'
      have hi1 := Int.emod_lt_of_pos k hp1
      have h1 := chk_sound depth _ (hall (k % p).toNat (by rw [List.mem_range]; omega)) (k / p)
      have h2 : ((k % p).toNat : ℤ) = k % p := Int.toNat_of_nonneg hi0
      have h3 : c.1 + c.2 * ((k % p).toNat : ℤ) + c.2 * p * (k / p) = c.1 + c.2 * k := by
        rw [h2]
        linear_combination c.2 * Int.emod_add_mul_ediv k p
      simp only [h3] at h1
      exact h1

/-- The computation: the whole of `ℤ` splits into classes that return after 1 to 8 steps. -/
theorem chk_example : chk 12 (0, 1) = true := by decide +kernel

theorem fab_iterate (x : ℤ) : fab^[840] x = x := by
  have h : fab^[840] (0 + 1 * x) = 0 + 1 * x := chk_sound 12 (0, 1) chk_example x
  rwa [show (0 : ℤ) + 1 * x = x by ring] at h

/-! ## The order 840 occurs -/

theorem disj_a : cls 0 40 ∩ cls 18 28 = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨k, h⟩, ⟨l, h'⟩⟩
  omega

theorem disj_b : cls 4 42 ∩ cls 5 15 = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨k, h⟩, ⟨l, h'⟩⟩
  omega

/-- `τ_{0(40),18(28)}`. -/
def a : Equiv.Perm ℤ := (ctFun_invol (by norm_num) (by norm_num) disj_a).toPerm
/-- `τ_{4(42),5(15)}`. -/
def b : Equiv.Perm ℤ := (ctFun_invol (by norm_num) (by norm_num) disj_b).toPerm

theorem isCT_a : IsCT a 0 40 18 28 := isCT_ctFun (by norm_num) (by norm_num) disj_a

theorem isCT_b : IsCT b 4 42 5 15 := isCT_ctFun (by norm_num) (by norm_num) disj_b

theorem ab_pow (n : ℕ) (x : ℤ) : ((a * b) ^ n) x = fab^[n] x := by
  rw [← Equiv.Perm.iterate_eq_pow]
  rfl

/-- Iskra's Example 7.2: the order of `τ_{0(40),18(28)} * τ_{4(42),5(15)}` is 840. -/
theorem orderOf_example : orderOf (a * b) = 840 := by
  refine orderOf_eq_of_pow_and_pow_div_prime ?_ ?_
  · ext x
    rw [ab_pow, fab_iterate, Equiv.Perm.one_apply]
  · intro p hp hdvd
    have hp' : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
      have h1 : (840 : ℕ) = 2 ^ 3 * 3 * 5 * 7 := by norm_num
      rw [h1, hp.dvd_mul, hp.dvd_mul, hp.dvd_mul] at hdvd
      rcases hdvd with ((h | h) | h) | h
      · exact .inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
      · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h))
      · exact .inr (.inr (.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp h)))
      · exact .inr (.inr (.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h)))
    -- `x` lies on a cycle of length `d`, and `d` does not divide `n`
    have moved {n : ℕ} (d : ℕ) (x : ℤ) (hx : fab^[d] x = x) (h : fab^[n % d] x ≠ x) :
        (a * b) ^ n ≠ 1 := by
      intro h1
      apply h
      rw [Function.IsPeriodicPt.iterate_mod_apply (f := fab) (n := d) (x := x) hx, ← ab_pow, h1,
        Equiv.Perm.one_apply]
    rcases hp' with rfl | rfl | rfl | rfl
    · exact moved 8 2510 (by decide +kernel) (by decide +kernel)
    · exact moved 3 20 (by decide +kernel) (by decide +kernel)
    · exact moved 5 158 (by decide +kernel) (by decide +kernel)
    · exact moved 7 410 (by decide +kernel) (by decide +kernel)

/-- The order 840 occurs, so the bound of `orderOf_dvd_840` is sharp. -/
theorem order_840_occurs : 840 ∈ orders :=
  ⟨by norm_num, a, b, ⟨_, _, _, _, isCT_a⟩, ⟨_, _, _, _, isCT_b⟩, orderOf_example⟩

/-- The largest integer that occurs as the order of a product of two class transpositions is
840. -/
theorem kourovka_18_48_max : IsGreatest orders 840 := by
  refine ⟨order_840_occurs, ?_⟩
  rintro n ⟨hn, σ, τ, hσ, hτ, rfl⟩
  exact Nat.le_of_dvd (by norm_num) (orderOf_dvd_840 hσ hτ (orderOf_pos_iff.mp hn))

end Kourovka1848
