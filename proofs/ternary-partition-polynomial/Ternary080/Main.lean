module

public import Mathlib

@[expose] public section

/-!
# Ternary partition polynomial at minus one (TheoremDB P11100)

For `n ≥ 0` let `T(n)` be the set of partitions of `n` whose parts are powers of `3`, let
`h_λ(x) = ∏_{k ≥ 0} (1 + x^(3^k)) ^ (⌊n/3^k⌋ - m_λ(3^k))` for `λ ∈ T(n)`, let `G(n, x)` be the monic
greatest common divisor of the `h_λ`, `num(n, x) = G(n, x)⁻¹ ∑_λ h_λ(x)` and `s(n) = num(n, -1)`.

We prove `s(n) = 3 ^ v₃(n!)` for every `n`, and so
`s(3n) = s(3n+1) = s(3n+2) = 3 ^ v₃((3n)!)`.

The result was conjectured by C. Ballantine, G. Beck, B. Feigon and K. Maurischat
(arXiv:2605.10512) and proved by E. Chen, K. Ono and J. Zhang (arXiv:2605.21718, Theorem 4).
The proof below follows the same route: factor everything into the cyclotomic polynomials
`Φ_{2·3^a}`, read off the gcd, and put `x = -1`, where only the partition `1 + ... + 1` survives.
-/

open Polynomial Finset

namespace Ternary080

/-! ## Definitions, as in the statement -/

/-- `λ` is a ternary partition: every part is a power of `3` (with `3^0 = 1` allowed). -/
def IsTernary {n : ℕ} (p : n.Partition) : Prop := ∀ i ∈ p.parts, ∃ k : ℕ, i = 3 ^ k

open Classical in
/-- The finite set `T(n)`. -/
noncomputable def ternary (n : ℕ) : Finset n.Partition := univ.filter IsTernary

/-- `h_λ(x) = ∏_{k ≥ 0} (1 + x^(3^k)) ^ (⌊n/3^k⌋ - m_λ(3^k))`, a product over all `k : ℕ`. -/
noncomputable def h (R : Type*) [CommRing R] {n : ℕ} (p : n.Partition) : R[X] :=
  ∏ᶠ k : ℕ, (1 + X ^ 3 ^ k) ^ (n / 3 ^ k - p.parts.count (3 ^ k))

/-- `G` is the monic greatest common divisor of the polynomials `h_λ`, `λ ∈ T(n)`. -/
structure IsMonicGcd {R : Type*} [CommRing R] (n : ℕ) (G : R[X]) : Prop where
  monic : G.Monic
  dvd : ∀ p ∈ ternary n, G ∣ h R p
  greatest : ∀ D : R[X], (∀ p ∈ ternary n, D ∣ h R p) → D ∣ G

/-! ## Counting parts -/

lemma mem_ternary {n : ℕ} {p : n.Partition} : p ∈ ternary n ↔ IsTernary p := by
  simp [ternary]

lemma pow3_inj : Function.Injective fun k : ℕ => 3 ^ k := Nat.pow_right_injective (by norm_num)

lemma sum_count_mul_le {n : ℕ} (p : n.Partition) (S : Finset ℕ) :
    ∑ k ∈ S, p.parts.count (3 ^ k) * 3 ^ k ≤ n := by
  classical
  have h1 : ∑ k ∈ S, p.parts.count (3 ^ k) * 3 ^ k
      = ∑ i ∈ S.image (fun k => 3 ^ k), p.parts.count i * i := by
    rw [sum_image fun a _ b _ hab => pow3_inj hab]
  have h2 : ∑ i ∈ p.parts.toFinset, p.parts.count i * i = n := by
    conv_rhs => rw [← p.parts_sum, sum_multiset_count]
    simp
  rw [h1]
  conv_rhs => rw [← h2]
  refine sum_le_sum_of_ne_zero fun i _ hi => ?_
  rw [Multiset.mem_toFinset, ← Multiset.count_ne_zero]
  exact left_ne_zero_of_mul hi

/-- Number of parts `3^k` with `a ≤ k ≤ n`. -/
def big {n : ℕ} (p : n.Partition) (a : ℕ) : ℕ := ∑ k ∈ Ico a (n + 1), p.parts.count (3 ^ k)

lemma big_le {n : ℕ} (p : n.Partition) (a : ℕ) : big p a ≤ n / 3 ^ a := by
  rw [Nat.le_div_iff_mul_le (by positivity), big, sum_mul]
  refine le_trans (sum_le_sum fun k hk => ?_) (sum_count_mul_le p (Ico a (n + 1)))
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (mem_Ico.1 hk).1)

lemma count_le {n : ℕ} (p : n.Partition) (k : ℕ) : p.parts.count (3 ^ k) ≤ n / 3 ^ k := by
  rw [Nat.le_div_iff_mul_le (by positivity)]
  simpa using sum_count_mul_le p {k}

/-- `⌊n/3^a⌋` parts `3^a`, and the rest of `n` in ones. -/
def mostly (n a : ℕ) : n.Partition where
  parts := Multiset.replicate (n / 3 ^ a) (3 ^ a) + Multiset.replicate (n % 3 ^ a) 1
  parts_pos := by
    intro i hi
    rcases Multiset.mem_add.1 hi with hi | hi <;> rw [Multiset.eq_of_mem_replicate hi]
    · positivity
    · norm_num
  parts_sum := by simp [Nat.div_add_mod']

lemma mostly_mem (n a : ℕ) : mostly n a ∈ ternary n := by
  rw [mem_ternary]
  intro i hi
  rcases Multiset.mem_add.1 hi with hi | hi <;> rw [Multiset.eq_of_mem_replicate hi]
  · exact ⟨a, rfl⟩
  · exact ⟨0, rfl⟩

lemma big_mostly {n a : ℕ} (ha : a ≤ n) : big (mostly n a) a = n / 3 ^ a := by
  refine le_antisymm (big_le _ _) ?_
  refine le_trans ?_ (single_le_sum (f := fun k => (mostly n a).parts.count (3 ^ k))
    (fun _ _ => Nat.zero_le _) (mem_Ico.2 ⟨le_refl a, Nat.lt_succ_of_le ha⟩))
  simp [mostly, Multiset.count_replicate_self]

/-- The partition `1 + 1 + ... + 1`. -/
def ones (n : ℕ) : n.Partition where
  parts := Multiset.replicate n 1
  parts_pos := by
    intro i hi
    rw [Multiset.eq_of_mem_replicate hi]; norm_num
  parts_sum := by simp

lemma ones_mem (n : ℕ) : ones n ∈ ternary n := by
  rw [mem_ternary]
  intro i hi
  exact ⟨0, Multiset.eq_of_mem_replicate hi⟩

lemma big_ones_zero (n : ℕ) : big (ones n) 0 = n := by
  refine le_antisymm (by simpa using big_le (ones n) 0) ?_
  refine le_trans ?_ (single_le_sum (f := fun k => (ones n).parts.count (3 ^ k))
    (fun _ _ => Nat.zero_le _) (mem_Ico.2 ⟨le_refl 0, Nat.succ_pos n⟩))
  simp [ones]

lemma big_ones_pos (n : ℕ) {a : ℕ} (ha : 1 ≤ a) : big (ones n) a = 0 := by
  refine sum_eq_zero fun k hk => ?_
  have hk1 : k ≠ 0 := by have := (mem_Ico.1 hk).1; omega
  have : (1 : ℕ) ≠ 3 ^ k := (Nat.one_lt_pow hk1 (by norm_num)).ne
  simp [ones, Multiset.count_replicate, this]

/-- A partition with `n` parts that are powers of `3` is `1 + ... + 1`. -/
lemma eq_ones {n : ℕ} {p : n.Partition} (hp : n ≤ big p 0) : p = ones n := by
  have hsplit : ∀ f : ℕ → ℕ, ∑ k ∈ Ico 0 (n + 1), f k = f 0 + ∑ k ∈ Ico 1 (n + 1), f k :=
    fun f => sum_eq_sum_Ico_succ_bot (Nat.succ_pos n) f
  have h1 := sum_count_mul_le p (Ico 0 (n + 1))
  rw [hsplit] at h1
  rw [big, hsplit] at hp
  have h2 : 3 * ∑ k ∈ Ico 1 (n + 1), p.parts.count (3 ^ k)
      ≤ ∑ k ∈ Ico 1 (n + 1), p.parts.count (3 ^ k) * 3 ^ k := by
    rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by have := (mem_Ico.1 hk).1; omega) 3)
  simp only [pow_zero, mul_one] at h1 hp
  have hc : n ≤ p.parts.count 1 := by omega
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.1 (Multiset.le_count_iff_replicate_le.1 hc)
  have hs := p.parts_sum
  rw [ht, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
  have ht0 : t = 0 := by
    refine Multiset.eq_zero_of_forall_notMem fun i hi => ?_
    have hpos : 0 < i := p.parts_pos (by rw [ht]; exact Multiset.mem_add.2 (Or.inr hi))
    have := Multiset.le_sum_of_mem hi
    omega
  ext1
  rw [ht, ht0, add_zero, ones]

/-! ## Cyclotomic factors -/

section ring
variable (R : Type*) [CommRing R]

/-- `Φ_{2·3^a}`. -/
noncomputable def Phi (a : ℕ) : R[X] := cyclotomic (2 * 3 ^ a) R

lemma Phi_zero : Phi R 0 = 1 + X := by simp [Phi, add_comm]

lemma expand_Phi_zero : expand R 3 (Phi R 0) = Phi R 1 * Phi R 0 := by
  have := cyclotomic_expand_eq_cyclotomic_mul (p := 3) (n := 2) Nat.prime_three (by norm_num) R
  simpa [Phi] using this

lemma expand_Phi_succ (a : ℕ) : expand R 3 (Phi R (a + 1)) = Phi R (a + 2) := by
  have := cyclotomic_expand_eq_cyclotomic (p := 3) (n := 2 * 3 ^ (a + 1)) Nat.prime_three
    (Dvd.dvd.mul_left (dvd_pow_self 3 (Nat.succ_ne_zero a)) 2) R
  rw [Phi, this, Phi, pow_succ 3 (a + 1), mul_assoc]

/-- `1 + x^(3^k) = ∏_{a ≤ k} Φ_{2·3^a}`. -/
lemma one_add_pow (k : ℕ) : (1 + X ^ 3 ^ k : R[X]) = ∏ a ∈ range (k + 1), Phi R a := by
  induction k with
  | zero => simp [Phi_zero]
  | succ k ih =>
    have h1 : (1 + X ^ 3 ^ (k + 1) : R[X]) = expand R 3 (1 + X ^ 3 ^ k) := by
      simp only [map_add, map_one, map_pow, expand_X]
      rw [← pow_mul, pow_succ, mul_comm]
    rw [h1, ih, map_prod, prod_range_succ', expand_Phi_zero, prod_range_succ', prod_range_succ']
    simp only [expand_Phi_succ, zero_add, mul_assoc]

lemma Phi_monic (a : ℕ) : (Phi R a).Monic := cyclotomic.monic _ R

lemma Phi_eval_zero : (Phi R 0).eval (-1) = 0 := by simp [Phi_zero]

/-- `Φ_{2·3^a}(-1) = 3` for `a ≥ 1`. -/
lemma Phi_eval_succ (a : ℕ) : (Phi R (a + 1)).eval (-1) = 3 := by
  induction a with
  | zero => simp [Phi, cyclotomic_six]; norm_num
  | succ a ih =>
    rw [← expand_Phi_succ, expand_eval, show ((-1 : R) ^ 3) = -1 by ring, ih]

/-! ## The polynomials `h_λ` and the gcd -/

lemma h_eq_range {n : ℕ} (p : n.Partition) : h R p
    = ∏ k ∈ range (n + 1), (1 + X ^ 3 ^ k : R[X]) ^ (n / 3 ^ k - p.parts.count (3 ^ k)) := by
  refine finprod_eq_prod_of_mulSupport_subset _ fun k hk => ?_
  by_contra hkn
  have hn : n < k := by simpa using hkn
  refine hk ?_
  have : n / 3 ^ k = 0 := Nat.div_eq_of_lt (hn.trans (Nat.lt_pow_self (by norm_num)))
  simp [this]

/-- The exponent of `Φ_{2·3^a}` in the gcd: `∑_{k > a} ⌊n/3^k⌋`. -/
def e (n a : ℕ) : ℕ := ∑ k ∈ Ico (a + 1) (n + 1), n / 3 ^ k

lemma exponent {n : ℕ} (p : n.Partition) {a : ℕ} (ha : a ≤ n) :
    ∑ k ∈ Ico a (n + 1), (n / 3 ^ k - p.parts.count (3 ^ k)) = e n a + (n / 3 ^ a - big p a) := by
  rw [sum_tsub_distrib _ fun k _ => count_le p k, sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le ha)]
  have := big_le p a
  change n / 3 ^ a + e n a - big p a = _
  omega

/-- `h_λ = ∏_a Φ_{2·3^a} ^ (e_a + (⌊n/3^a⌋ - #{parts ≥ 3^a}))`. -/
lemma h_eq {n : ℕ} (p : n.Partition) :
    h R p = ∏ a ∈ range (n + 1), Phi R a ^ (e n a + (n / 3 ^ a - big p a)) := by
  rw [h_eq_range]
  simp_rw [one_add_pow, ← prod_pow]
  rw [prod_comm' (t' := range (n + 1)) (s' := fun a => Ico a (n + 1))
    (by intro x y; simp only [mem_range, mem_Ico]; omega)]
  refine prod_congr rfl fun a ha => ?_
  rw [prod_pow_eq_pow_sum, exponent p (Nat.lt_succ_iff.1 (mem_range.1 ha))]

/-- The explicit gcd. -/
noncomputable def G0 (n : ℕ) : R[X] := ∏ a ∈ range (n + 1), Phi R a ^ e n a

/-- The reduced summand `h_λ / G`. -/
noncomputable def q {n : ℕ} (p : n.Partition) : R[X] :=
  ∏ a ∈ range (n + 1), Phi R a ^ (n / 3 ^ a - big p a)

lemma h_eq_mul {n : ℕ} (p : n.Partition) : h R p = G0 R n * q R p := by
  rw [h_eq, G0, q, ← prod_mul_distrib]
  simp_rw [pow_add]

lemma G0_monic (n : ℕ) : (G0 R n).Monic := monic_prod_of_monic _ _ fun a _ => (Phi_monic R a).pow _

/-! ## The value at `-1` -/

lemma q_eval_ones (n : ℕ) : (q R (ones n)).eval (-1) = 3 ^ padicValNat 3 n.factorial := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hlog : Nat.log 3 n < n + 1 := Nat.lt_succ_of_le (Nat.log_le_self 3 n)
  rw [q, eval_prod, Nat.padicValNat_def, multiplicity_factorial hlog, ← prod_pow_eq_pow_sum, range_eq_Ico,
    prod_eq_prod_Ico_succ_bot (Nat.succ_pos n), big_ones_zero]
  simp only [pow_zero, Nat.div_one, Nat.sub_self, eval_one, one_mul, zero_add]
  refine prod_congr rfl fun a ha => ?_
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by have := (mem_Ico.1 ha).1; omega⟩
  rw [big_ones_pos n (Nat.succ_pos b), eval_pow, Phi_eval_succ, Nat.sub_zero]

lemma q_eval_ne {n : ℕ} {p : n.Partition} (hp : p ≠ ones n) : (q R p).eval (-1) = 0 := by
  rw [q, eval_prod]
  refine prod_eq_zero (mem_range.2 (Nat.succ_pos n)) ?_
  have : n / 3 ^ 0 - big p 0 ≠ 0 := by
    have h1 : ¬ n ≤ big p 0 := fun hle => hp (eq_ones hle)
    simp only [pow_zero, Nat.div_one]; omega
  rw [eval_pow, Phi_eval_zero, zero_pow this]

lemma sum_q_eval (n : ℕ) :
    (∑ p ∈ ternary n, q R p).eval (-1) = 3 ^ padicValNat 3 n.factorial := by
  rw [eval_finsetSum, sum_eq_single (ones n) (fun p _ hp => q_eval_ne R hp)
    (fun hn => absurd (ones_mem n) hn), q_eval_ones]

end ring

/-! ## `G0` is the monic gcd -/

section ufd
variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [UniqueFactorizationMonoid R]

/-- In a unique factorization domain, divisibility can be tested on prime powers. -/
lemma dvd_of_prime_pow {α : Type*} [CommRing α] [IsDomain α] [UniqueFactorizationMonoid α]
    {D : α} (hD : D ≠ 0) :
    ∀ G : α, (∀ p : α, Prime p → ∀ i : ℕ, p ^ i ∣ D → p ^ i ∣ G) → D ∣ G := by
  induction D using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hD
  | h₂ x hx => exact fun G _ => hx.dvd
  | h₃ a p ha hp ih =>
    intro G hG
    obtain ⟨G', rfl⟩ : p ∣ G := by simpa using hG p hp 1 (by simp)
    refine mul_dvd_mul_left p (ih ha G' fun q hq i hi => ?_)
    by_cases hqp : q ∣ p
    · have h1 : q ^ (i + 1) ∣ p * G' := hG q hq (i + 1) (by
        rw [pow_succ, mul_comm]; exact mul_dvd_mul hqp hi)
      obtain ⟨u, hu⟩ := (hq.irreducible.associated_of_dvd hp.irreducible hqp)
      rw [← hu, pow_succ', mul_assoc] at h1
      exact (Units.dvd_mul_left).1 ((mul_dvd_mul_iff_left hq.ne_zero).1 h1)
    · exact hq.pow_dvd_of_dvd_mul_left i hqp (hG q hq i (hi.mul_left p))

omit [IsDomain R] [UniqueFactorizationMonoid R] in
lemma Phi_not_dvd (hirr : ∀ a, Irreducible (Phi R a)) {a b : ℕ} (hab : b ≠ a) :
    ¬ Phi R a ∣ Phi R b := by
  intro hd
  have h1 : Phi R a = Phi R b := eq_of_monic_of_associated (Phi_monic R a) (Phi_monic R b)
    ((hirr a).associated_of_dvd (hirr b) hd)
  have h2 : 2 * 3 ^ a = 2 * 3 ^ b := cyclotomic_injective (R := R) h1
  exact hab (pow3_inj (Nat.eq_of_mul_eq_mul_left (by norm_num) h2)).symm

lemma isMonicGcd_G0 (hirr : ∀ a, Irreducible (Phi R a)) (n : ℕ) : IsMonicGcd n (G0 R n) where
  monic := G0_monic R n
  dvd p _ := ⟨q R p, h_eq_mul R p⟩
  greatest D hD := by
    have hprime : ∀ a, Prime (Phi R a) := fun a => (hirr a).prime
    have hD0 : D ≠ 0 := by
      rintro rfl
      have := hD _ (ones_mem n)
      rw [zero_dvd_iff, h_eq] at this
      exact (monic_prod_of_monic _ _ fun a _ => (Phi_monic R a).pow _).ne_zero this
    refine dvd_of_prime_pow hD0 _ fun p hp i hi => ?_
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · simp
    -- `p` is one of the `Φ_{2·3^a}`, because `D` divides `h_{1+...+1}`
    have h1 : p ∣ ∏ a ∈ range (n + 1), Phi R a ^ (e n a + (n / 3 ^ a - big (ones n) a)) := by
      rw [← h_eq]
      exact (dvd_pow_self p hipos.ne').trans (hi.trans (hD _ (ones_mem n)))
    obtain ⟨a, ha, hpa⟩ := (Prime.dvd_finsetProd_iff hp _).1 h1
    have hass : Associated p (Phi R a) :=
      hp.irreducible.associated_of_dvd (hirr a) (hp.dvd_of_dvd_pow hpa)
    have han : a ≤ n := Nat.lt_succ_iff.1 (mem_range.1 ha)
    -- the partition with the most parts `3^a` bounds the exponent
    have h2 : Phi R a ^ i ∣ h R (mostly n a) :=
      (hass.symm.pow_pow.dvd).trans (hi.trans (hD _ (mostly_mem n a)))
    rw [h_eq, ← mul_prod_erase _ _ ha, big_mostly han, Nat.sub_self, add_zero] at h2
    have h3 : ¬ Phi R a ∣ ∏ b ∈ (range (n + 1)).erase a,
        Phi R b ^ (e n b + (n / 3 ^ b - big (mostly n a) b)) := by
      intro hd
      obtain ⟨b, hb, hab⟩ := (Prime.dvd_finsetProd_iff (hprime a) _).1 hd
      exact Phi_not_dvd hirr (ne_of_mem_erase hb) ((hprime a).dvd_of_dvd_pow hab)
    have h4 : Phi R a ^ i ∣ Phi R a ^ e n a := (hprime a).pow_dvd_of_dvd_mul_right i h3 h2
    exact (hass.pow_pow.dvd).trans (h4.trans (dvd_prod_of_mem _ ha))

omit [CharZero R] [UniqueFactorizationMonoid R] in
lemma IsMonicGcd.unique {n : ℕ} {G G' : R[X]} (hG : IsMonicGcd n G) (hG' : IsMonicGcd n G') :
    G = G' :=
  eq_of_monic_of_associated hG.monic hG'.monic
    (associated_of_dvd_dvd (hG'.greatest G hG.dvd) (hG.greatest G' hG'.dvd))

/-- For the monic gcd `G` and any `N` with `G * N = ∑ h_λ`, the value `N(-1)` is `3 ^ v₃(n!)`. -/
theorem value_general (hirr : ∀ a, Irreducible (Phi R a)) {n : ℕ} {G N : R[X]}
    (hG : IsMonicGcd n G) (hN : G * N = ∑ p ∈ ternary n, h R p) :
    N.eval (-1) = 3 ^ padicValNat 3 n.factorial := by
  obtain rfl := hG.unique (isMonicGcd_G0 hirr n)
  have h1 : G0 R n * N = G0 R n * ∑ p ∈ ternary n, q R p := by
    rw [hN, mul_sum]
    exact sum_congr rfl fun p _ => h_eq_mul R p
  rw [mul_left_cancel₀ (G0_monic R n).ne_zero h1, sum_q_eval]

end ufd

/-! ## Main results -/

lemma irr_int (a : ℕ) : Irreducible (Phi ℤ a) := cyclotomic.irreducible (by positivity)

lemma irr_rat (a : ℕ) : Irreducible (Phi ℚ a) := cyclotomic.irreducible_rat (by positivity)

/-- `v₃((3n)!) = v₃((3n+1)!) = v₃((3n+2)!)`. -/
lemma val_block (n : ℕ) :
    padicValNat 3 (3 * n + 1).factorial = padicValNat 3 (3 * n).factorial ∧
    padicValNat 3 (3 * n + 2).factorial = padicValNat 3 (3 * n).factorial := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have key : ∀ m r, r < 3 →
      padicValNat 3 (3 * m + r).factorial = padicValNat 3 (3 * m).factorial :=
    fun m r hr => by
      rw [Nat.padicValNat_def, Nat.padicValNat_def]; exact multiplicity_factorial_mul_add m hr
  exact ⟨key n 1 (by norm_num), key n 2 (by norm_num)⟩

/-- The monic gcd exists over `ℚ`, it is unique, and it divides the sum of the `h_λ`. -/
theorem existsUnique_gcd (n : ℕ) : ∃! G : ℚ[X], IsMonicGcd n G :=
  ⟨G0 ℚ n, isMonicGcd_G0 irr_rat n, fun _ hG => hG.unique (isMonicGcd_G0 irr_rat n)⟩

/-- `G(n, x)`: the monic greatest common divisor of the `h_λ`, `λ ∈ T(n)`. -/
noncomputable def G (n : ℕ) : ℚ[X] := (existsUnique_gcd n).choose

lemma G_spec (n : ℕ) : IsMonicGcd n (G n) := (existsUnique_gcd n).choose_spec.1

/-- `num(n, x) = G(n, x)⁻¹ ∑_{λ ∈ T(n)} h_λ(x)`. -/
noncomputable def num (n : ℕ) : ℚ[X] := (∑ p ∈ ternary n, h ℚ p) / G n

/-- The division in `num` is exact. -/
lemma G_mul_num (n : ℕ) : G n * num n = ∑ p ∈ ternary n, h ℚ p :=
  EuclideanDomain.mul_div_cancel' (G_spec n).monic.ne_zero (dvd_sum fun p hp => (G_spec n).dvd p hp)

/-- `s(n) = num(n, -1)`. -/
noncomputable def s (n : ℕ) : ℚ := (num n).eval (-1)

/-- `s(n) = 3 ^ v₃(n!)` for every `n`. -/
theorem s_eq (n : ℕ) : s n = 3 ^ padicValNat 3 n.factorial :=
  value_general irr_rat (G_spec n) (G_mul_num n)

/-- **TheoremDB P11100.** For every `n ≥ 0`, `s(3n) = s(3n+1) = s(3n+2) = 3 ^ v₃((3n)!)`. -/
theorem theoremDB_P11100 (n : ℕ) :
    s (3 * n) = s (3 * n + 1) ∧ s (3 * n + 1) = s (3 * n + 2) ∧
      s (3 * n + 2) = 3 ^ padicValNat 3 (3 * n).factorial := by
  rw [s_eq, s_eq, s_eq, (val_block n).1, (val_block n).2]
  exact ⟨rfl, rfl, rfl⟩

/-- The same over `ℤ[x]`, for any monic gcd `G` and any `N` with `G * N = ∑ h_λ`. -/
theorem value_int {n : ℕ} {G N : ℤ[X]} (hG : IsMonicGcd n G)
    (hN : G * N = ∑ p ∈ ternary n, h ℤ p) : N.eval (-1) = 3 ^ padicValNat 3 n.factorial :=
  value_general irr_int hG hN

end Ternary080
