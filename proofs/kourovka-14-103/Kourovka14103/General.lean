module

public import Kourovka14103.Defs

@[expose] public section

/-! # General lemmas on Frobenius subgroups -/

namespace Kourovka14103

open Subgroup

variable {G : Type*} [Group G]

theorem mem_sup_iff_mul {K C : Subgroup G} (h : ∀ c ∈ C, ∀ k ∈ K, c * k * c⁻¹ ∈ K) {x : G} :
    x ∈ K ⊔ C ↔ ∃ k ∈ K, ∃ c ∈ C, k * c = x := by
  constructor
  · intro hx
    rw [sup_eq_closure] at hx
    induction hx using closure_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact ⟨x, hx, 1, C.one_mem, by simp⟩
      · exact ⟨1, K.one_mem, x, hx, by simp⟩
    | one => exact ⟨1, K.one_mem, 1, C.one_mem, by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨k, hk, c, hc, rfl⟩ := hx
      obtain ⟨k', hk', c', hc', rfl⟩ := hy
      exact ⟨k * (c * k' * c⁻¹), K.mul_mem hk (h c hc k' hk'), c * c', C.mul_mem hc hc',
        by group⟩
    | inv x _ hx =>
      obtain ⟨k, hk, c, hc, rfl⟩ := hx
      refine ⟨c⁻¹ * k⁻¹ * c⁻¹⁻¹, h _ (C.inv_mem hc) _ (K.inv_mem hk), c⁻¹, C.inv_mem hc, by group⟩
  · rintro ⟨k, hk, c, hc, rfl⟩
    exact mul_mem (Subgroup.mem_sup_left hk) (Subgroup.mem_sup_right hc)

/-- A finite group `K` with a nontrivial group `C` of operators acting freely gives a Frobenius
group. -/
theorem isFrobenius_of_free {K C : Subgroup G} [Finite K] (hK : K ≠ ⊥) (hC : C ≠ ⊥)
    (hn : ∀ c ∈ C, ∀ k ∈ K, c * k * c⁻¹ ∈ K)
    (hf : ∀ c ∈ C, c ≠ 1 → ∀ k ∈ K, c * k = k * c → k = 1) :
    IsFrobenius (K ⊔ C) K C := by
  have hdisj : ∀ x, x ∈ K → x ∈ C → x = 1 := by
    intro x hxK hxC
    by_contra hx
    exact hx (hf x hxC hx x hxK rfl)
  have hnF : ∀ g ∈ K ⊔ C, ∀ k ∈ K, g * k * g⁻¹ ∈ K := by
    intro g hg k hk
    obtain ⟨k', hk', c, hc, rfl⟩ := (mem_sup_iff_mul hn).1 hg
    have : k' * c * k * (k' * c)⁻¹ = k' * (c * k * c⁻¹) * k'⁻¹ := by group
    rw [this]
    exact K.mul_mem (K.mul_mem hk' (hn c hc k hk)) (K.inv_mem hk')
  refine ⟨le_sup_right, hC, ?_, ?_, ?_, rfl⟩
  · intro h
    apply hK
    rw [eq_bot_iff]
    intro x hx
    exact mem_bot.2 (hdisj x hx (h ▸ Subgroup.mem_sup_left hx))
  · intro g hg hgC x hx hgx
    obtain ⟨k, hk, c, hc, rfl⟩ := (mem_sup_iff_mul hn).1 hg
    by_contra hx1
    set c' := c * x * c⁻¹ with hc'
    have hc'C : c' ∈ C := C.mul_mem (C.mul_mem hc hx) (C.inv_mem hc)
    have hc'1 : c' ≠ 1 := by
      intro h
      apply hx1
      have : x = c⁻¹ * c' * c := by rw [hc']; group
      rw [this, h]; group
    have e : k * c * x * (k * c)⁻¹ * c'⁻¹ = k * (c' * k⁻¹ * c'⁻¹) := by rw [hc']; group
    have h1 : k * (c' * k⁻¹ * c'⁻¹) = 1 := by
      apply hdisj
      · exact K.mul_mem hk (hn _ hc'C _ (K.inv_mem hk))
      · rw [← e]; exact C.mul_mem hgx (C.inv_mem hc'C)
    have h2 : k⁻¹ = 1 := by
      apply hf c' hc'C hc'1 _ (K.inv_mem hk)
      have : c' * k⁻¹ = k⁻¹ * (k * (c' * k⁻¹ * c'⁻¹)) * c' := by group
      rw [this, h1, mul_one]
    apply hgC
    rw [inv_eq_one.1 h2, one_mul]; exact hc
  · intro x
    constructor
    · intro hx
      refine ⟨Subgroup.mem_sup_left hx, ?_⟩
      by_cases h1 : x = 1
      · exact Or.inl h1
      · refine Or.inr fun g hg hgx => h1 ?_
        have := hdisj _ (hnF g hg x hx) hgx
        have e : x = g⁻¹ * (g * x * g⁻¹) * g := by group
        rw [e, this]; group
    · rintro ⟨hx, h⟩
      rcases h with rfl | h
      · exact K.one_mem
      obtain ⟨k, hk, c, hc, rfl⟩ := (mem_sup_iff_mul hn).1 hx
      by_cases hc1 : c = 1
      · rw [hc1, mul_one]; exact hk
      exfalso
      let φ : K → K := fun y => ⟨(y : G)⁻¹ * (c * y * c⁻¹),
        K.mul_mem (K.inv_mem y.2) (hn c hc y y.2)⟩
      have hinj : Function.Injective φ := by
        intro y z hyz
        have h0 : (y : G)⁻¹ * (c * y * c⁻¹) = (z : G)⁻¹ * (c * z * c⁻¹) := congrArg Subtype.val hyz
        have h1 : (z : G) * (y : G)⁻¹ = 1 := by
          apply hf c hc hc1 _ (K.mul_mem z.2 (K.inv_mem y.2))
          have e1 : c * ((z : G) * (y : G)⁻¹)
              = z * ((z : G)⁻¹ * (c * z * c⁻¹)) * c * (y : G)⁻¹ := by group
          rw [e1, ← h0]; group
        exact Subtype.ext (mul_inv_eq_one.1 h1).symm
      obtain ⟨y, hy⟩ := (Finite.injective_iff_surjective.1 hinj) ⟨k, hk⟩
      have hy' : (y : G)⁻¹ * (c * y * c⁻¹) = k := congrArg Subtype.val hy
      apply h y (Subgroup.mem_sup_left y.2)
      have : (y : G) * (k * c) * (y : G)⁻¹ = c := by rw [← hy']; group
      rw [this]; exact hc

namespace IsFrobenius

variable {F K C : Subgroup G}

theorem conj_mem (h : IsFrobenius F K C) {g x : G} (hg : g ∈ F) (hx : x ∈ K) :
    g * x * g⁻¹ ∈ K := by
  obtain ⟨hxF, hx'⟩ := (h.mem_kernel x).1 hx
  refine (h.mem_kernel _).2 ⟨F.mul_mem (F.mul_mem hg hxF) (F.inv_mem hg), ?_⟩
  rcases hx' with rfl | hx'
  · left; group
  · right
    intro g' hg' hc
    apply hx' (g' * g) (F.mul_mem hg' hg)
    have : g' * g * x * (g' * g)⁻¹ = g' * (g * x * g⁻¹) * g'⁻¹ := by group
    rw [this]; exact hc

theorem disjoint (h : IsFrobenius F K C) {x : G} (hx : x ∈ K) (hxC : x ∈ C) : x = 1 := by
  rcases ((h.mem_kernel x).1 hx).2 with h1 | h1
  · exact h1
  · exact absurd (by simpa using hxC) (h1 1 F.one_mem)

/-- An element of the kernel that commutes with a nontrivial element of the complement is `1`. -/
theorem eq_one_of_commute (h : IsFrobenius F K C) {x c : G} (hx : x ∈ K) (hc : c ∈ C)
    (hc1 : c ≠ 1) (hxc : x * c = c * x) : x = 1 := by
  by_contra hx1
  have hxC : x ∉ C := fun hxC => hx1 (h.disjoint hx hxC)
  refine hc1 (h.malnormal x ((h.mem_kernel x).1 hx).1 hxC c hc ?_)
  rw [hxc, mul_inv_cancel_right]; exact hc

/-- The kernel of a Frobenius group with cyclic complement `⟨a⟩` is killed by every homomorphism
to an abelian group. -/
theorem map_eq_one {A : Type*} [CommGroup A] (f : G →* A) {a : G}
    (h : IsFrobenius F K (zpowers a)) {x : G} (hx : x ∈ K) : f x = 1 := by
  have haF : a ∈ F := h.compl_le (mem_zpowers a)
  have ha1 : a ≠ 1 := fun h1 => h.compl_ne_bot (by rw [h1, zpowers_one_eq_bot])
  have hxF := ((h.mem_kernel x).1 hx).1
  have hxa : x * a ∉ K := by
    intro hk
    refine ha1 (h.disjoint ?_ (mem_zpowers a))
    have := K.mul_mem (K.inv_mem hx) hk
    simpa using this
  rw [h.mem_kernel] at hxa
  push Not at hxa
  obtain ⟨-, g, hg, hgc⟩ := hxa (F.mul_mem hxF haF)
  have hn : ∀ c ∈ zpowers a, ∀ k ∈ K, c * k * c⁻¹ ∈ K :=
    fun c hc k hk => h.conj_mem (h.compl_le hc) hk
  rw [← h.sup_eq] at hg
  obtain ⟨k, hk, c, hc, rfl⟩ := (mem_sup_iff_mul hn).1 hg
  obtain ⟨j, rfl⟩ := mem_zpowers_iff.1 hc
  have e : k * a ^ j * (x * a) * (k * a ^ j)⁻¹ * a⁻¹
      = k * (a ^ j * x * (a ^ j)⁻¹) * (a * k⁻¹ * a⁻¹) := by group
  have h1 : k * a ^ j * (x * a) * (k * a ^ j)⁻¹ * a⁻¹ = 1 := by
    refine h.disjoint ?_ (mul_mem hgc (inv_mem (mem_zpowers a)))
    rw [e]
    exact K.mul_mem (K.mul_mem hk (hn _ hc _ hx)) (hn _ (mem_zpowers a) _ (K.inv_mem hk))
  have h2 := congrArg f h1
  simp only [map_mul, map_inv, map_zpow, map_one] at h2
  have h3 : f k * f a ^ j * (f x * f a) * (f k * f a ^ j)⁻¹ * (f a)⁻¹ = f x := by
    rw [mul_comm (f k * f a ^ j) (f x * f a)]; group
  rw [← h3]; exact h2

end IsFrobenius

/-- If some homomorphism to an abelian group keeps the order of `a`, the subgroup generated by
the kernels meets `⟨a⟩` trivially.  So a counterexample needs `a` to die in the abelianization. -/
theorem closure_kernelUnion_inf_eq_bot {A : Type*} [CommGroup A] (f : G →* A) {a : G}
    (ha : orderOf (f a) = orderOf a) : closure (kernelUnion a) ⊓ zpowers a = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨hx, hxa⟩
  have hle : closure (kernelUnion a) ≤ f.ker := by
    rw [closure_le]
    rintro y ⟨F, K, h, hy⟩
    exact h.map_eq_one f hy
  obtain ⟨j, rfl⟩ := mem_zpowers_iff.1 hxa
  have h1 : f (a ^ j) = 1 := hle hx
  rw [map_zpow, ← orderOf_dvd_iff_zpow_eq_one, ha, orderOf_dvd_iff_zpow_eq_one] at h1
  exact mem_bot.2 h1

/-- The Russian version implies the English one: if the union of the kernels is a subgroup, then
the subgroup generated by it meets `⟨a⟩` trivially. -/
theorem inf_eq_bot_of_union_subgroup {a : G}
    (h : ∃ S : Subgroup G, (S : Set G) = kernelUnion a) :
    closure (kernelUnion a) ⊓ zpowers a = ⊥ := by
  obtain ⟨S, hS⟩ := h
  rw [← hS, closure_eq, eq_bot_iff]
  rintro x ⟨hx, hxa⟩
  have hx' : x ∈ kernelUnion a := hS ▸ hx
  obtain ⟨F, K, hF, hxK⟩ := hx'
  exact mem_bot.2 (hF.disjoint hxK hxa)

/-- The tool for the hypothesis of the problem: `a` and `b` have coprime orders `p`, `q`, both
normalise a finite subgroup `N`, they commute modulo `N` but do not commute, and the powers
`(ab)^n`, `pq ∤ n`, act freely on `N`.  Then `⟨a, b⟩` is a finite Frobenius group with complement
`⟨ab⟩` of order `pq`. -/
theorem frobenius_pair {N : Subgroup G} [Finite N] {a b : G} {p q : ℕ} (hpq : p.Coprime q)
    (hp : 1 < p) (hq : 1 < q) (hap : a ^ p = 1) (hbq : b ^ q = 1)
    (haN' : ∀ k ∈ N, a * k * a⁻¹ ∈ N) (hbN' : ∀ k ∈ N, b * k * b⁻¹ ∈ N)
    (hcomm : a⁻¹ * b⁻¹ * a * b ∈ N) (hne : a * b ≠ b * a)
    (hfree : ∀ n : ℤ, ¬ ((p * q : ℕ) : ℤ) ∣ n → ∀ k ∈ N,
      (a * b) ^ n * k = k * (a * b) ^ n → k = 1) :
    (closure {a, b} : Set G).Finite ∧
      ∃ K C : Subgroup G, IsFrobenius (closure {a, b}) K C ∧ Nat.card C = p * q := by
  classical
  have hiff : ∀ g : G, (∀ k ∈ N, g * k * g⁻¹ ∈ N) → ∀ k, k ∈ N ↔ g * k * g⁻¹ ∈ N := by
    intro g hg k
    refine ⟨hg k, fun hk => ?_⟩
    have hinj : Function.Injective (fun y : N => (⟨g * y * g⁻¹, hg y y.2⟩ : N)) := by
      intro y z hyz
      have h0 : g * (y : G) * g⁻¹ = g * z * g⁻¹ := congrArg Subtype.val hyz
      exact Subtype.ext (mul_left_cancel (mul_right_cancel h0))
    obtain ⟨y, hy⟩ := (Finite.injective_iff_surjective.1 hinj) ⟨_, hk⟩
    have h0 : g * (y : G) * g⁻¹ = g * k * g⁻¹ := congrArg Subtype.val hy
    rw [← mul_left_cancel (mul_right_cancel h0)]
    exact y.2
  have haN := hiff a haN'
  have hbN := hiff b hbN'
  -- the normaliser of `N` and the quotient
  let T : Subgroup G :=
    { carrier := {g | ∀ k, k ∈ N ↔ g * k * g⁻¹ ∈ N}
      one_mem' := by intro k; simp
      mul_mem' := by
        intro g h hg hh k
        rw [hh k, hg (h * k * h⁻¹)]
        have : g * (h * k * h⁻¹) * g⁻¹ = g * h * k * (g * h)⁻¹ := by group
        rw [this]
      inv_mem' := by
        intro g hg k
        rw [hg (g⁻¹ * k * g⁻¹⁻¹)]
        have : g * (g⁻¹ * k * g⁻¹⁻¹) * g⁻¹ = k := by group
        rw [this] }
  have hNT : N ≤ T := fun g hg k =>
    ⟨fun hk => N.mul_mem (N.mul_mem hg hk) (N.inv_mem hg), fun hk => by
      have : k = g⁻¹ * (g * k * g⁻¹) * g := by group
      rw [this]; exact N.mul_mem (N.mul_mem (N.inv_mem hg) hk) hg⟩
  let N' : Subgroup T := N.subgroupOf T
  have : N'.Normal := ⟨fun n hn g => (g.2 n).1 hn⟩
  let π : T →* T ⧸ N' := QuotientGroup.mk' N'
  have hπ : ∀ x : T, π x = 1 ↔ (x : G) ∈ N := fun x => QuotientGroup.eq_one_iff x
  let a' : T := ⟨a, haN⟩
  let b' : T := ⟨b, hbN⟩
  have hcm : Commute (π a') (π b') := by
    have : π (a'⁻¹ * b'⁻¹ * a' * b') = 1 := (hπ _).2 hcomm
    simp only [map_mul, map_inv] at this
    have h2 : π a' * π b' = π b' * π a' * ((π a')⁻¹ * (π b')⁻¹ * π a' * π b') := by group
    rw [this, mul_one] at h2
    exact h2
  have hap' : π a' ^ p = 1 := by
    rw [← map_pow, show a' ^ p = 1 from Subtype.ext hap, map_one]
  have hbq' : π b' ^ q = 1 := by
    rw [← map_pow, show b' ^ q = 1 from Subtype.ext hbq, map_one]
  -- `a` is a power of `ab` modulo `N`
  obtain ⟨n, hn1, hn2⟩ := Nat.chineseRemainder hpq 1 0
  have hn : (π a' * π b') ^ n = π a' := by
    rw [hcm.mul_pow]
    have h1 : π b' ^ n = 1 := by
      obtain ⟨m, rfl⟩ := (Nat.modEq_zero_iff_dvd).1 hn2
      rw [pow_mul, hbq', one_pow]
    have h2 : π a' ^ n = π a' ^ 1 :=
      pow_eq_pow_iff_modEq.2 (hn1.of_dvd (orderOf_dvd_of_pow_eq_one hap'))
    rw [h1, h2]; simp
  -- `ab` has order `pq`
  have hpq1 : ¬ ((p * q : ℕ) : ℤ) ∣ 1 := by
    intro h
    have h' : p * q ∣ 1 := by exact_mod_cast h
    have := Nat.le_of_dvd one_pos h'
    nlinarith
  have he : (a * b) ^ (p * q) = 1 := by
    apply hfree 1 hpq1
    · have : π ((a' * b') ^ (p * q)) = 1 := by
        rw [map_pow, map_mul, hcm.mul_pow, pow_mul, hap', one_pow, mul_comm p q, pow_mul, hbq',
          one_pow, one_mul]
      exact (hπ _).1 this
    · rw [zpow_one, ← pow_succ, ← pow_succ']
  have hw : a⁻¹ * b⁻¹ * a * b ≠ 1 := by
    intro h
    apply hne
    have : a * b = b * a * (a⁻¹ * b⁻¹ * a * b) := by group
    rw [this, h, mul_one]
  have hdvd : ∀ m : ℤ, (a * b) ^ m = 1 → ((p * q : ℕ) : ℤ) ∣ m := by
    intro m hm
    by_contra hnd
    exact hw (hfree m hnd _ hcomm (by rw [hm]; simp))
  have hord : orderOf (a * b) = p * q := by
    apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one he)
    have := hdvd (orderOf (a * b) : ℕ) (by rw [zpow_natCast, pow_orderOf_eq_one])
    exact_mod_cast this
  have haL : a ∈ closure {a, b} := subset_closure (by simp)
  have hbL : b ∈ closure {a, b} := subset_closure (by simp)
  have hLT : closure {a, b} ≤ T := by
    rw [closure_le]
    rintro x (rfl | rfl)
    · exact haN
    · exact hbN
  set L := closure {a, b} with hL
  let K : Subgroup G := L ⊓ N
  let C : Subgroup G := zpowers (a * b)
  have : Finite K := Finite.of_injective (fun x : K => (⟨x, x.2.2⟩ : N))
    (fun x y h => Subtype.ext (congrArg (fun z : N => (z : G)) h))
  have hCL : C ≤ L := by
    rw [zpowers_le]; exact L.mul_mem haL hbL
  have hKn : ∀ c ∈ C, ∀ k ∈ K, c * k * c⁻¹ ∈ K := fun c hc k hk =>
    ⟨L.mul_mem (L.mul_mem (hCL hc) hk.1) (L.inv_mem (hCL hc)), (hLT (hCL hc) k).1 hk.2⟩
  have hsup : K ⊔ C = L := by
    apply le_antisymm (sup_le inf_le_left hCL)
    have haKC : a ∈ K ⊔ C := by
      have h1 : a * ((a * b) ^ n)⁻¹ ∈ N := by
        have : π (a' * ((a' * b') ^ n)⁻¹) = 1 := by
          rw [map_mul, map_inv, map_pow, map_mul, hn, mul_inv_cancel]
        exact (hπ _).1 this
      have h2 : a = a * ((a * b) ^ n)⁻¹ * (a * b) ^ n := by group
      have hCn : (a * b) ^ n ∈ C := pow_mem (mem_zpowers _) n
      rw [h2]
      exact mul_mem (Subgroup.mem_sup_left ⟨L.mul_mem haL (L.inv_mem (hCL hCn)), h1⟩) (Subgroup.mem_sup_right hCn)
    rw [hL, closure_le]
    have hbKC : b ∈ K ⊔ C := by
      have h1 : b = a⁻¹ * (a * b) := by group
      rw [h1]
      exact mul_mem (inv_mem haKC) (Subgroup.mem_sup_right (mem_zpowers _))
    intro x hx
    rcases hx with hx | hx
    · rw [hx]; exact haKC
    · rw [hx]; exact hbKC
  have hfr : IsFrobenius (K ⊔ C) K C := by
    apply isFrobenius_of_free _ _ hKn
    · intro c hc hc1 k hk hck
      obtain ⟨m, rfl⟩ := mem_zpowers_iff.1 hc
      refine hfree m ?_ k hk.2 hck
      rintro ⟨j, rfl⟩
      apply hc1
      rw [zpow_mul, zpow_natCast, he, one_zpow]
    · intro h
      apply hw
      have : a⁻¹ * b⁻¹ * a * b ∈ K :=
        ⟨L.mul_mem (L.mul_mem (L.mul_mem (L.inv_mem haL) (L.inv_mem hbL)) haL) hbL, hcomm⟩
      rw [h] at this
      exact mem_bot.1 this
    · intro h
      have h1 : (a * b) ^ (1 : ℤ) = 1 := by
        rw [zpow_one]; exact (zpowers_eq_bot).1 h
      exact hpq1 (hdvd 1 h1)
  have hcard : Nat.card C = p * q := by rw [Nat.card_zpowers, hord]
  refine ⟨?_, K, C, hsup ▸ hfr, hcard⟩
  have : Finite C := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  rw [← hsup]
  have hs : ((K ⊔ C : Subgroup G) : Set G) ⊆ (fun x : K × C => (x.1 : G) * x.2) '' Set.univ := by
    intro x hx
    obtain ⟨k, hk, c, hc, rfl⟩ := (mem_sup_iff_mul hKn).1 hx
    exact ⟨(⟨k, hk⟩, ⟨c, hc⟩), trivial, rfl⟩
  exact (Set.toFinite _).subset hs

instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- A prime field with units of prescribed prime orders. -/
theorem exists_prime_units {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ∃ r : ℕ, ∃ _ : Fact r.Prime, 2 < r ∧ (∃ t : (ZMod r)ˣ, orderOf t = p) ∧
      ∃ s : (ZMod r)ˣ, orderOf s = q := by
  obtain ⟨r, hr, hr2, hmod⟩ := Nat.exists_prime_gt_modEq_one (k := p * q) 2
    (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)
  have : Fact r.Prime := ⟨hr⟩
  have hdvd : p * q ∣ Nat.card (ZMod r)ˣ := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
    exact (Nat.modEq_iff_dvd' hr.one_lt.le).1 hmod.symm
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  exact ⟨r, ‹_›, hr2, exists_prime_orderOf_dvd_card' p ((dvd_mul_right p q).trans hdvd),
    exists_prime_orderOf_dvd_card' q ((dvd_mul_left q p).trans hdvd)⟩

end Kourovka14103
