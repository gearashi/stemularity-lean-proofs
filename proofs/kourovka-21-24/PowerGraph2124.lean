/-
Kourovka Notebook, Problem 21.24 (21st issue, 2026; D. Bubboloni, F. Fumagalli, C. E. Praeger).

  "For a finite group G, the power graph P(G) is the graph with vertex set G and edges {x, y}
   for all x ≠ y ∈ G such that either x ∈ ⟨y⟩ or y ∈ ⟨x⟩. Is it true that, for every finite
   group G, if P(G) is a cograph, then P(G) is chordal?"
  (Problem 21.23: a cograph has no induced subgraph isomorphic to a path with 4 vertices;
   a chordal graph has no induced cycles with n vertices for every n ≥ 4.)

This file is self-contained over Mathlib. It proves the answer "yes", and proves it for every
group, finite or infinite. The proof is a shortened version of the published one: it needs one
prime and the chain of subgroups of a cyclic group of prime power order.
-/
module

public import Mathlib

@[expose] public section

open Subgroup

namespace Kourovka2124

/-- The power graph `P(G)`: distinct `x`, `y` are joined when `x ∈ ⟨y⟩` or `y ∈ ⟨x⟩`. -/
def powerGraph (G : Type*) [Group G] : SimpleGraph G where
  Adj x y := x ≠ y ∧ (x ∈ zpowers y ∨ y ∈ zpowers x)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A cograph: no induced subgraph isomorphic to the path with 4 vertices.
`H ↪g Γ` is the type of graph embeddings, which preserve both edges and non-edges, so its
members are exactly the isomorphisms of `H` with induced subgraphs of `Γ`. -/
def IsCograph {V : Type*} (Γ : SimpleGraph V) : Prop :=
  IsEmpty (SimpleGraph.pathGraph 4 ↪g Γ)

/-- A chordal graph: no induced cycle with `n` vertices, for every `n ≥ 4`. -/
def IsChordal {V : Type*} (Γ : SimpleGraph V) : Prop :=
  ∀ n : ℕ, 4 ≤ n → IsEmpty (SimpleGraph.cycleGraph n ↪g Γ)

variable {G : Type*} [Group G]

/-- If the integer `m` divides `i`, then `b ^ i ∈ ⟨b ^ m⟩`. -/
lemma zpow_mem_zpowers_zpow {b : G} {m i : ℤ} (h : m ∣ i) : b ^ i ∈ zpowers (b ^ m) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k, by simp [zpow_mul]⟩

/-- If `b ^ N = 1`, then `b ^ gcd(j, N)` is a power of `b ^ j`. -/
lemma zpow_gcd_mem {b : G} {N : ℕ} (hN : b ^ N = 1) (j : ℤ) :
    b ^ ((Int.gcd j N : ℕ) : ℤ) ∈ zpowers (b ^ j) := by
  refine ⟨Int.gcdA j N, ?_⟩
  have h : b ^ (N : ℤ) = 1 := by exact_mod_cast hN
  simp only
  rw [Int.gcd_eq_gcd_ab, zpow_add, zpow_mul, zpow_mul, h, one_zpow, mul_one]

/-- Two elements of a cyclic group of prime power order are comparable. -/
lemma comparable_of_prime_pow {g a c : G} {r e : ℕ} (hr : r.Prime) (hg : g ^ r ^ e = 1)
    (ha : a ∈ zpowers g) (hc : c ∈ zpowers g) : a ∈ zpowers c ∨ c ∈ zpowers a := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hc
  simp only
  obtain ⟨s, -, hs⟩ := (Nat.dvd_prime_pow hr).1
    (Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right i ((r ^ e : ℕ) : ℤ)))
  obtain ⟨t, -, ht⟩ := (Nat.dvd_prime_pow hr).1
    (Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right j ((r ^ e : ℕ) : ℤ)))
  have hi := Int.gcd_dvd_left i ((r ^ e : ℕ) : ℤ)
  have hj := Int.gcd_dvd_left j ((r ^ e : ℕ) : ℤ)
  have gi := zpow_gcd_mem hg i
  have gj := zpow_gcd_mem hg j
  rw [hs] at hi gi
  rw [ht] at hj gj
  rcases le_total s t with h | h
  · right
    have : ((r ^ s : ℕ) : ℤ) ∣ j := (Int.natCast_dvd_natCast.2 (pow_dvd_pow r h)).trans hj
    exact zpowers_le.2 gi (zpow_mem_zpowers_zpow this)
  · left
    have : ((r ^ t : ℕ) : ℤ) ∣ i := (Int.natCast_dvd_natCast.2 (pow_dvd_pow r h)).trans hi
    exact zpowers_le.2 gj (zpow_mem_zpowers_zpow this)

/-- The new end vertex `b'` of the induced path. If `a ∈ ⟨b⟩` and `c` are incomparable and
`b ∉ K`, where `a ∈ K`, some `b' ∈ ⟨b⟩` lies outside `K` and misses `a` or `c`. -/
lemma exists_end_vertex {a b c : G} {K : Subgroup G} (hab : a ∈ zpowers b)
    (hac : a ∉ zpowers c) (hca : c ∉ zpowers a) (haK : a ∈ K) (hbK : b ∉ K) :
    ∃ b' ∈ zpowers b, b' ∉ K ∧ (a ∉ zpowers b' ∨ c ∉ zpowers b') := by
  -- the exponents `m` with `b ^ m ∈ K` are the multiples of some `h`, and `h` is not a unit
  let S : AddSubgroup ℤ :=
    { carrier := {m | b ^ m ∈ K}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_setOf_eq, zpow_add] at *; exact K.mul_mem hx hy
      neg_mem' := fun {x} hx => by
        simp only [Set.mem_setOf_eq, zpow_neg] at *; exact K.inv_mem hx }
  obtain ⟨h, hS⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq S).1 inferInstance
  have hh : ∀ m : ℤ, b ^ m ∈ K ↔ h ∣ m := by
    intro m
    have h1 : b ^ m ∈ K ↔ m ∈ S := Iff.rfl
    rw [h1, ← hS, Int.mem_zmultiples_iff]
  have hunit : h.natAbs ≠ 1 := by
    intro h1
    exact hbK (by simpa using (hh 1).2 (Int.isUnit_iff_natAbs_eq.2 h1).dvd)
  obtain ⟨r, hr, hrh⟩ := Nat.exists_prime_and_dvd hunit
  have hrh' : (r : ℤ) ∣ h := Int.natCast_dvd.2 hrh
  by_cases hfin : IsOfFinOrder b
  · -- `b` has finite order `n`: take the `r`-part of `⟨b⟩`
    have hn : orderOf b ≠ 0 := (orderOf_pos_iff.2 hfin).ne'
    set n := orderOf b with hndef
    refine ⟨b ^ ((n / r ^ n.factorization r : ℕ) : ℤ), ⟨_, rfl⟩, ?_, ?_⟩
    · intro hmem
      have h2 : (r : ℤ) ∣ ((n / r ^ n.factorization r : ℕ) : ℤ) := hrh'.trans ((hh _).1 hmem)
      exact Nat.not_dvd_ordCompl hr hn (Int.natCast_dvd_natCast.1 h2)
    · by_contra! hcon
      have hpow : (b ^ ((n / r ^ n.factorization r : ℕ) : ℤ)) ^ r ^ n.factorization r = 1 := by
        rw [zpow_natCast, ← pow_mul, Nat.div_mul_cancel (Nat.ordProj_dvd n r)]
        exact pow_orderOf_eq_one b
      rcases comparable_of_prime_pow hr hpow hcon.1 hcon.2 with h3 | h3
      · exact hac h3
      · exact hca h3
  · -- `b` has infinite order: take a large prime power exponent
    obtain ⟨i, rfl⟩ := hab
    simp only at *
    have hinj : Function.Injective fun m : ℤ => b ^ m := injective_zpow_iff_not_isOfFinOrder.2 hfin
    have hi0 : i ≠ 0 := by
      rintro rfl
      exact hac (by simp)
    have hhi : h ∣ i := (hh i).1 haK
    obtain ⟨p, hpgt, hp⟩ := Nat.exists_infinite_primes (i.natAbs + 1)
    have hpi : ¬ ((p : ℤ) ∣ i) := by
      intro hd
      have := Nat.le_of_dvd (Int.natAbs_pos.2 hi0) (Int.natCast_dvd.1 hd)
      omega
    refine ⟨b ^ (p : ℤ), ⟨_, rfl⟩, ?_, Or.inl ?_⟩
    · intro hmem
      have h4 : h.natAbs ∣ p := Int.natAbs_dvd_natAbs.2 ((hh _).1 hmem)
      rcases (Nat.dvd_prime hp).1 h4 with h5 | h5
      · exact hunit h5
      · exact hpi (Int.natCast_dvd.2 (h5 ▸ Int.natAbs_dvd_natAbs.2 hhi))
    · rintro ⟨k, hk⟩
      have : b ^ ((p : ℤ) * k) = b ^ i := by rw [zpow_mul]; exact hk
      exact hpi ⟨k, (hinj this).symm⟩

/-- Four vertices with the edges and non-edges of a path give an induced `P₄`. -/
lemma nonempty_P4 {V : Type*} {Γ : SimpleGraph V} {v₀ v₁ v₂ v₃ : V}
    (h01 : Γ.Adj v₀ v₁) (h12 : Γ.Adj v₁ v₂) (h23 : Γ.Adj v₂ v₃)
    (h02 : ¬ Γ.Adj v₀ v₂) (h03 : ¬ Γ.Adj v₀ v₃) (h13 : ¬ Γ.Adj v₁ v₃) :
    Nonempty (SimpleGraph.pathGraph 4 ↪g Γ) := by
  have n02 : v₀ ≠ v₂ := by rintro rfl; exact h03 h23
  have n03 : v₀ ≠ v₃ := by rintro rfl; exact h02 h23.symm
  have n13 : v₁ ≠ v₃ := by rintro rfl; exact h03 h01
  refine ⟨⟨⟨![v₀, v₁, v₂, v₃], ?_⟩, ?_⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [h01.ne, h12.ne, h23.ne, h01.ne', h12.ne', h23.ne', n02.symm, n03.symm, n13.symm]
  · intro i j
    have h20 : ¬ Γ.Adj v₂ v₀ := fun h => h02 h.symm
    have h30 : ¬ Γ.Adj v₃ v₀ := fun h => h03 h.symm
    have h31 : ¬ Γ.Adj v₃ v₁ := fun h => h13 h.symm
    change Γ.Adj (![v₀, v₁, v₂, v₃] i) (![v₀, v₁, v₂, v₃] j) ↔ _
    fin_cases i <;> fin_cases j <;>
      simp [SimpleGraph.pathGraph_adj, h01, h12, h23, h01.symm, h12.symm, h23.symm,
        h02, h03, h13, h20, h30, h31]

/-- The induced square with `a, c` below `b, d` forces an induced path `b' - b - x - d`
with `x = a` or `x = c`. -/
lemma P4_of_square {a b c d : G} (hab : a ∈ zpowers b) (hcb : c ∈ zpowers b)
    (had : a ∈ zpowers d) (hcd : c ∈ zpowers d) (hac : a ∉ zpowers c) (hca : c ∉ zpowers a)
    (hbd : b ∉ zpowers d) (hdb : d ∉ zpowers b) :
    Nonempty (SimpleGraph.pathGraph 4 ↪g powerGraph G) := by
  obtain ⟨b', hb'b, hb'd, hx⟩ := exists_end_vertex hab hac hca had hbd
  -- the same argument for `x = a` and `x = c`
  have key : ∀ x ∈ zpowers b, x ∈ zpowers d → x ∉ zpowers b' →
      Nonempty (SimpleGraph.pathGraph 4 ↪g powerGraph G) := by
    intro x hxb hxd hxb'
    have hb'x : b' ∉ zpowers x := fun h => hb'd (zpowers_le.2 hxd h)
    have hdb' : d ∉ zpowers b' := fun h => hdb (zpowers_le.2 hb'b h)
    have hbx : b ∉ zpowers x := fun h => hbd (zpowers_le.2 hxd h)
    have hdx : d ∉ zpowers x := fun h => hdb (zpowers_le.2 hxb h)
    refine nonempty_P4 (v₀ := b') (v₁ := b) (v₂ := x) (v₃ := d) ⟨?_, .inl hb'b⟩ ⟨?_, .inr hxb⟩
      ⟨?_, .inl hxd⟩ ?_ ?_ ?_
    · rintro rfl; exact hxb' hxb
    · rintro rfl; exact hbx (mem_zpowers _)
    · rintro rfl; exact hdx (mem_zpowers _)
    · rintro ⟨-, h | h⟩
      · exact hb'x h
      · exact hxb' h
    · rintro ⟨-, h | h⟩
      · exact hb'd h
      · exact hdb' h
    · rintro ⟨-, h | h⟩
      · exact hbd h
      · exact hdb h
  rcases hx with hx | hx
  · exact key a hab had hx
  · exact key c hcb hcd hx

/-- An induced square in a power graph forces an induced path with four vertices. -/
theorem P4_of_C4 (f : SimpleGraph.cycleGraph 4 ↪g powerGraph G) :
    Nonempty (SimpleGraph.pathGraph 4 ↪g powerGraph G) := by
  have adj : ∀ i j : Fin 4, (SimpleGraph.cycleGraph 4).Adj i j →
      f i ∈ zpowers (f j) ∨ f j ∈ zpowers (f i) := fun i j h => (f.map_adj_iff.2 h).2
  have nadj : ∀ i j : Fin 4, i ≠ j → ¬ (SimpleGraph.cycleGraph 4).Adj i j →
      f i ∉ zpowers (f j) := fun i j hij h hm =>
    h (f.map_adj_iff.1 ⟨f.injective.ne hij, .inl hm⟩)
  have e01 := adj 0 1 (by decide)
  have e12 := adj 1 2 (by decide)
  have e23 := adj 2 3 (by decide)
  have e30 := adj 3 0 (by decide)
  have n02 := nadj 0 2 (by decide) (by decide)
  have n20 := nadj 2 0 (by decide) (by decide)
  have n13 := nadj 1 3 (by decide) (by decide)
  have n31 := nadj 3 1 (by decide) (by decide)
  have tr : ∀ {x y z : G}, x ∈ zpowers y → y ∈ zpowers z → x ∈ zpowers z :=
    fun h1 h2 => zpowers_le.2 h2 h1
  -- the inclusions alternate around the square
  rcases e01 with h01 | h01
  · have h12 : f 2 ∈ zpowers (f 1) := e12.resolve_left fun h => n02 (tr h01 h)
    have h23 : f 2 ∈ zpowers (f 3) := e23.resolve_right fun h => n31 (tr h h12)
    have h30 : f 0 ∈ zpowers (f 3) := e30.resolve_left fun h => n31 (tr h h01)
    exact P4_of_square h01 h12 h30 h23 n02 n20 n13 n31
  · have h12 : f 1 ∈ zpowers (f 2) := e12.resolve_right fun h => n20 (tr h h01)
    have h23 : f 3 ∈ zpowers (f 2) := e23.resolve_left fun h => n13 (tr h12 h)
    have h30 : f 3 ∈ zpowers (f 0) := e30.resolve_right fun h => n13 (tr h01 h)
    exact P4_of_square h12 h23 h01 h30 n13 n31 n20 n02

/-- An induced cycle with at least five vertices contains an induced path with four. -/
theorem P4_of_long_cycle {V : Type*} {Γ : SimpleGraph V} {n : ℕ} (hn : 5 ≤ n)
    (f : SimpleGraph.cycleGraph n ↪g Γ) : Nonempty (SimpleGraph.pathGraph 4 ↪g Γ) := by
  have key : ∀ i j : ℕ, (hi : i < 4) → (hj : j < 4) → i < j →
      (Γ.Adj (f ⟨i, by omega⟩) (f ⟨j, by omega⟩) ↔ i + 1 = j) := by
    intro i j hi hj hij
    rw [f.map_adj_iff, SimpleGraph.cycleGraph_adj']
    simp only [Fin.val_sub]
    rw [Nat.mod_eq_of_lt (by omega : n - j + i < n),
      show n - i + j = n + (j - i) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  exact nonempty_P4 ((key 0 1 (by omega) (by omega) (by omega)).2 rfl)
    ((key 1 2 (by omega) (by omega) (by omega)).2 rfl)
    ((key 2 3 (by omega) (by omega) (by omega)).2 rfl)
    (fun h => by simpa using (key 0 2 (by omega) (by omega) (by omega)).1 h)
    (fun h => by simpa using (key 0 3 (by omega) (by omega) (by omega)).1 h)
    (fun h => by simpa using (key 1 3 (by omega) (by omega) (by omega)).1 h)

/-- For every group, finite or infinite: if the power graph is a cograph, it is chordal. -/
theorem isChordal_of_isCograph (G : Type*) [Group G] (h : IsCograph (powerGraph G)) :
    IsChordal (powerGraph G) := by
  intro n hn
  refine ⟨fun f => ?_⟩
  rcases Nat.lt_or_ge 4 n with h5 | h4
  · exact (P4_of_long_cycle h5 f).elim h.false
  · obtain rfl : n = 4 := le_antisymm h4 hn
    exact (P4_of_C4 f).elim h.false

/-- **Kourovka Notebook, Problem 21.24.** For every finite group `G`, if `P(G)` is a cograph,
then `P(G)` is chordal. -/
theorem kourovka_21_24 :
    ∀ (G : Type*) [Group G] [Finite G], IsCograph (powerGraph G) → IsChordal (powerGraph G) :=
  fun G _ _ h => isChordal_of_isCograph G h

end Kourovka2124
