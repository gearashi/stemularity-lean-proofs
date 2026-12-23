module

public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.PerfectClosure
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Tactic

@[expose] public section

/-!
# Kourovka Notebook 16.35 (J. R. J. Groves)

"Is every finitely presented soluble group nilpotent-by-nilpotent-by-finite?"

Notebook, 21st ed. (arXiv:1401.0300v51), p. 284, answer of V. V. Bludov (letter, 27 April 2007):
for a prime `p` the group
`G = ⟨a, b, c, d | b^a = b^p, c^a = c^p, d^a = d, c^b = c, d^c = d d^b, [d, d^b] = 1, d^p = 1⟩`
is soluble of derived length 3, but is not metanilpotent-by-finite.

This file proves the whole of that sentence, for every prime `p`, with the relations in the
Notebook's own convention `x^y = y⁻¹ x y`, `[x, y] = x⁻¹ y⁻¹ x y`.
-/

namespace Kourovka1635

open Subgroup
open scoped commutatorElement

/-! ## The statement -/

section Statement
variable {G : Type*} [Group G]

/-- The Notebook's `x^y = y⁻¹ x y`. -/
def rconj (x y : G) : G := y⁻¹ * x * y

/-- The Notebook's `[x, y] = x⁻¹ y⁻¹ x y`. -/
def rcomm (x y : G) : G := x⁻¹ * y⁻¹ * x * y

/-- Bludov's seven relations, literally as printed. -/
def BludovRelations (p : ℕ) (a b c d : G) : Prop :=
  rconj b a = b ^ p ∧ rconj c a = c ^ p ∧ rconj d a = d ∧ rconj c b = c ∧
    rconj d c = d * rconj d b ∧ rcomm d (rconj d b) = 1 ∧ d ^ p = 1

/-- The corresponding relators `lhs * rhs⁻¹`. -/
def relatorList (p : ℕ) (a b c d : G) : Fin 7 → G :=
  ![rconj b a * (b ^ p)⁻¹, rconj c a * (c ^ p)⁻¹, rconj d a * d⁻¹, rconj c b * c⁻¹,
    rconj d c * (d * rconj d b)⁻¹, rcomm d (rconj d b), d ^ p]

end Statement

/-- The relators as elements of the free group on `a, b, c, d = 0, 1, 2, 3`. -/
def relators (p : ℕ) : Set (FreeGroup (Fin 4)) :=
  Set.range (relatorList p (FreeGroup.of 0) (FreeGroup.of 1) (FreeGroup.of 2) (FreeGroup.of 3))

/-- Bludov's group. -/
abbrev Bludov (p : ℕ) : Type := PresentedGroup (relators p)

/-- Metanilpotent-by-finite, in the weakest form: some subgroup of finite index (not required to be
normal) has a normal nilpotent subgroup with nilpotent quotient. -/
def VirtuallyMetanilpotent (G : Type*) [Group G] : Prop :=
  ∃ M : Subgroup G, M.FiniteIndex ∧
    ∃ N : Subgroup M, ∃ _ : N.Normal, Group.IsNilpotent N ∧ Group.IsNilpotent (M ⧸ N)

/-- (Nilpotent-by-nilpotent)-by-finite, with a normal subgroup of finite index. -/
def MetanilpotentByFinite (G : Type*) [Group G] : Prop :=
  ∃ M : Subgroup G, M.Normal ∧ M.FiniteIndex ∧
    ∃ N : Subgroup M, ∃ _ : N.Normal, Group.IsNilpotent N ∧ Group.IsNilpotent (M ⧸ N)

/-- Nilpotent-by-(nilpotent-by-finite). -/
def NilpotentByNilpotentByFinite (G : Type*) [Group G] : Prop :=
  ∃ N : Subgroup G, ∃ _ : N.Normal, Group.IsNilpotent N ∧
    ∃ M : Subgroup (G ⧸ N), M.Normal ∧ M.FiniteIndex ∧ Group.IsNilpotent M

/-! ## Ascending unions of conjugates -/

section Ascend
variable {G : Type*} [Group G]

/-- `s` conjugates `H` into itself. -/
def Into (s : G) (H : Subgroup G) : Prop := ∀ x ∈ H, s * x * s⁻¹ ∈ H

theorem Into.pow {s : G} {H : Subgroup G} (h : Into s H) (n : ℕ) : Into (s ^ n) H := by
  induction n with
  | zero => intro x hx; simpa using hx
  | succ n ih =>
    intro x hx
    have := ih _ (h x hx)
    simpa [pow_succ, mul_assoc] using this

/-- The union of the subgroups `t⁻ᵏ H tᵏ`. -/
def asc (H : Subgroup G) (t : G) (ht : Into t H) : Subgroup G where
  carrier := {x | ∃ k : ℕ, t ^ k * x * (t ^ k)⁻¹ ∈ H}
  one_mem' := ⟨0, by simp⟩
  inv_mem' := by
    rintro x ⟨k, hk⟩
    exact ⟨k, by simpa [mul_assoc] using H.inv_mem hk⟩
  mul_mem' := by
    rintro x y ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨l + k, ?_⟩
    have h1 := ht.pow l _ hk
    have h2 := ht.pow k _ hl
    have h3 := H.mul_mem h1 h2
    have e : t ^ (l + k) * (x * y) * (t ^ (l + k))⁻¹ =
        t ^ l * (t ^ k * x * (t ^ k)⁻¹) * (t ^ l)⁻¹ *
          (t ^ k * (t ^ l * y * (t ^ l)⁻¹) * (t ^ k)⁻¹) := by
      have c : t ^ k * t ^ l = t ^ l * t ^ k := (Commute.pow_pow_self t k l).eq
      have e2 : t ^ k * (t ^ l * y * (t ^ l)⁻¹) * (t ^ k)⁻¹ =
          (t ^ l * t ^ k) * y * (t ^ l * t ^ k)⁻¹ := by rw [← c]; group
      rw [e2, pow_add]; group
    rw [e]; exact h3

theorem mem_asc {H : Subgroup G} {t : G} {ht : Into t H} {x : G} :
    x ∈ asc H t ht ↔ ∃ k : ℕ, t ^ k * x * (t ^ k)⁻¹ ∈ H := Iff.rfl

theorem le_asc (H : Subgroup G) (t : G) (ht : Into t H) : H ≤ asc H t ht :=
  fun x hx => ⟨0, by simpa using hx⟩

theorem asc_comm {H : Subgroup G} {t : G} {ht : Into t H}
    (hc : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) :
    ∀ x ∈ asc H t ht, ∀ y ∈ asc H t ht, x * y = y * x := by
  rintro x ⟨k, hk⟩ y ⟨l, hl⟩
  have h1 := ht.pow l _ hk
  have h2 := ht.pow k _ hl
  have h := hc _ h1 _ h2
  have c : t ^ k * t ^ l = t ^ l * t ^ k := (Commute.pow_pow_self t k l).eq
  have e1 : t ^ l * (t ^ k * x * (t ^ k)⁻¹) * (t ^ l)⁻¹ = MulAut.conj (t ^ l * t ^ k) x := by
    rw [MulAut.conj_apply]; group
  have e2 : t ^ k * (t ^ l * y * (t ^ l)⁻¹) * (t ^ k)⁻¹ = MulAut.conj (t ^ l * t ^ k) y := by
    rw [← c, MulAut.conj_apply]; group
  rw [e1, e2, ← map_mul, ← map_mul] at h
  exact (MulAut.conj (t ^ l * t ^ k)).injective h

/-- `t` conjugates the union into itself, in both directions. -/
theorem asc_into_self (H : Subgroup G) (t : G) (ht : Into t H) :
    Into t (asc H t ht) ∧ Into t⁻¹ (asc H t ht) := by
  constructor
  · rintro x ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have := ht _ hk
    have e : t ^ k * (t * x * t⁻¹) * (t ^ k)⁻¹ = t * (t ^ k * x * (t ^ k)⁻¹) * t⁻¹ := by
      have c : t ^ k * t = t * t ^ k := (pow_succ t k).symm.trans (pow_succ' t k)
      calc _ = (t ^ k * t) * x * (t ^ k * t)⁻¹ := by group
        _ = _ := by rw [c]; group
    rw [e]; exact this
  · rintro x ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    have e : t ^ (k + 1) * (t⁻¹ * x * t⁻¹⁻¹) * (t ^ (k + 1))⁻¹ = t ^ k * x * (t ^ k)⁻¹ := by
      rw [pow_succ]; group
    rw [e]; exact hk

/-- If `s t s⁻¹ = t ^ m` and `s` conjugates `H` into itself, it does the same to the union. -/
theorem asc_into (H : Subgroup G) (t : G) (ht : Into t H) {s : G} (hs : Into s H) {m : ℕ}
    (hst : s * t * s⁻¹ = t ^ m) : Into s (asc H t ht) := by
  rintro x ⟨k, hk⟩
  refine ⟨m * k, ?_⟩
  have e : t ^ (m * k) = s * t ^ k * s⁻¹ := by
    rw [pow_mul, ← hst, conj_pow]
  have := hs _ hk
  have e2 : t ^ (m * k) * (s * x * s⁻¹) * (t ^ (m * k))⁻¹ =
      s * (t ^ k * x * (t ^ k)⁻¹) * s⁻¹ := by rw [e]; group
  rw [e2]; exact this

/-- If every `tᵏ s t⁻ᵏ` conjugates `H` into itself, then `s` conjugates the union into itself. -/
theorem asc_into' (H : Subgroup G) (t : G) (ht : Into t H) {s : G}
    (hs : ∀ k : ℕ, Into (t ^ k * s * (t ^ k)⁻¹) H) : Into s (asc H t ht) := by
  rintro x ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have := hs k _ hk
  have e : t ^ k * (s * x * s⁻¹) * (t ^ k)⁻¹ =
      (t ^ k * s * (t ^ k)⁻¹) * (t ^ k * x * (t ^ k)⁻¹) * (t ^ k * s * (t ^ k)⁻¹)⁻¹ := by group
  rw [e]; exact this

theorem into_of_mem {H : Subgroup G} {s : G} (h : s ∈ H) : Into s H :=
  fun _ hx => H.mul_mem (H.mul_mem h hx) (H.inv_mem h)

theorem into_closure {S : Set G} {s : G} (h : ∀ x ∈ S, s * x * s⁻¹ ∈ closure S) :
    Into s (closure S) := by
  intro x hx
  have : closure S ≤ (closure S).comap (MulAut.conj s).toMonoidHom :=
    (closure_le _).mpr fun y hy => by simpa using h y hy
  simpa using this hx

/-- A subgroup which each generator and each inverse conjugates into itself is normal. -/
theorem normal_of_into {J : Subgroup G} {S : Set G} (hS : closure S = ⊤)
    (h : ∀ s ∈ S, Into s J ∧ Into s⁻¹ J) : J.Normal := by
  constructor
  intro x hx g
  have hg : g ∈ closure S := hS ▸ mem_top g
  have key : ∀ g ∈ closure S, Into g J := fun g hg => by
    induction hg using closure_induction'' with
    | one => intro x hx; simpa using hx
    | mem s hs => exact (h s hs).1
    | inv_mem s hs => exact (h s hs).2
    | mul u v _ _ hu hv =>
      intro x hx
      have := hu _ (hv x hx)
      simpa [mul_assoc] using this
  exact key g hg x hx

end Ascend

/-! ## Solubility: derived length at most 3 -/

section Soluble
variable {G : Type*} [Group G]

/-- The commuting step. With `A = a⁻¹` etc. the relations read `B d B⁻¹ = d^b`,
`C d C⁻¹ = d (B d B⁻¹)`; all the `Bⁱ d B⁻ⁱ` commute. -/
theorem translates_comm {B C d : G} (hBC : B * C = C * B)
    (hC : C * d * C⁻¹ = d * (B * d * B⁻¹)) (h1 : Commute d (B * d * B⁻¹)) :
    ∀ k i : ℕ, Commute (B ^ i * d * (B ^ i)⁻¹) (B ^ (i + k) * d * (B ^ (i + k))⁻¹) := by
  set f : ℕ → G := fun i => B ^ i * d * (B ^ i)⁻¹ with hf
  have hCf : ∀ i, C * f i * C⁻¹ = f i * f (i + 1) := by
    intro i
    have c : C * B ^ i = B ^ i * C := ((show Commute C B from hBC.symm).pow_right i).eq
    calc C * f i * C⁻¹ = (C * B ^ i) * d * (C * B ^ i)⁻¹ := by simp only [hf]; group
      _ = B ^ i * (C * d * C⁻¹) * (B ^ i)⁻¹ := by rw [c]; group
      _ = f i * f (i + 1) := by rw [hC]; simp only [hf, pow_succ]; group
  have base1 : ∀ i, Commute (f i) (f (i + 1)) := by
    intro i
    have h2 : Commute (MulAut.conj (B ^ i) d) (MulAut.conj (B ^ i) (B * d * B⁻¹)) := h1.map _
    have e : MulAut.conj (B ^ i) (B * d * B⁻¹) = f (i + 1) := by
      rw [MulAut.conj_apply]; simp only [hf, pow_succ]; group
    rw [e] at h2
    exact h2
  suffices H : ∀ k, (∀ i, Commute (f i) (f (i + k))) ∧ (∀ i, Commute (f i) (f (i + (k + 1)))) from
    fun k i => (H k).1 i
  intro k
  induction k with
  | zero => exact ⟨fun i => Commute.refl _, base1⟩
  | succ k ih =>
    refine ⟨ih.2, fun i => ?_⟩
    -- conjugate `[f i, f (i+k+1)] = 1` by `C`
    have h : Commute (MulAut.conj C (f i)) (MulAut.conj C (f (i + (k + 1)))) := (ih.2 i).map _
    simp only [MulAut.conj_apply, hCf] at h
    have x1 : Commute (f i) (f (i + (k + 1))) := ih.2 i
    have x2 : Commute (f (i + 1)) (f (i + (k + 1))) := by
      have := ih.1 (i + 1); rwa [show i + 1 + k = i + (k + 1) by ring] at this
    have x3 : Commute (f (i + 1)) (f (i + (k + 1) + 1)) := by
      have := ih.2 (i + 1); rwa [show i + 1 + (k + 1) = i + (k + 1) + 1 by ring] at this
    have y1 : Commute (f i * f (i + 1)) (f (i + (k + 1) + 1)) := by
      have := (x1.mul_left x2).inv_right.mul_right h
      simpa using this
    have y2 := y1.mul_left x3.inv_left
    simpa [show i + (k + 1 + 1) = i + (k + 1) + 1 by ring] using y2

variable {p : ℕ} {a b c d : G}

/-- Any group generated by elements satisfying Bludov's relations has trivial third derived
subgroup. Only the first six relations are used. -/
theorem derivedSeries_three_eq_bot (h : BludovRelations p a b c d)
    (hgen : closure ({a, b, c, d} : Set G) = ⊤) : Subgroup.derivedSeries G 3 = ⊥ := by
  obtain ⟨hba, hca, hda, hcb, hdc, hdd, -⟩ := h
  simp only [rconj, rcomm] at hba hca hda hcb hdc hdd
  -- pass to the inverses `A = a⁻¹`, `B = b⁻¹`, `C = c⁻¹`
  obtain ⟨A, rfl⟩ : ∃ A, a = A⁻¹ := ⟨a⁻¹, (inv_inv a).symm⟩
  obtain ⟨B, rfl⟩ : ∃ B, b = B⁻¹ := ⟨b⁻¹, (inv_inv b).symm⟩
  obtain ⟨C, rfl⟩ : ∃ C, c = C⁻¹ := ⟨c⁻¹, (inv_inv c).symm⟩
  simp only [inv_inv] at hba hca hda hcb hdc hdd
  have hAB : A * B * A⁻¹ = B ^ p := by
    have := congrArg (·⁻¹) hba; simpa [mul_assoc] using this
  have hAC : A * C * A⁻¹ = C ^ p := by
    have := congrArg (·⁻¹) hca; simpa [mul_assoc] using this
  have hBC : B * C = C * B := by
    have h1 : B * C⁻¹ = C⁻¹ * B := by
      have := congrArg (· * B) hcb; simpa [mul_assoc] using this
    have h2 : Commute B C⁻¹ := h1
    simpa using h2.inv_right.eq
  have hd1 : Commute d (B * d * B⁻¹) := by
    have h1 := congrArg (fun z => (B * d * B⁻¹) * d * z) hdd
    have : d * (B * d * B⁻¹) = (B * d * B⁻¹) * d := by
      simpa [mul_assoc] using h1
    exact this
  -- `P` is generated by the `Bⁱ d B⁻ⁱ`, `i ≥ 0`
  let S : Set G := Set.range fun i : ℕ => B ^ i * d * (B ^ i)⁻¹
  let P := closure S
  have hS : ∀ i : ℕ, B ^ i * d * (B ^ i)⁻¹ ∈ P := fun i => subset_closure ⟨i, rfl⟩
  have hPc : ∀ x ∈ P, ∀ y ∈ P, x * y = y * x := by
    have gens : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      rcases le_total i j with hij | hij
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
        exact (translates_comm hBC hdc hd1 k i).eq
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
        exact (translates_comm hBC hdc hd1 k j).symm.eq
    have s1 : S ⊆ centralizer S := fun x hx => mem_centralizer_iff.mpr fun y hy => gens y hy x hx
    have s2 : P ≤ centralizer S := (closure_le _).mpr s1
    have s3 : P ≤ centralizer (P : Set G) := (closure_le _).mpr fun x hx =>
      mem_centralizer_iff.mpr fun y hy => (mem_centralizer_iff.mp (s2 hy) x hx).symm
    intro x hx y hy
    exact mem_centralizer_iff.mp (s3 hy) x hx
  have hBP : Into B P := into_closure <| by
    rintro _ ⟨i, rfl⟩
    have := hS (i + 1)
    have e : B * (B ^ i * d * (B ^ i)⁻¹) * B⁻¹ = B ^ (i + 1) * d * (B ^ (i + 1))⁻¹ := by
      rw [pow_succ']; group
    rw [e]; exact this
  have hCP : Into C P := into_closure <| by
    rintro _ ⟨i, rfl⟩
    have cc : C * B ^ i = B ^ i * C := ((show Commute C B from hBC.symm).pow_right i).eq
    have e : C * (B ^ i * d * (B ^ i)⁻¹) * C⁻¹ =
        (B ^ i * d * (B ^ i)⁻¹) * (B ^ (i + 1) * d * (B ^ (i + 1))⁻¹) := by
      calc _ = (C * B ^ i) * d * (C * B ^ i)⁻¹ := by group
        _ = B ^ i * (C * d * C⁻¹) * (B ^ i)⁻¹ := by rw [cc]; group
        _ = _ := by rw [hdc, pow_succ]; group
    rw [e]; exact P.mul_mem (hS i) (hS (i + 1))
  have hAP : Into A P := into_closure <| by
    rintro _ ⟨i, rfl⟩
    have e : A * (B ^ i * d * (B ^ i)⁻¹) * A⁻¹ = B ^ (p * i) * d * (B ^ (p * i))⁻¹ := by
      have e1 : B ^ (p * i) = A * B ^ i * A⁻¹ := by rw [pow_mul, ← hAB, conj_pow]
      calc _ = (A * B ^ i * A⁻¹) * (A * d * A⁻¹) * (A * B ^ i * A⁻¹)⁻¹ := by group
        _ = _ := by rw [hda, e1]
    rw [e]; exact hS _
  -- three ascending unions give an abelian normal subgroup `D` containing `d`
  let J1 := asc P B hBP
  have hB1 := asc_into_self P B hBP
  have hC1 : Into C J1 := asc_into P B hBP hCP (m := 1) (by rw [← hBC]; group)
  have hA1 : Into A J1 := asc_into P B hBP hAP hAB
  let J2 := asc J1 C hC1
  have hC2 := asc_into_self J1 C hC1
  have cB : ∀ k : ℕ, C ^ k * B * (C ^ k)⁻¹ = B := fun k => by
    rw [((show Commute C B from hBC.symm).pow_left k).eq]; group
  have cB' : ∀ k : ℕ, C ^ k * B⁻¹ * (C ^ k)⁻¹ = B⁻¹ := fun k => by
    rw [((show Commute C B from hBC.symm).inv_right.pow_left k).eq]; group
  have hB2 : Into B J2 ∧ Into B⁻¹ J2 :=
    ⟨asc_into' J1 C hC1 fun k => by rw [cB]; exact hB1.1,
      asc_into' J1 C hC1 fun k => by rw [cB']; exact hB1.2⟩
  have hA2 : Into A J2 := asc_into J1 C hC1 hA1 hAC
  let D := asc J2 A hA2
  have hA3 := asc_into_self J2 A hA2
  have powA : ∀ {X : G}, A * X * A⁻¹ = X ^ p → ∀ k : ℕ, A ^ k * X * (A ^ k)⁻¹ = X ^ (p ^ k) := by
    intro X hX k
    induction k with
    | zero => simp
    | succ k ih =>
      calc _ = A * (A ^ k * X * (A ^ k)⁻¹) * A⁻¹ := by rw [pow_succ']; group
        _ = _ := by rw [ih, ← conj_pow, hX, ← pow_mul, pow_succ']
  have powA' : ∀ {X : G}, A * X * A⁻¹ = X ^ p → ∀ k : ℕ,
      A ^ k * X⁻¹ * (A ^ k)⁻¹ = X⁻¹ ^ (p ^ k) := by
    intro X hX k
    have := congrArg (·⁻¹) (powA hX k); simpa [mul_assoc] using this
  have hB3 : Into B D ∧ Into B⁻¹ D :=
    ⟨asc_into' J2 A hA2 fun k => by rw [powA hAB]; exact hB2.1.pow _,
      asc_into' J2 A hA2 fun k => by rw [powA' hAB]; exact hB2.2.pow _⟩
  have hC3 : Into C D ∧ Into C⁻¹ D :=
    ⟨asc_into' J2 A hA2 fun k => by rw [powA hAC]; exact hC2.1.pow _,
      asc_into' J2 A hA2 fun k => by rw [powA' hAC]; exact hC2.2.pow _⟩
  have hdD : d ∈ D := le_asc _ _ _ (le_asc _ _ _ (le_asc _ _ _ (by simpa using hS 0)))
  have hDc : ∀ x ∈ D, ∀ y ∈ D, x * y = y * x := asc_comm (asc_comm (asc_comm hPc))
  have hDn : D.Normal := normal_of_into hgen <| by
    rintro s (rfl | rfl | rfl | rfl)
    · exact ⟨hA3.2, by simpa using hA3.1⟩
    · exact ⟨hB3.2, by simpa using hB3.1⟩
    · exact ⟨hC3.2, by simpa using hC3.1⟩
    · exact ⟨into_of_mem hdD, into_of_mem (D.inv_mem hdD)⟩
  -- the same argument above `D`: `E / D` is the union of conjugates of `⟨B, C⟩ D / D`
  let E0 := closure ({B, C} : Set G) ⊔ D
  have E0B : B ∈ E0 := mem_sup_left (subset_closure (by simp))
  have E0C : C ∈ E0 := mem_sup_left (subset_closure (by simp))
  have hAE : Into A E0 := by
    have : E0 ≤ E0.comap (MulAut.conj A).toMonoidHom := by
      refine sup_le ((closure_le _).mpr ?_) fun x hx => ?_
      · rintro x (rfl | rfl)
        · simpa [hAB] using E0.pow_mem E0B p
        · simpa [hAC] using E0.pow_mem E0C p
      · simpa using (mem_sup_right (hDn.conj_mem x hx A) : _ ∈ E0)
    intro x hx; simpa using this hx
  let E := asc E0 A hAE
  have hE0 : E0 ≤ E := le_asc _ _ _
  have hEn : E.Normal := normal_of_into hgen <| by
    have hA := asc_into_self E0 A hAE
    rintro s (rfl | rfl | rfl | rfl)
    · exact ⟨hA.2, by simpa using hA.1⟩
    · exact ⟨into_of_mem (E.inv_mem (hE0 E0B)), into_of_mem (by simpa using hE0 E0B)⟩
    · exact ⟨into_of_mem (E.inv_mem (hE0 E0C)), into_of_mem (by simpa using hE0 E0C)⟩
    · exact ⟨into_of_mem (hE0 (mem_sup_right hdD)),
        into_of_mem (E.inv_mem (hE0 (mem_sup_right hdD)))⟩
  -- `E' ≤ D`
  have hBCc : ∀ x ∈ closure ({B, C} : Set G), ∀ y ∈ closure ({B, C} : Set G), x * y = y * x := by
    have gens : ∀ x ∈ ({B, C} : Set G), ∀ y ∈ ({B, C} : Set G), x * y = y * x := by
      rintro x (rfl | rfl) y (rfl | rfl) <;> first | rfl | exact hBC | exact hBC.symm
    have s2 : closure ({B, C} : Set G) ≤ centralizer {B, C} := (closure_le _).mpr
      fun x hx => mem_centralizer_iff.mpr fun y hy => gens y hy x hx
    have s3 : closure ({B, C} : Set G) ≤ centralizer (closure ({B, C} : Set G) : Set G) :=
      (closure_le _).mpr fun x hx =>
        mem_centralizer_iff.mpr fun y hy => (mem_centralizer_iff.mp (s2 hy) x hx).symm
    intro x hx y hy
    exact mem_centralizer_iff.mp (s3 hy) x hx
  let π := QuotientGroup.mk' D
  have hπ : ∀ x ∈ E0, ∀ y ∈ E0, π x * π y = π y * π x := by
    have : ∀ x ∈ E0, ∃ x' ∈ closure ({B, C} : Set G), π x = π x' := by
      intro x hx
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup_of_normal_right.mp hx
      refine ⟨u, hu, ?_⟩
      have : π v = 1 := (QuotientGroup.eq_one_iff v).mpr hv
      rw [map_mul, this, mul_one]
    intro x hx y hy
    obtain ⟨x', hx', ex⟩ := this x hx
    obtain ⟨y', hy', ey⟩ := this y hy
    rw [ex, ey, ← map_mul, ← map_mul, hBCc x' hx' y' hy']
  have hπE : ∀ x ∈ E, ∀ y ∈ E, π x * π y = π y * π x := by
    rintro x ⟨k, hk⟩ y ⟨l, hl⟩
    have h := hπ _ (hAE.pow l _ hk) _ (hAE.pow k _ hl)
    have cc : A ^ k * A ^ l = A ^ l * A ^ k := (Commute.pow_pow_self A k l).eq
    have e1 : π (A ^ l * (A ^ k * x * (A ^ k)⁻¹) * (A ^ l)⁻¹) =
        MulAut.conj (π (A ^ l * A ^ k)) (π x) := by
      rw [MulAut.conj_apply, ← map_mul, ← map_inv, ← map_mul]; congr 1; group
    have e2 : π (A ^ k * (A ^ l * y * (A ^ l)⁻¹) * (A ^ k)⁻¹) =
        MulAut.conj (π (A ^ l * A ^ k)) (π y) := by
      rw [← cc, MulAut.conj_apply, ← map_mul, ← map_inv, ← map_mul]; congr 1; group
    rw [e1, e2] at h
    apply (MulAut.conj (π (A ^ l * A ^ k))).injective
    rw [map_mul (MulAut.conj _) (π x), map_mul (MulAut.conj _) (π y)]; exact h
  have hED : ⁅E, E⁆ ≤ D := by
    rw [commutator_le]
    intro x hx y hy
    apply (QuotientGroup.eq_one_iff _).mp
    change π ⁅x, y⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact hπE x hx y hy
  -- `G / E` is generated by the image of `A`
  have htop : E ⊔ zpowers A = ⊤ := by
    rw [eq_top_iff, ← hgen, closure_le]
    have hAz : A ∈ E ⊔ zpowers A := mem_sup_right (mem_zpowers A)
    rintro s (rfl | rfl | rfl | rfl)
    · exact inv_mem hAz
    · exact mem_sup_left (E.inv_mem (hE0 E0B))
    · exact mem_sup_left (E.inv_mem (hE0 E0C))
    · exact mem_sup_left (hE0 (mem_sup_right hdD))
  have h1 : ⁅(⊤ : Subgroup G), ⊤⁆ ≤ E :=
    Subgroup.Normal.commutator_le_of_self_sup_commutative_eq_top htop
  have hDD : ⁅D, D⁆ = ⊥ := by
    rw [eq_bot_iff, commutator_le]
    intro x hx y hy
    exact mem_bot.mpr (commutatorElement_eq_one_iff_mul_comm.mpr (hDc x hx y hy))
  rw [eq_bot_iff, ← hDD]
  exact commutator_mono ((commutator_mono h1 h1).trans hED) ((commutator_mono h1 h1).trans hED)

end Soluble

/-! ## Commutators in nilpotent groups -/

section Nil
variable {G : Type*} [Group G]

/-- `[x, [x, … [x, y]]]`. -/
def iter (x y : G) : ℕ → G
  | 0 => y
  | n + 1 => ⁅x, iter x y n⁆

theorem map_iter {H : Type*} [Group H] (φ : G →* H) (x y : G) (n : ℕ) :
    φ (iter x y n) = iter (φ x) (φ y) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter, map_commutatorElement, ih, iter]

theorem iter_eq_one (h : Group.IsNilpotent G) (x y : G) : ∃ n, iter x y n = 1 := by
  obtain ⟨n, hn⟩ := nilpotent_iff_lowerCentralSeries.mp h
  have key : ∀ k, iter x y k ∈ (⊤ : Subgroup G).lowerCentralSeries k := by
    intro k
    induction k with
    | zero => exact mem_top _
    | succ k ih =>
      rw [lowerCentralSeries_succ, commutator_comm]
      exact commutator_mem_commutator (mem_top x) ih
  exact ⟨n, mem_bot.mp (hn ▸ key n)⟩

end Nil

/-! ## An action on a perfect field, and the lower bounds -/

section Action
variable {K : Type*} [Field K]

/-- `x ↦ v + x` as a permutation of `K`. -/
def shift (v : K) : Equiv.Perm K := Equiv.addLeft v

/-- `x ↦ r x` as a permutation of `K`. -/
def scale (r : K) (hr : r ≠ 0) : Equiv.Perm K := Equiv.mulLeft₀ r hr

theorem shift_apply (v x : K) : shift v x = v + x := rfl
theorem scale_apply (r : K) (hr : r ≠ 0) (x : K) : scale r hr x = r * x := rfl

theorem conj_scale_shift (r v : K) (hr : r ≠ 0) :
    scale r hr * shift v * (scale r hr)⁻¹ = shift (r * v) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext x
  simp only [Equiv.Perm.mul_apply, shift_apply, scale_apply]
  ring

theorem shift_pow (v : K) (n : ℕ) : shift v ^ n = shift (n * v) := by
  induction n with
  | zero => ext x; simp [shift_apply]
  | succ n ih =>
    rw [pow_succ, ih]; ext x
    simp only [Equiv.Perm.mul_apply, shift_apply]; push_cast; ring

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

/-- `x ↦ xᵖ` as a permutation of `K`. -/
noncomputable def frob : Equiv.Perm K := (frobeniusEquiv K p).toEquiv

theorem frob_apply (x : K) : (frob p : Equiv.Perm K) x = x ^ p := rfl

theorem conj_frob_scale (r : K) (hr : r ≠ 0) :
    frob p * scale r hr * (frob p)⁻¹ = scale r hr ^ p := by
  have hp : ∀ n : ℕ, scale r hr ^ n = scale (r ^ n) (pow_ne_zero n hr) := by
    intro n
    induction n with
    | zero => ext x; simp [scale_apply]
    | succ n ih =>
      rw [pow_succ, ih]; ext x
      simp only [Equiv.Perm.mul_apply, scale_apply]; ring
  rw [mul_inv_eq_iff_eq_mul, hp]
  ext x
  simp only [Equiv.Perm.mul_apply, frob_apply, scale_apply, mul_pow]

theorem conj_frob_shift (v : K) : frob p * shift v * (frob p)⁻¹ = shift (v ^ p) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext x
  simp only [Equiv.Perm.mul_apply, frob_apply, shift_apply]
  exact add_pow_char v x p

/-- The permutations `a = (x ↦ xᵖ)⁻¹`, `b = (x ↦ t x)⁻¹`, `c = (x ↦ (t+1) x)⁻¹`, `d = (x ↦ 1 + x)`
satisfy Bludov's relations. -/
theorem perm_relations (t : K) (ht : t ≠ 0) (ht1 : t + 1 ≠ 0) :
    BludovRelations p (frob p : Equiv.Perm K)⁻¹ (scale t ht)⁻¹ (scale (t + 1) ht1)⁻¹ (shift 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rconj, inv_inv, inv_pow, ← conj_frob_scale]; group
  · rw [rconj, inv_inv, inv_pow, ← conj_frob_scale]; group
  · rw [rconj, inv_inv, conj_frob_shift, one_pow]
  · have h : scale t ht * scale (t + 1) ht1 = scale (t + 1) ht1 * scale t ht := by
      ext x; simp only [Equiv.Perm.mul_apply, scale_apply]; ring
    have h2 : Commute (scale t ht) (scale (t + 1) ht1)⁻¹ :=
      (show Commute (scale t ht) (scale (t + 1) ht1) from h).inv_right
    rw [rconj, inv_inv, h2.eq]; group
  · rw [rconj, rconj, inv_inv, inv_inv, conj_scale_shift, conj_scale_shift]
    ext x; simp only [Equiv.Perm.mul_apply, shift_apply]; ring
  · rw [rconj, inv_inv, conj_scale_shift, rcomm]
    have h : shift (1 : K) * shift (t * 1) = shift (t * 1) * shift 1 := by
      ext x; simp only [Equiv.Perm.mul_apply, shift_apply]; ring
    rw [mul_assoc, h]; group
  · rw [shift_pow, CharP.cast_eq_zero, zero_mul]
    ext x; simp [shift_apply]

end Action

/-! ## Relations in the presented group -/

theorem relations_iff {G : Type*} [Group G] (p : ℕ) (a b c d : G) :
    BludovRelations p a b c d ↔ ∀ i, relatorList p a b c d i = 1 := by
  simp only [BludovRelations, relatorList, Fin.forall_fin_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, mul_inv_eq_one, IsEmpty.forall_iff, and_true]

theorem map_relatorList {G H : Type*} [Group G] [Group H] (φ : G →* H) (p : ℕ) (a b c d : G)
    (i : Fin 7) : φ (relatorList p a b c d i) = relatorList p (φ a) (φ b) (φ c) (φ d) i := by
  fin_cases i <;> simp [relatorList, rconj, rcomm]

/-- The generators of Bludov's group: `a, b, c, d = 0, 1, 2, 3`. -/
abbrev gen (p : ℕ) (i : Fin 4) : Bludov p := PresentedGroup.of i

theorem gen_relations (p : ℕ) :
    BludovRelations p (gen p 0) (gen p 1) (gen p 2) (gen p 3) := by
  rw [relations_iff]
  intro i
  have h := map_relatorList (PresentedGroup.mk (relators p)) p (FreeGroup.of 0) (FreeGroup.of 1)
    (FreeGroup.of 2) (FreeGroup.of 3) i
  rw [PresentedGroup.one_of_mem (rels := relators p) ⟨i, rfl⟩] at h
  exact h.symm

theorem gen_closure (p : ℕ) :
    closure ({gen p 0, gen p 1, gen p 2, gen p 3} : Set (Bludov p)) = ⊤ := by
  rw [eq_top_iff, ← PresentedGroup.closure_range_of (relators p), closure_le]
  rintro _ ⟨i, rfl⟩
  apply Subgroup.subset_closure
  fin_cases i <;> simp [gen]

instance finitelyPresented (p : ℕ) : Group.IsFinitelyPresented (Bludov p) := by
  have : Finite (relators p) := Set.finite_range _
  infer_instance

/-- The third derived subgroup is trivial (for every natural number `p`). -/
theorem bludov_derived_three (p : ℕ) : Subgroup.derivedSeries (Bludov p) 3 = ⊥ :=
  derivedSeries_three_eq_bot (gen_relations p) (gen_closure p)

section Lower
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [CharP K p] [PerfectRing K p]

/-- The action of Bludov's group on `K`. -/
noncomputable def act (t : K) (ht : t ≠ 0) (ht1 : t + 1 ≠ 0) : Bludov p →* Equiv.Perm K :=
  PresentedGroup.toGroup (rels := relators p)
    (f := ![(frob p : Equiv.Perm K)⁻¹, (scale t ht)⁻¹, (scale (t + 1) ht1)⁻¹, shift 1]) (by
      rintro _ ⟨i, rfl⟩
      rw [map_relatorList]
      simp only [FreeGroup.lift_apply_of]
      exact (relations_iff p _ _ _ _).mp (perm_relations p t ht ht1) i)

/-- `g` acts as multiplication by a positive power of `t`. -/
def Scales (t : K) (φ : Bludov p →* Equiv.Perm K) (g : Bludov p) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ z, φ g z = t ^ k * z

/-- `g` acts as a nonzero translation. -/
def Shifts (φ : Bludov p →* Equiv.Perm K) (g : Bludov p) : Prop :=
  ∃ v : K, v ≠ 0 ∧ ∀ z, φ g z = v + z

omit hp [Field K] [CharP K p] [PerfectRing K p] in
theorem act_comm (φ : Bludov p →* Equiv.Perm K) (x y : Bludov p) (f : K → K)
    (h : ∀ z, φ x (φ y z) = f (φ y (φ x z))) (z : K) : φ ⁅x, y⁆ z = f z := by
  have e : φ ⁅x, y⁆ * (φ y * φ x) = φ x * φ y := by
    rw [← map_mul, ← map_mul, ← map_mul, commutatorElement_def]; congr 1; group
  obtain ⟨w, rfl⟩ := (φ y * φ x).surjective z
  rw [← Equiv.Perm.mul_apply, e]
  exact h w

omit hp [CharP K p] [PerfectRing K p] in
theorem Scales.comm {t : K} (htp : ∀ n : ℕ, 0 < n → t ^ n ≠ 1) {φ : Bludov p →* Equiv.Perm K}
    {x y : Bludov p} (hx : Scales t φ x) (hy : Shifts φ y) : Shifts φ ⁅x, y⁆ := by
  obtain ⟨k, hk, hx⟩ := hx
  obtain ⟨v, hv, hy⟩ := hy
  refine ⟨(t ^ k - 1) * v, mul_ne_zero (sub_ne_zero.mpr (htp k hk)) hv, act_comm φ x y _ ?_⟩
  intro z; rw [hx, hy, hy, hx]; ring

omit hp [CharP K p] [PerfectRing K p] in
theorem Shifts.ne_one {φ : Bludov p →* Equiv.Perm K} {y : Bludov p} (hy : Shifts φ y) :
    y ≠ 1 := by
  rintro rfl
  obtain ⟨v, hv, h⟩ := hy
  exact hv (by simpa using (h 0).symm)

variable (t : K) (ht : t ≠ 0) (ht1 : t + 1 ≠ 0)

theorem act_a (m : ℕ) (z : K) : act (p := p) t ht ht1 ((gen p 0)⁻¹ ^ m) z = z ^ p ^ m := by
  have h : act (p := p) t ht ht1 (gen p 0)⁻¹ = frob p := by
    rw [map_inv, act, PresentedGroup.toGroup.of]; simp
  rw [map_pow, h]
  induction m generalizing z with
  | zero => simp
  | succ m ih => rw [pow_succ, Equiv.Perm.mul_apply, ih, frob_apply, ← pow_mul, pow_succ']

theorem act_b (m : ℕ) (z : K) : act (p := p) t ht ht1 ((gen p 1)⁻¹ ^ m) z = t ^ m * z := by
  have h : act (p := p) t ht ht1 (gen p 1)⁻¹ = scale t ht := by
    rw [map_inv, act, PresentedGroup.toGroup.of]; simp
  rw [map_pow, h]
  induction m generalizing z with
  | zero => simp
  | succ m ih => rw [pow_succ, Equiv.Perm.mul_apply, ih, scale_apply]; ring

theorem act_d (z : K) : act (p := p) t ht ht1 (gen p 3) z = 1 + z := by
  have h : act (p := p) t ht ht1 (gen p 3) = shift 1 := by
    rw [act, PresentedGroup.toGroup.of]; simp
  rw [h, shift_apply]

/-- `[A^m, B^m]`, `[A^m, [A^m, B^m]]`, … (`A = a⁻¹`, `B = b⁻¹`) are nontrivial scalings. -/
theorem scales_iter {m : ℕ} (hm : 0 < m) (k : ℕ) :
    Scales t (act (p := p) t ht ht1) (iter ((gen p 0)⁻¹ ^ m) ((gen p 1)⁻¹ ^ m) k) := by
  induction k with
  | zero => exact ⟨m, hm, act_b t ht ht1 m⟩
  | succ k ih =>
    obtain ⟨l, hl, h⟩ := ih
    have h1 : 1 < p ^ m := Nat.one_lt_pow hm.ne' hp.out.one_lt
    refine ⟨l * (p ^ m - 1), Nat.mul_pos hl (by omega), act_comm _ _ _ _ ?_⟩
    intro z
    rw [h, act_a, act_a, h, mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
    congr 2
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_lt h1
    rw [hq]; simp only [show 1 + q + 1 - 1 = q + 1 by omega]; ring

variable (htp : ∀ n : ℕ, 0 < n → t ^ n ≠ 1)
include t ht ht1 htp

theorem not_virtuallyMetanilpotent_aux : ¬ VirtuallyMetanilpotent (Bludov p) := by
  rintro ⟨M, hM, N, hNn, hN, hQ⟩
  have key := fun {m : ℕ} (hm : 0 < m) => scales_iter (p := p) t ht ht1 hm
  let L := M.normalCore
  have hLM : L ≤ M := M.normalCore_le
  have hLi : 0 < L.index := Nat.pos_of_ne_zero FiniteIndex.index_ne_zero
  have hA : (gen p 0)⁻¹ ^ L.index ∈ L := L.pow_index_mem _
  have hB : (gen p 1)⁻¹ ^ L.index ∈ L := L.pow_index_mem _
  let A : M := ⟨_, hLM hA⟩
  let B : M := ⟨_, hLM hB⟩
  -- nilpotence of `M / N` puts a nontrivial scaling `x` into `N`
  obtain ⟨k, hk⟩ := iter_eq_one hQ (QuotientGroup.mk' N A) (QuotientGroup.mk' N B)
  let x : M := iter A B k
  have hxN : x ∈ N := (QuotientGroup.eq_one_iff x).mp ((map_iter (QuotientGroup.mk' N) A B k).trans hk)
  have hx : Scales t (act (p := p) t ht ht1) (x : Bludov p) := by
    have : (x : Bludov p) = iter ((gen p 0)⁻¹ ^ L.index) ((gen p 1)⁻¹ ^ L.index) k :=
      map_iter M.subtype A B k
    rw [this]; exact key hLi k
  have hxL : (x : Bludov p) ∈ L := by
    have : ∀ k, ((iter A B k : M) : Bludov p) ∈ L := by
      intro k
      induction k with
      | zero => exact hB
      | succ k ih =>
        exact commutator_le_left L L (commutator_mem_commutator hA ih)
    exact this k
  -- `[x, d]` is a nontrivial translation in `M`, `[x, [x, d]]` one in `N`
  have hd : Shifts (act (p := p) t ht ht1) (gen p 3) := ⟨1, one_ne_zero, act_d t ht ht1⟩
  let y : M := ⟨⁅(x : Bludov p), gen p 3⁆, hLM (commutator_le_left L ⊤
    (commutator_mem_commutator hxL (mem_top _)))⟩
  have hy : Shifts (act (p := p) t ht ht1) (y : Bludov p) := hx.comm htp hd
  let u : N := ⟨x, hxN⟩
  let v : N := ⟨⁅x, y⁆, commutator_le_left N ⊤ (commutator_mem_commutator hxN (mem_top y))⟩
  have hv : Shifts (act (p := p) t ht ht1) ((v : M) : Bludov p) := hx.comm htp hy
  -- repeated commutators with `x` never kill it, so `N` is not nilpotent
  have all : ∀ n, Shifts (act (p := p) t ht ht1) ((iter u v n : N) : M) := by
    intro n
    induction n with
    | zero => exact hv
    | succ n ih => exact hx.comm htp ih
  obtain ⟨n, hn⟩ := iter_eq_one hN u v
  exact (all n).ne_one (by rw [hn]; rfl)

theorem derived_two_ne_bot_aux : Subgroup.derivedSeries (Bludov p) 2 ≠ ⊥ := by
  intro h
  let x := iter ((gen p 0)⁻¹ ^ 1) ((gen p 1)⁻¹ ^ 1) 1
  have hx : Scales t (act (p := p) t ht ht1) x := scales_iter t ht ht1 one_pos 1
  have hd : Shifts (act (p := p) t ht ht1) (gen p 3) := ⟨1, one_ne_zero, act_d t ht ht1⟩
  have hx1 : x ∈ Subgroup.derivedSeries (Bludov p) 1 :=
    commutator_mem_commutator (mem_top _) (mem_top _)
  have hy1 : ⁅x, gen p 3⁆ ∈ Subgroup.derivedSeries (Bludov p) 1 :=
    commutator_mem_commutator (mem_top _) (mem_top _)
  have h2 : ⁅x, ⁅x, gen p 3⁆⁆ ∈ Subgroup.derivedSeries (Bludov p) 2 :=
    commutator_mem_commutator hx1 hy1
  rw [h] at h2
  exact (hx.comm htp (hx.comm htp hd)).ne_one (mem_bot.mp h2)

end Lower

/-! ## A suitable field: the perfect closure of `𝔽_p(X)` -/

theorem exists_field (p : ℕ) [Fact p.Prime] :
    ∃ (K : Type) (_ : Field K) (_ : CharP K p) (_ : PerfectRing K p) (t : K),
      t ≠ 0 ∧ t + 1 ≠ 0 ∧ ∀ n : ℕ, 0 < n → t ^ n ≠ 1 := by
  have : CharP (RatFunc (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p
  let φ := PerfectClosure.of (RatFunc (ZMod p)) p
  have key : ∀ n : ℕ, 0 < n → φ RatFunc.X ^ n ≠ 1 := by
    intro n hn h
    have e : (RatFunc.X : RatFunc (ZMod p)) ^ n = 1 := φ.injective (by rw [map_pow, h, map_one])
    exact (RatFunc.transcendental_X (K := ZMod p)).pow hn (e ▸ isAlgebraic_one)
  refine ⟨PerfectClosure (RatFunc (ZMod p)) p, inferInstance, inferInstance, inferInstance,
    φ RatFunc.X, (map_ne_zero φ).mpr RatFunc.X_ne_zero, ?_, key⟩
  intro h
  exact key 2 two_pos (by rw [eq_neg_of_add_eq_zero_left h]; ring)

/-! ## The theorems -/

/-- **Bludov's example, in full.** For every prime `p` the group
`⟨a, b, c, d | b^a = b^p, c^a = c^p, d^a = d, c^b = c, d^c = d d^b, [d, d^b] = 1, d^p = 1⟩`
is finitely presented, has derived length exactly 3, and no subgroup of finite index in it (normal or
not) is nilpotent-by-nilpotent. -/
theorem bludov (p : ℕ) [Fact p.Prime] :
    Group.IsFinitelyPresented (Bludov p) ∧
      Subgroup.derivedSeries (Bludov p) 3 = ⊥ ∧ Subgroup.derivedSeries (Bludov p) 2 ≠ ⊥ ∧
      ¬ VirtuallyMetanilpotent (Bludov p) := by
  obtain ⟨K, _, _, _, t, ht, ht1, htp⟩ := exists_field p
  exact ⟨finitelyPresented p, bludov_derived_three p, derived_two_ne_bot_aux t ht ht1 htp,
    not_virtuallyMetanilpotent_aux t ht ht1 htp⟩

/-- Both bracketings of "nilpotent-by-nilpotent-by-finite" imply the weakest form. -/
theorem MetanilpotentByFinite.virtually {G : Type*} [Group G] (h : MetanilpotentByFinite G) :
    VirtuallyMetanilpotent G := by
  obtain ⟨M, _, hM, N, hN⟩ := h
  exact ⟨M, hM, N, hN⟩

theorem NilpotentByNilpotentByFinite.virtually {G : Type*} [Group G]
    (h : NilpotentByNilpotentByFinite G) : VirtuallyMetanilpotent G := by
  obtain ⟨N, hNn, hN, M, _, hM, hMn⟩ := h
  let π := QuotientGroup.mk' N
  refine ⟨M.comap π, ⟨?_⟩, N.subgroupOf (M.comap π), inferInstance, ?_, ?_⟩
  · rw [index_comap_of_surjective _ (QuotientGroup.mk'_surjective N)]; exact hM.index_ne_zero
  · have hle : N ≤ M.comap π := fun x hx => by
      have : π x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
      simp [mem_comap, this]
    exact Group.nilpotent_of_mulEquiv (subgroupOfEquivOfLe hle).symm
  · let f : M.comap π →* M := (π.comp (M.comap π).subtype).codRestrict M fun x => x.2
    have hf : f.ker = N.subgroupOf (M.comap π) := by
      ext x
      rw [MonoidHom.mem_ker, mem_subgroupOf, ← QuotientGroup.eq_one_iff (N := N)]
      exact Subtype.ext_iff
    have hinj := QuotientGroup.kerLift_injective f
    have : Group.IsNilpotent (M.comap π ⧸ f.ker) :=
      Subgroup.isNilpotent_of_ker_le_center (QuotientGroup.kerLift f)
        (((MonoidHom.ker_eq_bot_iff _).mpr hinj).le.trans bot_le)
    exact Group.nilpotent_of_mulEquiv (QuotientGroup.quotientMulEquivOfEq hf)

/-- **Kourovka 16.35, answer no**, with either bracketing of the property, and already among groups
of derived length 3. -/
theorem kourovka_16_35 :
    (¬ ∀ (G : Type) [Group G], Group.IsFinitelyPresented G → Group.IsSolvable G →
        MetanilpotentByFinite G) ∧
    (¬ ∀ (G : Type) [Group G], Group.IsFinitelyPresented G → Group.IsSolvable G →
        NilpotentByNilpotentByFinite G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨h1, h2, -, h4⟩ := bludov 2
  exact ⟨fun h => h4 (h _ h1 ⟨3, h2⟩).virtually, fun h => h4 (h _ h1 ⟨3, h2⟩).virtually⟩

end Kourovka1635

#print axioms Kourovka1635.bludov
#print axioms Kourovka1635.kourovka_16_35
