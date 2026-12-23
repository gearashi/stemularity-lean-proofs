/-
  TheoremDB P2602 / STEMularity number 064.
  The multiplicative complexity of the six-input threshold-at-least-three function is 4.

  Model.  Bits are elements of `ZMod 2`; XOR is `+` and AND is `*`.  A circuit over the basis
  {AND, XOR, 1} is a straight-line program: wires 0..5 are the inputs x₁..x₆, gate number t
  (counted from 0) produces wire 6 + t from earlier wires, and one wire is the output.  Fan-out is
  unrestricted.  The multiplicative complexity is the least number of AND gates of such a circuit.

  Upper bound: an explicit well-formed circuit with 4 AND gates (TheoremDB record R1774), checked
  on all 64 inputs.
  Lower bound (own argument, for every program, well-formed or not):
    * Schnorr's degree bound, proved semantically: a function computed with k AND gates has all
      (k+2)-fold discrete derivatives zero ("degree ≤ k+1").  Proof by eliminating the first AND
      gate a·b: on {a = 0} the gate is 0, on {a = 1} it equals b, and f = (1+a)·f₀ + a·f₁.
    * One more elimination: with 3 AND gates, the threshold function would agree on an affine
      hyperplane {ℓ·x = c} with a function of degree ≤ 3.  But for every linear form ℓ there are
      four directions in ker ℓ along which the fourth derivative of the threshold function is 1
      (table `witTable`, checked by `decide`).
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Data.List.GetD

@[expose] public section

namespace Threshold63

abbrev F := ZMod 2

/-! ## Discrete derivatives and degree -/

section Degree

variable {V : Type} [AddCommGroup V]

/-- The discrete derivative of `f` in direction `a`. -/
def Δ (a : V) (f : V → F) : V → F := fun x => f (x + a) - f x

/-- `LeDeg d f`: all (d+1)-fold discrete derivatives of `f` vanish, i.e. `f` has degree ≤ d. -/
def LeDeg : ℕ → (V → F) → Prop
  | 0, f => ∃ c, ∀ x, f x = c
  | d + 1, f => ∀ a, LeDeg d (Δ a f)

lemma Δ_add (a : V) (f g : V → F) : Δ a (f + g) = Δ a f + Δ a g := by
  funext x; simp only [Δ, Pi.add_apply]; ring

lemma Δ_smul (a : V) (c : F) (f : V → F) : Δ a (c • f) = c • Δ a f := by
  funext x; simp only [Δ, Pi.smul_apply, smul_eq_mul]; ring

lemma Δ_zero (a : V) : Δ a (0 : V → F) = 0 := by
  funext x; simp [Δ]

lemma Δ_mul (a : V) (f g : V → F) :
    Δ a (f * g) = Δ a f * (fun x => g (x + a)) + f * Δ a g := by
  funext x; simp only [Δ, Pi.mul_apply, Pi.add_apply]; ring

lemma LeDeg.zero_fun : ∀ d, LeDeg d (0 : V → F)
  | 0 => ⟨0, fun _ => rfl⟩
  | d + 1 => fun a => by rw [Δ_zero]; exact LeDeg.zero_fun d

lemma LeDeg.add : ∀ d {f g : V → F}, LeDeg d f → LeDeg d g → LeDeg d (f + g)
  | 0, _, _, ⟨c, hc⟩, ⟨e, he⟩ => ⟨c + e, fun x => by simp [hc x, he x]⟩
  | d + 1, f, g, hf, hg => fun a => by rw [Δ_add]; exact LeDeg.add d (hf a) (hg a)

lemma LeDeg.smul : ∀ d (c : F) {f : V → F}, LeDeg d f → LeDeg d (c • f)
  | 0, c, _, ⟨e, he⟩ => ⟨c * e, fun x => by simp [he x]⟩
  | d + 1, c, f, hf => fun a => by rw [Δ_smul]; exact LeDeg.smul d c (hf a)

lemma LeDeg.const (c : F) : LeDeg 0 (fun _ : V => c) := ⟨c, fun _ => rfl⟩

lemma LeDeg.succ : ∀ d {f : V → F}, LeDeg d f → LeDeg (d + 1) f
  | 0, f, ⟨c, hc⟩ => fun a => ⟨0, fun x => by simp [Δ, hc]⟩
  | d + 1, _, hf => fun a => LeDeg.succ d (hf a)

lemma LeDeg.mono {d e : ℕ} (h : d ≤ e) {f : V → F} (hf : LeDeg d f) : LeDeg e f := by
  induction h with
  | refl => exact hf
  | step _ ih => exact LeDeg.succ _ ih

lemma LeDeg.translate : ∀ d (a : V) {f : V → F}, LeDeg d f → LeDeg d (fun x => f (x + a))
  | 0, a, _, ⟨c, hc⟩ => ⟨c, fun x => hc _⟩
  | d + 1, a, f, hf => fun b => by
      have : Δ b (fun x => f (x + a)) = fun x => Δ b f (x + a) := by
        funext x; simp only [Δ, add_right_comm]
      rw [this]; exact LeDeg.translate d a (hf b)

/-- Degrees add under multiplication. -/
lemma LeDeg.mul : ∀ p q {f g : V → F}, LeDeg p f → LeDeg q g → LeDeg (p + q) (f * g)
  | 0, q, f, g, ⟨c, hc⟩, hg => by
      have : f * g = c • g := by funext x; simp [hc x]
      rw [this, Nat.zero_add]; exact LeDeg.smul q c hg
  | p + 1, 0, f, g, hf, ⟨c, hc⟩ => by
      have : f * g = c • f := by funext x; simp [hc x, mul_comm]
      rw [this, Nat.add_zero]; exact LeDeg.smul _ c hf
  | p + 1, q + 1, f, g, hf, hg => by
      show ∀ a, LeDeg (p + 1 + q) (Δ a (f * g))
      intro a
      rw [Δ_mul]
      refine LeDeg.add _ ?_ ?_
      · have h1 := LeDeg.mul p (q + 1) (hf a) (LeDeg.translate (q + 1) a hg)
        rwa [show p + (q + 1) = p + 1 + q by omega] at h1
      · exact LeDeg.mul (p + 1) q hf (hg a)

/-- The functions of degree ≤ d form a submodule. -/
def degSub (d : ℕ) : Submodule F (V → F) where
  carrier := {f | LeDeg d f}
  add_mem' := fun hf hg => LeDeg.add d hf hg
  zero_mem' := LeDeg.zero_fun d
  smul_mem' := fun c _ hf => LeDeg.smul d c hf

/-- If `f` and `g` agree on a set closed under `· + a`, so do their derivatives in direction `a`. -/
lemma Δ_agree {S : Set V} {a : V} (hS : ∀ x ∈ S, x + a ∈ S) {f g : V → F}
    (h : ∀ x ∈ S, f x = g x) : ∀ x ∈ S, Δ a f x = Δ a g x := by
  intro x hx; simp only [Δ, h x hx, h _ (hS x hx)]

lemma LeDeg.three_D4 {g : V → F} (hg : LeDeg 3 g) (d₁ d₂ d₃ d₄ : V) (x : V) :
    Δ d₄ (Δ d₃ (Δ d₂ (Δ d₁ g))) x = 0 := by
  obtain ⟨c, hc⟩ := hg d₁ d₂ d₃
  simp only [Δ] at hc ⊢
  rw [hc, hc]; ring

end Degree

/-! ## Computing with a given number of AND gates (XOR and constants free) -/

section MCSem

variable {V : Type}

/-- `MCle k B f`: starting from the free functions `B`, `f` can be reached with at most `k`
AND gates; each AND gate multiplies two functions already available and adds its product to the
available (XOR-closed) set. -/
inductive MCle : ℕ → Submodule F (V → F) → (V → F) → Prop
  | base {k : ℕ} {B : Submodule F (V → F)} {f : V → F} : f ∈ B → MCle k B f
  | step {k : ℕ} {B : Submodule F (V → F)} {f : V → F} (a b : V → F) :
      a ∈ B → b ∈ B → MCle k (B ⊔ Submodule.span F {a * b}) f → MCle (k + 1) B f

lemma MCle.mono {k : ℕ} {B : Submodule F (V → F)} {f : V → F} (h : MCle k B f) :
    ∀ {k'}, k ≤ k' → MCle k' B f := by
  induction h with
  | base hf => intro k' _; exact MCle.base hf
  | step a b ha hb _ ih =>
      intro k' hk
      obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
      exact MCle.step a b ha hb (ih (by omega))

/-- Transport along a mask `e`: if every function of `C` agrees on `{e = 1}` with one of `B`,
then whatever is reachable from `C` with `k` AND gates agrees on `{e = 1}` with something
reachable from `B` with `k` AND gates. -/
lemma MCle.transport {k : ℕ} {C : Submodule F (V → F)} {f : V → F} (h : MCle k C f) (e : V → F) :
    ∀ (B : Submodule F (V → F)), (∀ c ∈ C, ∃ u ∈ B, e * c = e * u) →
      ∃ f', MCle k B f' ∧ e * f = e * f' := by
  induction h with
  | base hf =>
      intro B hCB
      obtain ⟨u, hu, he⟩ := hCB _ hf
      exact ⟨u, MCle.base hu, he⟩
  | @step k C f a b ha hb _ ih =>
      intro B hCB
      obtain ⟨ua, hua, hea⟩ := hCB a ha
      obtain ⟨ub, hub, heb⟩ := hCB b hb
      obtain ⟨f', hf', hef⟩ := ih (B ⊔ Submodule.span F {ua * ub}) (by
        intro c hc
        obtain ⟨c₁, hc₁, z, hz, rfl⟩ := Submodule.mem_sup.mp hc
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
        obtain ⟨u₁, hu₁, he₁⟩ := hCB c₁ hc₁
        refine ⟨u₁ + t • (ua * ub),
          Submodule.add_mem _ (Submodule.mem_sup_left hu₁)
            (Submodule.mem_sup_right (Submodule.smul_mem _ t (Submodule.mem_span_singleton_self _))), ?_⟩
        funext x
        have h1 := congrFun he₁ x
        have h2 := congrFun hea x
        have h3 := congrFun heb x
        simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 ⊢
        have key : ∀ s p p' t q q' r r' : F, s * p = s * p' → s * q = s * q' → s * r = s * r' →
            s * (p + t * (q * r)) = s * (p' + t * (q' * r')) := by decide
        exact key _ _ _ _ _ _ _ _ h1 h2 h3)
      exact ⟨f', MCle.step ua ub hua hub hf', hef⟩

/-- First-gate elimination: with first gate `a * b`, on `{a = 1}` it is `b`, on `{a = 0}` it is `0`. -/
lemma MCle.eliminate {k : ℕ} {B : Submodule F (V → F)} {f a b : V → F} (hb : b ∈ B)
    (h : MCle k (B ⊔ Submodule.span F {a * b}) f) :
    (∃ f₀, MCle k B f₀ ∧ (1 + a) * f = (1 + a) * f₀) ∧ (∃ f₁, MCle k B f₁ ∧ a * f = a * f₁) := by
  constructor
  · refine h.transport (1 + a) B ?_
    intro c hc
    obtain ⟨c₁, hc₁, z, hz, rfl⟩ := Submodule.mem_sup.mp hc
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
    refine ⟨c₁, hc₁, ?_⟩
    funext x
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
    have key : ∀ s t r u : F, (1 + s) * (u + t * (s * r)) = (1 + s) * u := by decide
    exact key _ _ _ _
  · refine h.transport a B ?_
    intro c hc
    obtain ⟨c₁, hc₁, z, hz, rfl⟩ := Submodule.mem_sup.mp hc
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
    refine ⟨c₁ + t • b, Submodule.add_mem _ hc₁ (Submodule.smul_mem _ t hb), ?_⟩
    funext x
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have key : ∀ s t r u : F, s * (u + t * (s * r)) = s * (u + t * r) := by decide
    exact key _ _ _ _

lemma split_mask (a f f₀ f₁ : V → F) (h₀ : (1 + a) * f = (1 + a) * f₀) (h₁ : a * f = a * f₁) :
    f = (1 + a) * f₀ + a * f₁ := by
  funext x
  have e0 := congrFun h₀ x
  have e1 := congrFun h₁ x
  simp only [Pi.mul_apply, Pi.add_apply, Pi.one_apply] at e0 e1 ⊢
  have key : ∀ s y : F, y = (1 + s) * y + s * y := by decide
  rw [key (a x) (f x), e0, e1]

/-- Schnorr's degree bound: k AND gates over affine free functions give degree ≤ k + 1. -/
theorem degree_bound [AddCommGroup V] : ∀ (k : ℕ) {B : Submodule F (V → F)} {f : V → F},
    B ≤ degSub 1 → MCle k B f → LeDeg (k + 1) f
  | k, B, f, hB, .base hf => LeDeg.mono (by omega) (hB hf)
  | k + 1, B, f, hB, .step a b ha hb h => by
      obtain ⟨⟨f₀, h₀, e₀⟩, ⟨f₁, h₁, e₁⟩⟩ := MCle.eliminate hb h
      rw [split_mask a f f₀ f₁ e₀ e₁]
      have ha1 : LeDeg 1 a := hB ha
      have h1a : LeDeg 1 (1 + a) :=
        LeDeg.add 1 (LeDeg.succ 0 (LeDeg.const 1)) ha1
      have d₀ := LeDeg.mul 1 (k + 1) h1a (degree_bound k hB h₀)
      have d₁ := LeDeg.mul 1 (k + 1) ha1 (degree_bound k hB h₁)
      rw [show 1 + (k + 1) = k + 1 + 1 by omega] at d₀ d₁
      exact LeDeg.add _ d₀ d₁

end MCSem

/-! ## Six inputs: affine functions, the threshold function and the finite check -/

abbrev Vec := Fin 6 → F

/-- The linear form `ℓ · x`. -/
def lin (ℓ x : Vec) : F := ∑ i, ℓ i * x i

lemma lin_add (ℓ x y : Vec) : lin ℓ (x + y) = lin ℓ x + lin ℓ y := by
  simp [lin, mul_add, Finset.sum_add_distrib]

lemma lin_zero (ℓ : Vec) : lin ℓ 0 = 0 := by simp [lin]

/-- The coordinate function `x ↦ xᵢ`. -/
def coord (i : Fin 6) : Vec → F := fun x => x i

/-- Free functions: the constant 1 and the inputs, closed under XOR (the affine functions). -/
def B₀ : Submodule F (Vec → F) := Submodule.span F (insert 1 (Set.range coord))

lemma one_mem_B₀ : (1 : Vec → F) ∈ B₀ := Submodule.subset_span (Set.mem_insert _ _)

lemma coord_mem_B₀ (i : Fin 6) : coord i ∈ B₀ :=
  Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

lemma B₀_le : B₀ ≤ degSub 1 := by
  rw [B₀, Submodule.span_le]
  rintro f (rfl | ⟨i, rfl⟩)
  · exact LeDeg.succ 0 (LeDeg.const 1)
  · intro a; exact ⟨a i, fun x => by simp [Δ, coord]⟩

lemma affine_of_mem_B₀ {a : Vec → F} (ha : a ∈ B₀) : ∃ (c : F) (ℓ : Vec), ∀ x, a x = c + lin ℓ x := by
  induction ha using Submodule.span_induction with
  | mem f hf =>
      rcases hf with rfl | ⟨i, rfl⟩
      · exact ⟨1, 0, fun x => by simp [lin]⟩
      · refine ⟨0, Pi.single i 1, fun x => ?_⟩
        simp [lin, coord, Pi.single_apply]
  | zero => exact ⟨0, 0, fun x => by simp [lin]⟩
  | add f g _ _ hf hg =>
      obtain ⟨c, ℓ, h⟩ := hf
      obtain ⟨c', ℓ', h'⟩ := hg
      refine ⟨c + c', ℓ + ℓ', fun x => ?_⟩
      simp only [Pi.add_apply, h, h', lin, add_mul, Finset.sum_add_distrib]; ring
  | smul t f _ hf =>
      obtain ⟨c, ℓ, h⟩ := hf
      refine ⟨t * c, t • ℓ, fun x => ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, h, lin, mul_add, Finset.mul_sum, mul_assoc]

/-- The six-input threshold-at-least-three function. -/
def thr (x : Vec) : F := if 3 ≤ (Finset.univ.filter fun i => x i = 1).card then 1 else 0

/-- The vector whose coordinate i is bit i of `n`. -/
def vecOfNat (n : ℕ) : Vec := fun i => if n.testBit i.val then 1 else 0

/-- The index of a linear form in `witTable`. -/
def code (ℓ : Vec) : ℕ :=
  (ℓ 0).val + 2 * (ℓ 1).val + 4 * (ℓ 2).val + 8 * (ℓ 3).val + 16 * (ℓ 4).val + 32 * (ℓ 5).val

def witTable : List (List ℕ) :=
  [[1, 2, 4, 8],
   [2, 4, 8, 16],
   [1, 4, 8, 16],
   [4, 8, 16, 32],
   [1, 2, 8, 16],
   [2, 8, 16, 32],
   [1, 8, 16, 32],
   [3, 5, 8, 16],
   [1, 2, 4, 16],
   [2, 4, 16, 32],
   [1, 4, 16, 32],
   [3, 4, 9, 16],
   [1, 2, 16, 32],
   [2, 5, 9, 16],
   [1, 6, 10, 16],
   [3, 5, 16, 32],
   [1, 2, 4, 8],
   [2, 4, 8, 32],
   [1, 4, 8, 32],
   [3, 4, 8, 17],
   [1, 2, 8, 32],
   [2, 5, 8, 17],
   [1, 6, 8, 18],
   [3, 5, 8, 32],
   [1, 2, 4, 32],
   [2, 4, 9, 17],
   [1, 4, 10, 18],
   [3, 4, 9, 32],
   [1, 2, 12, 20],
   [2, 5, 9, 32],
   [1, 6, 10, 32],
   [3, 5, 9, 17],
   [1, 2, 4, 8],
   [2, 4, 8, 16],
   [1, 4, 8, 16],
   [3, 4, 8, 33],
   [1, 2, 8, 16],
   [2, 5, 8, 33],
   [1, 6, 8, 34],
   [3, 5, 8, 16],
   [1, 2, 4, 16],
   [2, 4, 9, 33],
   [1, 4, 10, 34],
   [3, 4, 9, 16],
   [1, 2, 12, 36],
   [2, 5, 9, 16],
   [1, 6, 10, 16],
   [3, 5, 9, 33],
   [1, 2, 4, 8],
   [2, 4, 17, 33],
   [1, 4, 18, 34],
   [3, 4, 8, 17],
   [1, 2, 20, 36],
   [2, 5, 8, 17],
   [1, 6, 8, 18],
   [3, 5, 17, 33],
   [1, 2, 24, 40],
   [2, 4, 9, 17],
   [1, 4, 10, 18],
   [3, 9, 17, 33],
   [1, 2, 12, 20],
   [5, 9, 17, 33],
   [6, 10, 18, 34],
   [3, 5, 9, 17]]


/-- Four directions for the linear form `ℓ`. -/
def wit (ℓ : Vec) (j : ℕ) : Vec := vecOfNat (((witTable.getD (code ℓ) []).getD j 0))

/-- The finite check: for every linear form ℓ, the four directions lie in ker ℓ and the fourth
derivative of `thr` along them at 0 is nonzero. -/
lemma witness_check : ∀ l₀ l₁ l₂ l₃ l₄ l₅ : F,
    (∀ j : Fin 4, lin ![l₀, l₁, l₂, l₃, l₄, l₅] (wit ![l₀, l₁, l₂, l₃, l₄, l₅] j) = 0) ∧
    Δ (wit ![l₀, l₁, l₂, l₃, l₄, l₅] 3) (Δ (wit ![l₀, l₁, l₂, l₃, l₄, l₅] 2)
      (Δ (wit ![l₀, l₁, l₂, l₃, l₄, l₅] 1) (Δ (wit ![l₀, l₁, l₂, l₃, l₄, l₅] 0) thr))) 0 ≠ 0 := by
  decide +kernel

lemma eta6 (ℓ : Vec) : ℓ = ![ℓ 0, ℓ 1, ℓ 2, ℓ 3, ℓ 4, ℓ 5] := by
  funext i; fin_cases i <;> rfl

lemma witness (ℓ : Vec) : ∃ d₁ d₂ d₃ d₄ : Vec,
    lin ℓ d₁ = 0 ∧ lin ℓ d₂ = 0 ∧ lin ℓ d₃ = 0 ∧ lin ℓ d₄ = 0 ∧
    Δ d₄ (Δ d₃ (Δ d₂ (Δ d₁ thr))) 0 ≠ 0 := by
  obtain ⟨h1, h2⟩ := witness_check (ℓ 0) (ℓ 1) (ℓ 2) (ℓ 3) (ℓ 4) (ℓ 5)
  rw [← eta6 ℓ] at h1 h2
  exact ⟨_, _, _, _, h1 0, h1 1, h1 2, h1 3, h2⟩

/-- `thr` cannot be reached from the affine functions with three AND gates. -/
theorem not_MCle_three : ¬ MCle 3 B₀ thr := by
  intro h
  -- thr has degree exactly 4, and on every affine hyperplane it still has degree 4
  cases h with
  | base hf =>
      obtain ⟨d₁, d₂, d₃, d₄, -, -, -, -, hne⟩ := witness 0
      exact hne (LeDeg.three_D4 (LeDeg.mono (by omega) (B₀_le hf)) _ _ _ _ _)
  | step a b ha hb h =>
      obtain ⟨⟨f₀, h₀, e₀⟩, ⟨f₁, h₁, e₁⟩⟩ := MCle.eliminate hb h
      have g₀ : LeDeg 3 f₀ := degree_bound 2 B₀_le h₀
      have g₁ : LeDeg 3 f₁ := degree_bound 2 B₀_le h₁
      obtain ⟨c, ℓ, hac⟩ := affine_of_mem_B₀ ha
      obtain ⟨d₁, d₂, d₃, d₄, k₁, k₂, k₃, k₄, hne⟩ := witness ℓ
      let S : Set Vec := {x | lin ℓ x = 0}
      have hS : ∀ d, lin ℓ d = 0 → ∀ x ∈ S, x + d ∈ S := by
        intro d hd x hx
        simp only [S, Set.mem_ofPred_eq, lin_add] at hx ⊢
        rw [hx, hd, add_zero]
      have h0S : (0 : Vec) ∈ S := lin_zero ℓ
      -- on S the mask a is the constant c, so thr agrees there with f₀ (c = 0) or f₁ (c = 1)
      obtain ⟨g, hg, hagree⟩ : ∃ g, LeDeg 3 g ∧ ∀ x ∈ S, thr x = g x := by
        have hc : ∀ t : F, t = 0 ∨ t = 1 := by decide
        rcases hc c with rfl | rfl
        · refine ⟨f₀, g₀, fun x hx => ?_⟩
          have e := congrFun e₀ x
          simp only [Pi.mul_apply, Pi.add_apply, Pi.one_apply, hac x,
            show lin ℓ x = 0 from hx] at e
          simpa using e
        · refine ⟨f₁, g₁, fun x hx => ?_⟩
          have e := congrFun e₁ x
          simp only [Pi.mul_apply, hac x, show lin ℓ x = 0 from hx] at e
          simpa using e
      have A1 := Δ_agree (hS d₁ k₁) hagree
      have A2 := Δ_agree (hS d₂ k₂) A1
      have A3 := Δ_agree (hS d₃ k₃) A2
      have A4 := Δ_agree (hS d₄ k₄) A3
      exact hne ((A4 0 h0S).trans (LeDeg.three_D4 hg _ _ _ _ _))

/-! ## Circuits over {AND, XOR, 1} -/

/-- A gate: the constant 1, or XOR / AND of two earlier wires (given by their indices). -/
inductive Gate where
  | one : Gate
  | xor (i j : ℕ) : Gate
  | and (i j : ℕ) : Gate
  deriving DecidableEq, Repr

def Gate.isAnd : Gate → Bool
  | .and _ _ => true
  | _ => false

/-- The value of a gate, given the values of the wires so far (a missing wire reads as 0). -/
def Gate.eval {R : Type} [CommRing R] (ws : List R) : Gate → R
  | .one => 1
  | .xor i j => ws.getD i 0 + ws.getD j 0
  | .and i j => ws.getD i 0 * ws.getD j 0

/-- Run a program: append the value of each gate to the list of wire values. -/
def run {R : Type} [CommRing R] (ws : List R) : List Gate → List R
  | [] => ws
  | g :: p => run (ws ++ [g.eval ws]) p

structure Circuit where
  gates : List Gate
  out : ℕ

/-- Gate number t may only read wires 0 .. 6 + t - 1, and the output wire exists. -/
def Gate.reads (n : ℕ) : Gate → Prop
  | .one => True
  | .xor i j => i < n ∧ j < n
  | .and i j => i < n ∧ j < n

instance (n : ℕ) (g : Gate) : Decidable (g.reads n) := by
  cases g <;> unfold Gate.reads <;> infer_instance

def Circuit.WellFormed (c : Circuit) : Prop :=
  (∀ t (h : t < c.gates.length), (c.gates[t]'h).reads (6 + t)) ∧ c.out < 6 + c.gates.length

instance (c : Circuit) : Decidable c.WellFormed := by unfold Circuit.WellFormed; infer_instance

def Circuit.andCount (c : Circuit) : ℕ := c.gates.countP Gate.isAnd

/-- The circuit computes `f`: on every input x, the output wire carries f x. -/
def Circuit.Computes (c : Circuit) (f : Vec → F) : Prop :=
  ∀ x : Vec, (run (List.ofFn x) c.gates).getD c.out 0 = f x

/-! ### Upper bound: four AND gates (TheoremDB record R1774) -/

def circuit4 : Circuit where
  gates := [.one, .xor 6 2, .and 7 3, .xor 6 1, .xor 9 2, .xor 10 3, .xor 2 3, .xor 12 4, .and 11 13, .xor 6 0, .xor 15 1, .xor 16 2, .xor 17 3, .xor 18 4, .xor 15 5, .and 19 20, .xor 6 1, .xor 22 3, .xor 23 4, .xor 24 8, .xor 25 21, .xor 7 3, .xor 27 4, .xor 28 14, .xor 29 21, .and 26 30, .xor 11 4, .xor 32 21, .xor 33 31]
  out := 34

lemma circuit4_wf : circuit4.WellFormed := by decide

lemma circuit4_andCount : circuit4.andCount = 4 := by decide

lemma circuit4_check : ∀ x₀ x₁ x₂ x₃ x₄ x₅ : F,
    (run (List.ofFn ![x₀, x₁, x₂, x₃, x₄, x₅]) circuit4.gates).getD circuit4.out 0 =
      thr ![x₀, x₁, x₂, x₃, x₄, x₅] := by
  decide +kernel

lemma circuit4_computes : circuit4.Computes thr := by
  intro x
  rw [eta6 x]
  exact circuit4_check _ _ _ _ _ _

/-! ### Lower bound: every program computing thr has at least four AND gates -/

lemma getD_map_hom {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (ws : List R) (i : ℕ) : (ws.map φ).getD i 0 = φ (ws.getD i 0) := by
  have := List.getD_map ws (0 : R) (n := i) φ
  rwa [map_zero] at this

lemma run_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) :
    ∀ (p : List Gate) (ws : List R), run (ws.map φ) p = (run ws p).map φ
  | [], ws => rfl
  | g :: p, ws => by
      have hg : g.eval (ws.map φ) = φ (g.eval ws) := by
        cases g <;> simp only [Gate.eval, getD_map_hom, map_add, map_mul, map_one]
      simp only [run, hg]
      rw [← List.map_singleton (f := φ), ← List.map_append]
      exact run_map φ p _

lemma getD_mem_or {R : Type} [Zero R] (l : List R) (i : ℕ) : l.getD i 0 ∈ l ∨ l.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => right; rfl
  | some w => left; exact List.mem_of_getElem? h

/-- Every wire of a program with k AND gates is reachable with k AND gates from the free
functions, provided the starting wires are free and 1 is free. -/
lemma wires_MCle : ∀ (p : List Gate) (ws : List (Vec → F)) (B : Submodule F (Vec → F)),
    (∀ w ∈ ws, w ∈ B) → (1 : Vec → F) ∈ B → ∀ w ∈ run ws p, MCle (p.countP Gate.isAnd) B w
  | [], ws, B, hws, _ => fun w hw => MCle.base (hws w hw)
  | g :: p, ws, B, hws, h1 => by
      have hget : ∀ i, ws.getD i 0 ∈ B := fun i => by
        rcases getD_mem_or ws i with h | h
        · exact hws _ h
        · rw [h]; exact Submodule.zero_mem _
      cases g with
      | one =>
          intro w hw
          have := wires_MCle p (ws ++ [1]) B (by
            intro w hw; rcases List.mem_append.mp hw with h | h
            · exact hws w h
            · rw [List.mem_singleton.mp h]; exact h1) h1 w hw
          simpa [Gate.isAnd] using this
      | xor i j =>
          intro w hw
          have := wires_MCle p (ws ++ [ws.getD i 0 + ws.getD j 0]) B (by
            intro w hw; rcases List.mem_append.mp hw with h | h
            · exact hws w h
            · rw [List.mem_singleton.mp h]; exact Submodule.add_mem _ (hget i) (hget j)) h1 w hw
          simpa [Gate.isAnd] using this
      | and i j =>
          intro w hw
          let B' := B ⊔ Submodule.span F {ws.getD i 0 * ws.getD j 0}
          have := wires_MCle p (ws ++ [ws.getD i 0 * ws.getD j 0]) B' (by
            intro w hw; rcases List.mem_append.mp hw with h | h
            · exact Submodule.mem_sup_left (hws w h)
            · rw [List.mem_singleton.mp h]
              exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
            (Submodule.mem_sup_left h1) w hw
          have e : (Gate.and i j :: p).countP Gate.isAnd = p.countP Gate.isAnd + 1 := by
            rw [List.countP_cons]; rfl
          rw [e]
          exact MCle.step _ _ (hget i) (hget j) this

theorem four_le_andCount (c : Circuit) (hc : c.Computes thr) : 4 ≤ c.andCount := by
  by_contra hlt
  push Not at hlt
  -- the output wire, as a function of the inputs
  let ins : List (Vec → F) := List.ofFn coord
  have hout : (run ins c.gates).getD c.out 0 = thr := by
    funext x
    have hx := hc x
    have hm := run_map (Pi.evalRingHom (fun _ : Vec => F) x) c.gates ins
    have hins : ins.map (Pi.evalRingHom (fun _ : Vec => F) x) = List.ofFn x := by
      simp [ins, coord]
    rw [hins] at hm
    rw [hm] at hx
    rw [getD_map_hom] at hx
    exact hx
  have hmc : MCle c.andCount B₀ ((run ins c.gates).getD c.out 0) := by
    rcases getD_mem_or (run ins c.gates) c.out with h | h
    · exact wires_MCle c.gates ins B₀ (by
        intro w hw
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
        exact coord_mem_B₀ i) one_mem_B₀ _ h
    · rw [h]; exact MCle.base (Submodule.zero_mem _)
  rw [hout] at hmc
  exact not_MCle_three (hmc.mono (by omega))

/-- **TheoremDB P2602.** Over the basis {AND, XOR, 1} (XOR and constants free, AND gates counted),
the least number of AND gates of a circuit computing the six-input threshold-at-least-three
function is 4. -/
theorem theoremdb_P2602 :
    IsLeast {k | ∃ c : Circuit, c.WellFormed ∧ c.Computes thr ∧ c.andCount = k} 4 :=
  ⟨⟨circuit4, circuit4_wf, circuit4_computes, circuit4_andCount⟩,
    fun _ ⟨c, _, hc, hk⟩ => hk ▸ four_le_andCount c hc⟩

end Threshold63
