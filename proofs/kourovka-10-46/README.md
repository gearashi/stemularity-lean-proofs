# kourovka-10-46

**Problem.** Kourovka Notebook 10.46 ([arXiv:1401.0300v51](https://arxiv.org/abs/1401.0300v51)).

**In short.** Over an associative ring, can one always find two transvections whose double commutator with a given matrix is unipotent?

**Answer.** No for noncommutative rings, every n ≥ 2; yes for commutative rings, n ≥ 3.

**Earlier and related work.** K. Muliarchyk (preprint, 2026) and I. Chinyere, [arXiv:2609.17006](https://arxiv.org/abs/2609.17006). The proof here goes a different way. Google DeepMind has a separate Lean proof in [formal-papers-2026](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2609.17006), and [atlas-lean](https://github.com/facebookresearch/atlas-lean) has the case of elementary transvections.

## Main theorems

`Kourovka1046.problem_10_46_false` in [`Kourovka1046/Main.lean`](Kourovka1046/Main.lean)

```lean
theorem problem_10_46_false : ¬ Problem_10_46
```

`Kourovka1046.exists_counterexample'` in [`Kourovka1046/Main.lean`](Kourovka1046/Main.lean)

```lean
theorem exists_counterexample' (n : ℕ) (hn : 2 ≤ n) :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R) (σ : GL (Fin n) R),
      ∀ τ₁ τ₂ : GL (Fin n) R, IsTransvection τ₁ → IsTransvection τ₂ →
        ¬ IsUnipotent ((σ⁻¹ * τ₁⁻¹ * σ * τ₁)⁻¹ * τ₂⁻¹ * (σ⁻¹ * τ₁⁻¹ * σ * τ₁) * τ₂)
```

`Kourovka1046.commutative_case` in [`Kourovka1046/Commutative.lean`](Kourovka1046/Commutative.lean)

```lean
theorem commutative_case (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) (hn : 3 ≤ n)
    (σ : GL (Fin n) R) : ∃ τ₁ τ₂ : GL (Fin n) R, IsTransvection τ₁ ∧ IsTransvection τ₂ ∧
      comm (comm σ τ₁) τ₂ = 1
```

## Definitions used in the statement

From [`Kourovka1046/Main.lean`](Kourovka1046/Main.lean), line 37:

```lean
/-- The statement of Problem 10.46. The zero ring has no nonidentity matrices and is left out. -/
def Problem_10_46 : Prop :=
  ∀ (R : Type) [Ring R] [Nontrivial R] (n : ℕ), 3 ≤ n → ∀ σ : GL (Fin n) R,
    ∃ τ₁ τ₂ : GL (Fin n) R, IsTransvection τ₁ ∧ IsTransvection τ₂ ∧ IsUnipotent (comm (comm σ τ₁) τ₂)
```

From [`Kourovka1046/Main.lean`](Kourovka1046/Main.lean), line 26:

```lean
/-- A transvection in `GLₙ(R)`: a nonidentity matrix `1 + x f`, where `x` is a column, `f` is a row
and `f x = 0`. No unimodularity of `x` or `f` is asked for, so this is the widest usual meaning of
the word. It contains the elementary transvections `1 + r eᵢⱼ` and all their conjugates. -/
def IsTransvection {R : Type*} [Ring R] {n : ℕ} (τ : GL (Fin n) R) : Prop :=
  ∃ x f : Fin n → R, f ⬝ᵥ x = 0 ∧ τ ≠ 1 ∧ (τ : Matrix (Fin n) (Fin n) R) = 1 + vecMulVec x f
```

From [`Kourovka1046/Main.lean`](Kourovka1046/Main.lean), line 30:

```lean
/-- A unipotent element of `GLₙ(R)`: `g - 1` is nilpotent. -/
def IsUnipotent {R : Type*} [Ring R] {n : ℕ} (g : GL (Fin n) R) : Prop :=
  IsNilpotent ((g : Matrix (Fin n) (Fin n) R) - 1)
```

From [`Kourovka1046/Main.lean`](Kourovka1046/Main.lean), line 34:

```lean
/-- The commutator `[a, b] = a b a⁻¹ b⁻¹`. -/
def comm {G : Type*} [Group G] (a b : G) : G := a * b * a⁻¹ * b⁻¹
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Kourovka1046
python3 scripts/check.py Kourovka1046
```
