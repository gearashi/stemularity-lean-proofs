# kourovka-14-103

**Problem.** Kourovka Notebook 14.103 ([arXiv:1401.0300v51](https://arxiv.org/abs/1401.0300v51)).

**In short.** V. P. Shunkov: under a Frobenius condition on ⟨a, bᵍ⟩, do the kernels of all Frobenius subgroups with complement ⟨a⟩ generate a subgroup that meets ⟨a⟩ trivially?

**Answer.** No, in both printed versions of the question.

**Earlier and related work.** The Notebook records the answer "no" from a letter of A. I. Sozutov (2002). The counterexample here is our own; the file also shows that the example printed there does not satisfy the hypotheses as printed.

## Main theorems

`Kourovka14103.kourovka_14_103_english` in [`Kourovka14103/Main.lean`](Kourovka14103/Main.lean)

```lean
theorem kourovka_14_103_english : ¬ EnglishQuestion
```

`Kourovka14103.kourovka_14_103_russian` in [`Kourovka14103/Main.lean`](Kourovka14103/Main.lean)

```lean
theorem kourovka_14_103_russian : ¬ RussianQuestion
```

`Kourovka14103.printed_example_fails` in [`Kourovka14103/Main.lean`](Kourovka14103/Main.lean)

```lean
theorem printed_example_fails :
    (∀ p q, ¬ Hypotheses
      (closure {PresentedGroup.of (rels := Printed.rels) .a, PresentedGroup.of .b})
      (PresentedGroup.of .a) (PresentedGroup.of .b) p q) ∧
    (closure (kernelUnion (PresentedGroup.of (rels := Printed.rels) .a)) ⊓
      zpowers (PresentedGroup.of (rels := Printed.rels) .a) = ⊥) ∧
    (∀ p q, ¬ Hypotheses
      (closure {PresentedGroup.of (rels := Printed.rels') .a, PresentedGroup.of .b})
      (PresentedGroup.of .a) (PresentedGroup.of .b) p q) ∧
    (closure (kernelUnion (PresentedGroup.of (rels := Printed.rels') .a)) ⊓
      zpowers (PresentedGroup.of (rels := Printed.rels') .a) = ⊥)
```

## Definitions used in the statement

From [`Kourovka14103/Defs.lean`](Kourovka14103/Defs.lean), line 58:

```lean
/-- The question as printed in the English edition. -/
def EnglishQuestion : Prop :=
  ∀ (G : Type) [Group G] (H : Subgroup G) (a b : G) (p q : ℕ), Hypotheses H a b p q →
    closure (kernelUnion a) ⊓ zpowers a = ⊥
```

From [`Kourovka14103/Defs.lean`](Kourovka14103/Defs.lean), line 63:

```lean
/-- The question as printed in the Russian edition. -/
def RussianQuestion : Prop :=
  ∀ (G : Type) [Group G] (H : Subgroup G) (a b : G) (p q : ℕ), Hypotheses H a b p q →
    ∃ S : Subgroup G, (S : Set G) = kernelUnion a
```

From [`Kourovka14103/Defs.lean`](Kourovka14103/Defs.lean), line 40:

```lean
/-- The hypotheses of Problem 14.103; `b^g = g⁻¹ b g`. -/
structure Hypotheses (H : Subgroup G) (a b : G) (p q : ℕ) : Prop where
  proper : H ≠ ⊤
  a_mem : a ∈ H
  b_mem : b ∈ H
  p_prime : p.Prime
  q_prime : q.Prime
  p_ne_q : p ≠ q
  orderOf_a : orderOf a = p
  orderOf_b : orderOf b = q
  frobenius : ∀ g : G, g ∉ H →
    (closure {a, g⁻¹ * b * g} : Set G).Finite ∧
      ∃ K C : Subgroup G, IsFrobenius (closure {a, g⁻¹ * b * g}) K C ∧ Nat.card C = p * q
```

From [`Kourovka14103/Printed.lean`](Kourovka14103/Printed.lean), line 29:

```lean
/-- The relators of the presentation exactly as printed. -/
def rels : Set (FreeGroup Gen) :=
  let x := FreeGroup.of Gen.x
  let y := FreeGroup.of Gen.y
  let a := FreeGroup.of Gen.a
  let b := FreeGroup.of Gen.b
  {x ^ 7, y ^ 7, cm (cm x y) y, cm (cm x y) x, a ^ 3, b ^ 2, cm a b,
    a⁻¹ * x * a * (x ^ 2)⁻¹, a⁻¹ * y * a * (y ^ 2)⁻¹,
    b⁻¹ * x * b * (x⁻¹)⁻¹, b⁻¹ * y * b * (y⁻¹)⁻¹}
```

From [`Kourovka14103/Defs.lean`](Kourovka14103/Defs.lean), line 54:

```lean
/-- The union of the kernels of all Frobenius subgroups of `G` with complement `⟨a⟩`. -/
def kernelUnion (a : G) : Set G :=
  {x | ∃ F K : Subgroup G, IsFrobenius F K (zpowers a) ∧ x ∈ K}
```

From [`Kourovka14103/Printed.lean`](Kourovka14103/Printed.lean), line 39:

```lean
/-- The relators together with `z = [x, y]`. -/
def rels' : Set (FreeGroup Gen) :=
  insert ((FreeGroup.of Gen.z)⁻¹ * cm (FreeGroup.of Gen.x) (FreeGroup.of Gen.y)) rels
```

From [`Kourovka14103/Defs.lean`](Kourovka14103/Defs.lean), line 31:

```lean
/-- The subgroup `F` of `G` is a Frobenius group with complement `C` and kernel `K`:
`1 < C < F`, `C ∩ C^g = 1` for every `g ∈ F \ C`, the kernel `K` is the set consisting of `1` and
of the elements of `F` that lie in no conjugate of `C`, and `F = K C`.  (For finite `F` the last
two conditions are Frobenius' theorem; for infinite `F` they are part of the usual definition.) -/
structure IsFrobenius (F K C : Subgroup G) : Prop where
  compl_le : C ≤ F
  compl_ne_bot : C ≠ ⊥
  compl_ne : C ≠ F
  malnormal : ∀ g ∈ F, g ∉ C → ∀ x ∈ C, g * x * g⁻¹ ∈ C → x = 1
  mem_kernel : ∀ x, x ∈ K ↔ x ∈ F ∧ (x = 1 ∨ ∀ g ∈ F, g * x * g⁻¹ ∉ C)
  sup_eq : K ⊔ C = F
```

From [`Kourovka14103/Printed.lean`](Kourovka14103/Printed.lean), line 26:

```lean
/-- Generators `x, y, z, a, b`. -/
inductive Gen | x | y | z | a | b
```

From [`Kourovka14103/Printed.lean`](Kourovka14103/Printed.lean), line 23:

```lean
/-- `[g, h] = g⁻¹ h⁻¹ g h`. -/
def cm {G : Type*} [Group G] (g h : G) : G := g⁻¹ * h⁻¹ * g * h
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Kourovka14103
python3 scripts/check.py Kourovka14103
```
