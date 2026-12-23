module

public import Kourovka14103.Affine
public import Kourovka14103.Heisenberg
public import Kourovka14103.Printed

@[expose] public section

/-! # Kourovka Notebook 14.103: the answers -/

namespace Kourovka14103

open Subgroup

/-- For all primes `p ≠ q` with `p` odd there is a finite group in which the hypotheses hold and
the intersection of the English version is not trivial (it is all of `⟨a⟩`). -/
theorem english_fails {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hp2 : p ≠ 2) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (H : Subgroup G) (a b : G),
      Hypotheses H a b p q ∧ closure (kernelUnion a) ⊓ zpowers a = zpowers a ∧
        closure (kernelUnion a) ⊓ zpowers a ≠ ⊥ := by
  obtain ⟨G, i1, i2, H, a, b, h, ha⟩ := counterexample_odd hp hq hpq hp2
  have h1 : closure (kernelUnion a) ⊓ zpowers a = zpowers a :=
    inf_eq_right.2 (zpowers_le.2 ha)
  refine ⟨G, i1, i2, H, a, b, h, h1, ?_⟩
  rw [h1]
  intro h2
  have h3 := h.orderOf_a
  rw [zpowers_eq_bot.1 h2, orderOf_one] at h3
  exact hp.one_lt.ne h3

/-- For **all** primes `p ≠ q` there is a finite group in which the hypotheses hold and the union
of the kernels is not a subgroup. -/
theorem russian_fails {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (H : Subgroup G) (a b : G),
      Hypotheses H a b p q ∧ ¬ ∃ S : Subgroup G, (S : Set G) = kernelUnion a := by
  by_cases hp2 : p = 2
  · subst hp2
    exact counterexample_two hq hpq.symm
  · obtain ⟨G, i1, i2, H, a, b, h, -, h2⟩ := english_fails hp hq hpq hp2
    exact ⟨G, i1, i2, H, a, b, h, fun h3 => h2 (inf_eq_bot_of_union_subgroup h3)⟩

/-- **Kourovka 14.103, English edition: the answer is no**, also when all `⟨a, b^g⟩` are finite. -/
theorem kourovka_14_103_english_finite : ¬ EnglishQuestionFinite := by
  intro hE
  obtain ⟨G, i1, i2, H, a, b, h, -, h2⟩ :=
    english_fails Nat.prime_three Nat.prime_two (by norm_num) (by norm_num)
  exact h2 (hE G H a b 3 2 h fun g => Set.toFinite _)

theorem kourovka_14_103_english : ¬ EnglishQuestion := fun hE =>
  kourovka_14_103_english_finite fun G _ H a b p q h _ => hE G H a b p q h

/-- **Kourovka 14.103, Russian edition: the answer is no**, also when all `⟨a, b^g⟩` are finite. -/
theorem kourovka_14_103_russian_finite : ¬ RussianQuestionFinite := by
  intro hR
  obtain ⟨G, i1, i2, H, a, b, h, h2⟩ := russian_fails Nat.prime_three Nat.prime_two (by norm_num)
  exact h2 (hR G H a b 3 2 h fun g => Set.toFinite _)

theorem kourovka_14_103_russian : ¬ RussianQuestion := fun hR =>
  kourovka_14_103_russian_finite fun G _ H a b p q h _ => hR G H a b p q h

/-- The example printed in the Notebook, read literally (`z` in no relation) or with `z = [x, y]`:
it violates the hypotheses, and its conclusion is the opposite of what is claimed. -/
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
      zpowers (PresentedGroup.of (rels := Printed.rels') .a) = ⊥) :=
  ⟨Printed.not_hypotheses subset_rfl (Set.subset_insert _ _),
    Printed.inf_eq_bot subset_rfl (Set.subset_insert _ _),
    Printed.not_hypotheses (Set.subset_insert _ _) subset_rfl,
    Printed.inf_eq_bot (Set.subset_insert _ _) subset_rfl⟩

end Kourovka14103
