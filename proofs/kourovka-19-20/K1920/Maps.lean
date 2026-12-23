module

public import K1920.Table

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Finset

namespace K1920

/-- The bilinear map of the example. -/
def bl : X 5 →ₗ[F] X 5 →ₗ[F] X 3 :=
  AddMonoidHom.toZModLinearMap 2
    { toFun := fun v => AddMonoidHom.toZModLinearMap 2
        { toFun := fun w => (⟨bt v.1 w.1, bt_lt _ _⟩ : X 3)
          map_zero' := by
            apply X.ext
            have := bt_add_right v.1 v.2 0 (by norm_num) 0 (by norm_num)
            rw [Nat.xor_self, Nat.xor_self] at this
            exact this
          map_add' := fun w w' => X.ext (bt_add_right v.1 v.2 w.1 w.2 w'.1 w'.2) }
      map_zero' := by
        apply LinearMap.ext
        intro w
        apply X.ext
        have := bt_add_left w.1 w.2 0 (by norm_num) 0 (by norm_num)
        rw [Nat.xor_self, Nat.xor_self] at this
        exact this
      map_add' := fun v v' => by
        apply LinearMap.ext
        intro w
        exact X.ext (bt_add_left w.1 w.2 v.1 v.2 v'.1 v'.2) }

theorem bl_val (v w : X 5) : (bl v w).1 = bt v.1 w.1 := rfl
theorem bb_val (v w : X 5) : (bl v w + bl w v).1 = bb v.1 w.1 := rfl

def eA : X 5 := ⟨1, by norm_num⟩
def eB : X 5 := ⟨2, by norm_num⟩

theorem bl_sing (v : X 5) : bl v v = 0 ↔ v = 0 ∨ v = eA ∨ v = eB := by
  have h := sing_table v.1 v.2
  have e : ∀ {n} (x y : X n), x = y ↔ x.1 = y.1 := fun x y => ⟨fun h => h ▸ rfl, X.ext⟩
  rw [e, e, e, e]
  exact h

theorem bl_AB : bl eA eB + bl eB eA ≠ 0 := by decide +kernel

theorem bl_line (u v : X 5) (hu : bl u u = 0) (hv : bl v v = 0) (h : bl u v + bl v u = 0) :
    u = 0 ∨ v = 0 ∨ u = v := by
  have h' : bl eB eA + bl eA eB ≠ 0 := by rw [add_comm]; exact bl_AB
  rcases (bl_sing u).mp hu with rfl | rfl | rfl <;>
    rcases (bl_sing v).mp hv with rfl | rfl | rfl <;>
    first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl)
    | exact absurd h bl_AB
    | exact absurd h h'

/-- The linear maps `F₂³ → F₂³`, numbered. -/
def lin (c : Fin 512) : X 3 →ₗ[F] X 3 :=
  AddMonoidHom.toZModLinearMap 2
    { toFun := fun z => ⟨ln c.1 z.1, ln_lt c.1 c.2 z.1 z.2⟩
      map_zero' := by
        apply X.ext
        have := ln_add c.1 c.2 0 (by norm_num) 0 (by norm_num)
        rw [Nat.xor_self, Nat.xor_self] at this
        exact this
      map_add' := fun z z' => X.ext (ln_add c.1 c.2 z.1 z.2 z'.1 z'.2) }

theorem lin_val (c : Fin 512) (z : X 3) : (lin c z).1 = ln c.1 z.1 := rfl

theorem lin_bijective : Function.Bijective lin := by
  constructor
  · intro c d h
    apply Fin.ext
    have e : ∀ z : X 3, ln c.1 z.1 = ln d.1 z.1 := fun z => by rw [← lin_val, ← lin_val, h]
    rw [← ln_inj c.1 c.2, ← ln_inj d.1 d.2, e ⟨1, by norm_num⟩, e ⟨2, by norm_num⟩,
      e ⟨4, by norm_num⟩]
  · intro C
    let e1 : X 3 := ⟨1, by norm_num⟩
    let e2 : X 3 := ⟨2, by norm_num⟩
    let e4 : X 3 := ⟨4, by norm_num⟩
    obtain ⟨h0, h1, h2, h4⟩ := ln_basis (C e1).1 (C e1).2 (C e2).1 (C e2).2 (C e4).1 (C e4).2
    refine ⟨⟨_, h0⟩, ?_⟩
    have g1 : lin ⟨_, h0⟩ e1 = C e1 := X.ext h1
    have g2 : lin ⟨_, h0⟩ e2 = C e2 := X.ext h2
    have g4 : lin ⟨_, h0⟩ e4 = C e4 := X.ext h4
    have key : ∀ z : X 3, ∃ a b c : F, z = a • e1 + b • e2 + c • e4 := by decide +kernel
    apply LinearMap.ext
    intro z
    obtain ⟨a, b, c, rfl⟩ := key z
    simp only [map_add, map_smul, g1, g2, g4]

noncomputable instance : Fintype (X 3 →ₗ[F] X 3) := Fintype.ofFinite _

theorem sum_lin (f : (X 3 →ₗ[F] X 3) → ℕ) : ∑ C, f C = ∑ c : Fin 512, f (lin c) :=
  (Fintype.sum_bijective lin lin_bijective _ _ fun _ => rfl).symm

theorem sum_lin_bits (m : ℕ) (hm : m < 2 ^ 512) (Q : (X 3 →ₗ[F] X 3) → Prop) [DecidablePred Q]
    (hQ : ∀ c : Fin 512, m.testBit c.1 = true ↔ Q (lin c))
    (f : (X 3 →ₗ[F] X 3) → ℕ) (g : ℕ → ℕ) (hg : ∀ c : Fin 512, m.testBit c.1 = true → f (lin c) = g c.1) :
    ∑ C with Q C, f C = sumBits 512 m g := by
  rw [sum_filter, sum_lin, sumBits_eq _ _ _ hm, sum_filter, ← Fin.sum_univ_eq_sum_range
    (fun a => if m.testBit a = true then g a else 0)]
  apply sum_congr rfl
  intro c _
  by_cases h : m.testBit c.1 = true
  · rw [if_pos h, if_pos ((hQ c).mp h), hg c h]
  · rw [if_neg h, if_neg (mt (hQ c).mpr h)]

/-! ### The space `Th` of squares and commutators -/

/-- Squares and commutators of a list. -/
def gens (l : List (X 5)) : List (X 3) :=
  @List.rec (X 5) (fun _ => List (X 3)) [] (fun w t ih => bl w w :: (t.map fun v => bl w v + bl v w) ++ ih) l

theorem gens_cons (w : X 5) (t : List (X 5)) :
    gens (w :: t) = bl w w :: (t.map fun v => bl w v + bl v w) ++ gens t := rfl

theorem mem_gens (l : List (X 5)) (z : X 3) : z ∈ gens l ↔
    (∃ i : Fin l.length, z = bl (l.get i) (l.get i)) ∨
    ∃ i j : Fin l.length, i < j ∧ z = bl (l.get i) (l.get j) + bl (l.get j) (l.get i) := by
  induction l with
  | nil =>
    constructor
    · intro h; cases h
    · rintro (⟨i, _⟩ | ⟨i, _⟩) <;> exact i.elim0
  | cons w t ih =>
    rw [gens_cons, List.mem_append, List.mem_cons, List.mem_map, ih]
    constructor
    · rintro ((rfl | ⟨v, hv, rfl⟩) | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩)
      · exact Or.inl ⟨⟨0, by simp⟩, rfl⟩
      · obtain ⟨i, rfl⟩ := List.get_of_mem hv
        exact Or.inr ⟨⟨0, by simp⟩, i.succ, Fin.succ_pos i, rfl⟩
      · exact Or.inl ⟨i.succ, rfl⟩
      · exact Or.inr ⟨i.succ, j.succ, Fin.succ_lt_succ_iff.mpr hij, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩)
      · refine Fin.cases ?_ (fun i => ?_) i
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inl ⟨i, rfl⟩)
      · revert hij
        refine Fin.cases ?_ (fun i => ?_) i
        · refine Fin.cases ?_ (fun j => ?_) j
          · intro h; exact absurd h (lt_irrefl _)
          · intro _; exact Or.inl (Or.inr ⟨t.get j, List.get_mem _ _, rfl⟩)
        · refine Fin.cases ?_ (fun j => ?_) j
          · intro h; exact absurd h (Nat.not_lt_zero _)
          · intro h; exact Or.inr (Or.inr ⟨i, j, Fin.succ_lt_succ_iff.mp h, rfl⟩)

theorem Th_eq (l : List (X 5)) : Th bl l.get = Submodule.span F {z | z ∈ gens l} := by
  apply le_antisymm
  · intro z hz
    obtain ⟨M, hM, rfl⟩ := (mem_Th bl).mp hz
    let P : AddSubgroup (Fin l.length → Fin l.length → F) :=
      ((Submodule.span F {z | z ∈ gens l}).comap (theta bl l.get)).toAddSubgroup
    refine sym_induction P (fun i j => ?_) M hM
    change theta bl l.get (symM i j) ∈ Submodule.span F {z | z ∈ gens l}
    apply Submodule.subset_span
    rw [Set.mem_setOf_eq, mem_gens]
    rcases lt_trichotomy i j with h | h | h
    · rw [theta_symM_ne _ _ h.ne]; exact Or.inr ⟨i, j, h, rfl⟩
    · subst h; rw [theta_symM_self]; exact Or.inl ⟨i, rfl⟩
    · rw [theta_symM_ne _ _ h.ne', add_comm]; exact Or.inr ⟨j, i, h, rfl⟩
  · rw [Submodule.span_le]
    intro z hz
    rw [Set.mem_setOf_eq, mem_gens] at hz
    rcases hz with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
    · exact (mem_Th bl).mpr ⟨_, symM_isSym i i, theta_symM_self _ _ i⟩
    · exact (mem_Th bl).mpr ⟨_, symM_isSym i j, theta_symM_ne _ _ hij.ne⟩

end K1920
