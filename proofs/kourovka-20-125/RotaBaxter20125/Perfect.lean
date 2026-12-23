module

public import RotaBaxter20125.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

@[expose] public section

/-!
# An example with no abelian part: a perfect group with trivial centre

`G` is the restricted direct power of countably many copies of `A₅`. The shift `φ` is a surjective
endomorphism, and every element is killed by a power of `φ`. For any such `φ`, the map
`x * (φ x)⁻¹ ↦ φ x` is a surjective Rota–Baxter operator with kernel isomorphic to `ker φ`.
-/

open Function

namespace Kourovka20125

section LocallyNilpotent

variable {G : Type*} [Group G]

theorem iterate_eq_one_of_fixed (φ : G →* G) {g : G} (hg : φ g = g) (n : ℕ)
    (hn : φ^[n] g = 1) : g = 1 := by
  rwa [iterate_fixed hg] at hn

theorem exists_mul_inv_eq (φ : G →* G) (n : ℕ) :
    ∀ g : G, φ^[n] g = 1 → ∃ x, x * (φ x)⁻¹ = g := by
  induction n with
  | zero => exact fun g hg ↦ ⟨1, by simpa using hg.symm⟩
  | succ n ih =>
    intro g hg
    obtain ⟨x, hx⟩ := ih (φ g) hg
    refine ⟨g * x, ?_⟩
    rw [map_mul, mul_inv_rev, ← mul_assoc, mul_assoc g, hx, mul_inv_cancel_right]

/-- A surjective endomorphism `φ` that is locally nilpotent and not injective gives a surjective,
non-injective Rota–Baxter operator. -/
theorem exists_of_locallyNilpotent (φ : G →* G) (hsurj : Surjective φ) (hinj : ¬ Injective φ)
    (hnil : ∀ g, ∃ n, φ^[n] g = 1) :
    ∃ B : G → G, IsRotaBaxter B ∧ Surjective B ∧ ¬ Injective B := by
  refine exists_surjective_not_injective_of_splitting id φ
    (fun v w ↦ ⟨v * w, rfl, map_mul φ v w⟩) ⟨fun x y h ↦ ?_, fun g ↦ ?_⟩ hsurj hinj
  · obtain ⟨n, hn⟩ := hnil (y⁻¹ * x)
    have h' : x * (φ x)⁻¹ = y * (φ y)⁻¹ := h
    have hfix : φ (y⁻¹ * x) = y⁻¹ * x := by
      have h'' : φ x * x⁻¹ = φ y * y⁻¹ := by simpa using congrArg (·⁻¹) h'
      rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc]
      exact mul_inv_eq_iff_eq_mul.1 h''
    exact (inv_mul_eq_one.1 (iterate_eq_one_of_fixed φ hfix n hn)).symm
  · obtain ⟨n, hn⟩ := hnil g
    exact exists_mul_inv_eq φ n g hn

end LocallyNilpotent

/-- Sequences in `H` that are eventually `1`: the restricted direct power of `H`. -/
def Restricted (H : Type*) [Group H] : Subgroup (ℕ → H) where
  carrier := {f | ∃ N, ∀ n, N ≤ n → f n = 1}
  one_mem' := ⟨0, fun _ _ ↦ rfl⟩
  mul_mem' := by
    rintro f g ⟨M, hM⟩ ⟨N, hN⟩
    exact ⟨max M N, fun n hn ↦ by
      simp [hM n (le_trans (le_max_left _ _) hn), hN n (le_trans (le_max_right _ _) hn)]⟩
  inv_mem' := by
    rintro f ⟨N, hN⟩
    exact ⟨N, fun n hn ↦ by simp [hN n hn]⟩

namespace Restricted

variable {H : Type*} [Group H]

/-- The left shift `(φ f) n = f (n + 1)`. -/
def φ : Restricted H →* Restricted H where
  toFun f := ⟨fun n ↦ f.1 (n + 1), by
    obtain ⟨N, hN⟩ := f.2
    exact ⟨N, fun n hn ↦ hN _ (by omega)⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem φ_iterate (k : ℕ) (f : Restricted H) (n : ℕ) : (φ^[k] f).1 n = f.1 (n + k) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply, ih]; change f.1 (n + k + 1) = _; rfl

theorem φ_locallyNilpotent (f : Restricted H) : ∃ n, φ^[n] f = 1 := by
  obtain ⟨N, hN⟩ := f.2
  exact ⟨N, Subtype.ext (funext fun n ↦ by rw [φ_iterate]; exact hN _ (by omega))⟩

theorem φ_surjective : Surjective (φ : Restricted H →* Restricted H) := fun f ↦ by
  obtain ⟨N, hN⟩ := f.2
  refine ⟨⟨fun n ↦ Nat.casesOn n 1 f.1, N + 1, fun n hn ↦ ?_⟩, rfl⟩
  cases n with
  | zero => rfl
  | succ n => exact hN n (by omega)

/-- `h` in place `n`, `1` elsewhere. -/
def single (n : ℕ) : H →* Restricted H :=
  (MonoidHom.mulSingle (fun _ ↦ H) n).codRestrict _ fun h ↦
    ⟨n + 1, fun m hm ↦ by simp [show m ≠ n by omega]⟩

theorem single_apply (n : ℕ) (h : H) (m : ℕ) : (single n h).1 m = if m = n then h else 1 := by
  change Pi.mulSingle (M := fun _ : ℕ ↦ H) n h m = _
  rw [Pi.mulSingle_apply]

theorem φ_not_injective [Nontrivial H] : ¬ Injective (φ : Restricted H →* Restricted H) := by
  intro hinj
  obtain ⟨h, hh⟩ := exists_ne (1 : H)
  have : single 0 h = 1 := hinj (Subtype.ext (funext fun n ↦ by
    change (single 0 h).1 (n + 1) = 1
    simp [single_apply]))
  exact hh (by simpa [single_apply] using congrFun (congrArg Subtype.val this) 0)

theorem commutator_eq_top (hH : commutator H = ⊤) : commutator (Restricted H) = ⊤ := by
  have h1 : ∀ n (h : H), single n h ∈ commutator (Restricted H) := fun n h ↦ by
    have : h ∈ commutator H := hH ▸ Subgroup.mem_top h
    have := Subgroup.mem_map_of_mem (single n) this
    rw [commutator_def, Subgroup.map_commutator] at this
    exact Subgroup.commutator_mono le_top le_top this
  have h2 : ∀ N (f : Restricted H), (∀ n, N ≤ n → f.1 n = 1) → f ∈ commutator (Restricted H) := by
    intro N
    induction N with
    | zero =>
      intro f hf
      rw [show f = 1 from Subtype.ext (funext fun n ↦ hf n (Nat.zero_le _))]
      exact Subgroup.one_mem _
    | succ N ih =>
      intro f hf
      have : f = f * (single N (f.1 N))⁻¹ * single N (f.1 N) := by group
      rw [this]
      refine Subgroup.mul_mem _ (ih _ fun n hn ↦ ?_) (h1 _ _)
      change f.1 n * ((single N (f.1 N)).1 n)⁻¹ = 1
      rw [single_apply]
      split_ifs with hnN
      · rw [hnN, mul_inv_cancel]
      · rw [hf n (by omega), inv_one, mul_one]
  exact (Subgroup.eq_top_iff' _).2 fun f ↦ f.2.elim fun N hN ↦ h2 N f hN

theorem center_eq_bot (hH : Subgroup.center H = ⊥) : Subgroup.center (Restricted H) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun f hf ↦ Subtype.ext (funext fun n ↦ ?_)
  have : f.1 n ∈ Subgroup.center H := Subgroup.mem_center_iff.2 fun h ↦ by
    have := congrFun (congrArg Subtype.val (Subgroup.mem_center_iff.1 hf (single n h))) n
    change (single n h).1 n * f.1 n = f.1 n * (single n h).1 n at this
    simpa [single_apply] using this
  rw [hH] at this
  exact this

theorem countable [Countable H] : Countable (Restricted H) := by
  have : Surjective fun l : List H ↦ (⟨fun n ↦ l.getD n 1, l.length, fun n hn ↦
      by simp [List.getD_eq_getElem?_getD, hn]⟩ : Restricted H) := fun f ↦ by
    obtain ⟨N, hN⟩ := f.2
    refine ⟨(List.range N).map f.1, Subtype.ext (funext fun n ↦ ?_)⟩
    by_cases h : n < N
    · simp [List.getD_eq_getElem?_getD, h]
    · simp [List.getD_eq_getElem?_getD, h, hN n (by omega)]
  exact this.countable

end Restricted

/-- **An example with no abelian part.** There is a countable group `G ≠ 1` that is equal to its
own commutator subgroup and has trivial centre, with a surjective, non-injective Rota–Baxter
operator: the restricted direct power of `A₅`. -/
theorem exists_perfect_centreless :
    ∃ (G : Type) (_ : Group G) (B : G → G),
      Nontrivial G ∧ Countable G ∧ commutator G = ⊤ ∧ Subgroup.center G = ⊥ ∧
        IsRotaBaxter B ∧ Surjective B ∧ ¬ Injective B := by
  have hA : Subgroup.center (alternatingGroup (Fin 5)) = ⊥ :=
    alternatingGroup.center_eq_bot (by simp)
  have hA' : commutator (alternatingGroup (Fin 5)) = ⊤ :=
    commutator_alternatingGroup_eq_top (by simp)
  have : Nontrivial (alternatingGroup (Fin 5)) :=
    alternatingGroup.nontrivial_of_three_le_card (by simp)
  obtain ⟨B, hB⟩ := exists_of_locallyNilpotent (Restricted.φ (H := alternatingGroup (Fin 5)))
    Restricted.φ_surjective Restricted.φ_not_injective Restricted.φ_locallyNilpotent
  refine ⟨Restricted (alternatingGroup (Fin 5)), inferInstance, B, ?_, Restricted.countable,
    Restricted.commutator_eq_top hA', Restricted.center_eq_bot hA, hB⟩
  exact not_subsingleton_iff_nontrivial.1 fun _ ↦
    Restricted.φ_not_injective (H := alternatingGroup (Fin 5)) (injective_of_subsingleton _)

end Kourovka20125
