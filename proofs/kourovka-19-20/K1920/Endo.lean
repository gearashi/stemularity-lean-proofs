module

public import K1920.Entry

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option exponentiation.threshold 600
set_option Elab.async false

open Finset

namespace K1920

/-! ### The number of endomorphisms of the example -/

/-- The standard basis of `F₂⁵`. -/
def ba : List (X 5) := [⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨4, by norm_num⟩, ⟨8, by norm_num⟩,
  ⟨16, by norm_num⟩]

theorem chk_ba : chk [1, 2, 4, 8, 16] 0 3 4294967295 2 0 = true := by decide +kernel

theorem good_ba : Good ba 0 3 4294967295 2 0 := chk_good ba 0 3 4294967295 2 0 chk_ba

theorem le_vals : (sumBits 512 (2 ^ 512 - 1) (cn [1, 2, 4, 8, 16] 0) = 65 ∧
    sumBits 512 (2 ^ 512 - 1) (cn [1, 2, 4, 8, 16] 1) = 32 ∧
    sumBits 512 (2 ^ 512 - 1) (cn [1, 2, 4, 8, 16] 2) = 32) ∧
    sumBits 512 (am (spanMask (gensN [1, 2, 4, 8, 16]))) (fun _ => 1) = 1 := by decide +kernel

theorem ann_ba : ann bl ba.get = 1 := by
  have rt : Rep (spanMask (gensN (ba.map X.val))) (Th bl ba.get) := by
    rw [gensN_eq, Th_eq]; exact rep_span (by norm_num) (gens ba)
  rw [ann_spec ba rt]
  exact le_vals.2

theorem nLe_ba (r : X 5) : nLe bl ba.get r = sumBits 512 (2 ^ 512 - 1) (cn [1, 2, 4, 8, 16] r.1) := by
  classical
  have h := pairs_le bl ba.get r
  rw [ann_ba, one_mul] at h
  change _ = sumBits 512 (2 ^ 512 - 1) (cn (ba.map X.val) r.1)
  rw [← h, ← sum_lin_bits (2 ^ 512 - 1) (Nat.sub_lt (Nat.two_pow_pos _) one_pos) (fun _ => True)
    (fun c => by rw [Nat.testBit_two_pow_sub_one]; simp [c.2])
    (fun C => Nat.card {a // Mon bl C ba.get a ∧ Perp bl r a}) _ fun c _ => (cn_spec ba r c).symm]
  apply sum_congr _ fun _ _ => rfl
  ext C; simp

abbrev Zt : Type := X 3 × F

def D5 : Dat (lift2 bl) ba.length 0 := dat0 ba good_ba.noRad

/-- Lifts of the basis, and the generator of the extra factor of order two. -/
def x5 : Fin ba.length → Gr := fun i => ⟨ba.get i, 0⟩
def t5 : Fin 1 → (Fin 0 → F) × Zt := fun _ => (0, (0, 1))

theorem ind_t5 : IndMod (T0 (lift2 bl) 0 D5.w) t5 := by
  intro μ h
  obtain ⟨-, h2⟩ := mem_T0.mp h
  obtain ⟨M, _, h3⟩ := (mem_Th _).mp h2
  rw [show D5.w = ba.get from rfl, theta_lift2] at h3
  have h4 := congrArg Prod.snd h3
  simp only [t5, univ_unique, sum_singleton, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one] at h4
  funext i
  rw [Subsingleton.elim i default]
  exact h4.symm

theorem over_top : D5.Over ⊤ := by
  have h := good_ba.rr
  have h1 : Rep 4294967295 (Submodule.span F (Set.range ba.get)) := by
    rcases h with h | h
    · exact h.2
    · exact absurd rfl h.1
  rw [over_iff (mask := 4294967295)]
  · intro z
    refine ⟨fun _ => ⟨⟨z, 0⟩, trivial, rfl⟩, fun _ => ?_⟩
    rw [show (4294967295 : ℕ) = 2 ^ 32 - 1 from rfl, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true z.2
  · have : LinearMap.range D5.ρ = ⊥ := LinearMap.range_zero
    rw [this, sup_bot_eq]
    exact h1

theorem finrank_Th5 : Module.finrank F (Th (lift2 bl) D5.w) = 3 :=
  (finrank_lift2 bl ba.get).trans good_ba.fr

theorem gen_top : Subgroup.closure (Set.range (Sum.elim x5 fun j => emb (lift2 bl) D5.ρ (t5 j))) = ⊤ := by
  refine D5.closure_eq ⊤ over_top ?_ x5 t5 (fun _ => trivial) (fun _ => rfl) (fun _ => trivial) ind_t5
  have h : D5.B ⊤ = ⊤ := by
    rw [eq_top_iff]; intro p _; exact D5.mem_B.mpr (Subgroup.mem_top _)
  rw [h, finrank_top, finrank_Th5, Module.finrank_prod, finrank_Z]
  simp

theorem card_Zt : Nat.card Zt = 16 := by
  rw [card_F2, finrank_Z]; norm_num

/-- The number of endomorphisms of the example. -/
theorem card_end_Gr : Nat.card (Gr →* Gr) = 2164260864 := by
  have h1 := card_le eA eB lift_sing lift_AB x5 (fun j : Fin 1 => emb (lift2 bl) D5.ρ (t5 j))
    D5.noRad (D5.adm t5 ind_t5)
  rw [← card_hom, gen_top] at h1
  have h2 : Nat.card (Gr →* Gr) = Nat.card ((⊤ : Subgroup Gr) →* Gr) := by
    apply Nat.card_congr
    exact
      { toFun := fun f => f.comp (⊤ : Subgroup Gr).subtype
        invFun := fun f => f.comp (Subgroup.topEquiv (G := Gr)).symm.toMonoidHom
        left_inv := fun f => by ext <;> rfl
        right_inv := fun f => by ext <;> rfl }
  rw [h2, h1, card_Zt, show (fun i => (x5 i).v) = ba.get from rfl, nLe_lift2, nLe_lift2, nLe_lift2,
    nLe_ba, nLe_ba, nLe_ba]
  obtain ⟨⟨a, b, c⟩, -⟩ := le_vals
  rw [show (0 : X 5).1 = 0 from rfl, show eA.1 = 1 from rfl, show eB.1 = 2 from rfl, a, b, c,
    Fintype.card_fin]
  rfl

end K1920
