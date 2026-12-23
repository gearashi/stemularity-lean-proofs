module

public import K1920.Inj

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Finset

namespace K1920

section indep
variable {A : Type} [AddCommGroup A] [Module F A] [Finite A]

theorem indMod_span (T : Submodule F A) {m : ℕ} (s : Fin m → A) (h : IndMod T s)
    (hf : Module.finrank F A = Module.finrank F T + m) (a : A) :
    ∃ μ : Fin m → F, a + ∑ j, μ j • s j ∈ T := by
  have : Finite (A ⧸ T) := Finite.of_surjective _ T.mkQ_surjective
  rw [indMod_iff] at h
  have hq : Module.finrank F (A ⧸ T) = m := by
    have := Submodule.finrank_quotient_add_finrank T
    omega
  have h1 := h.span_eq_top_of_card_eq_finrank' (by simp [hq])
  have h2 : T.mkQ a ∈ Submodule.span F (Set.range fun j => T.mkQ (s j)) := by
    rw [h1]; trivial
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp h2
  refine ⟨μ, ?_⟩
  rw [← Submodule.ker_mkQ T, LinearMap.mem_ker, map_add, map_sum]
  simp only [map_smul]
  rw [hμ]
  exact add_self' _

theorem indMod_finrank (T : Submodule F A) {m : ℕ} (s : Fin m → A) (h : IndMod T s)
    (hs : ∀ a, ∃ μ : Fin m → F, a + ∑ j, μ j • s j ∈ T) :
    Module.finrank F A = Module.finrank F T + m := by
  have : Finite (A ⧸ T) := Finite.of_surjective _ T.mkQ_surjective
  rw [indMod_iff] at h
  have h1 : ⊤ ≤ Submodule.span F (Set.range fun j => T.mkQ (s j)) := by
    intro x _
    obtain ⟨a, rfl⟩ := T.mkQ_surjective x
    obtain ⟨μ, hμ⟩ := hs a
    rw [← Submodule.ker_mkQ T, LinearMap.mem_ker, map_add, map_sum] at hμ
    simp only [map_smul] at hμ
    rw [eq_of_add hμ]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have h2 := Module.finrank_eq_card_basis (Module.Basis.mk h h1)
  rw [Fintype.card_fin] at h2
  have := Submodule.finrank_quotient_add_finrank T
  omega
end indep

theorem exists_mem_S {ι : Type} [Fintype ι] [DecidableEq ι] (N : ι → F) :
    ∃ n ∈ S ι, n.v = N := by
  let Q : AddSubgroup (ι → F) :=
    { carrier := {N | ∃ n ∈ S ι, n.v = N}
      zero_mem' := ⟨1, (S ι).one_mem, rfl⟩
      add_mem' := by
        rintro N N' ⟨n, hn, rfl⟩ ⟨n', hn', rfl⟩
        exact ⟨n * n', (S ι).mul_mem hn hn', rfl⟩
      neg_mem' := by
        rintro N ⟨n, hn, rfl⟩
        exact ⟨n, hn, by ext; simp [ZModModule.neg_eq_self]⟩ }
  change N ∈ Q
  rw [show N = ∑ i, (if N i = 1 then Pi.single i 1 else 0 : ι → F) by
    ext a
    rw [Finset.sum_apply, sum_eq_single a]
    · rcases f2 (N a) with h | h <;> simp [h]
    · intro b _ hb; split_ifs <;> simp [Pi.single_apply, hb.symm]
    · simp]
  refine Q.sum_mem fun i _ => ?_
  split_ifs
  · exact ⟨gen i, gen_mem i, rfl⟩
  · exact Q.zero_mem

variable {V Z : Type} [AddCommGroup V] [Module F V] [AddCommGroup Z] [Module F Z]
variable {β : V →ₗ[F] V →ₗ[F] Z}

/-- Data describing a subspace `W = ⟨w⟩ ⊕ ρ(F^d)` of `V`, where the second part is `{0, r}`,
singular and orthogonal to `w`, and `w` has no such vectors. -/
structure Dat (β : V →ₗ[F] V →ₗ[F] Z) (k d : ℕ) where
  w : Fin k → V
  ρ : (Fin d → F) →ₗ[F] V
  r : V
  noRad : NoRad β w
  inj : Function.Injective ρ
  sing : β r r = 0
  perp : Perp β r w
  line : ∀ c, ρ c = 0 ∨ ρ c = r

variable {k d : ℕ} (D : Dat β k d)

namespace Dat

theorem rr (c c' : Fin d → F) : β (D.ρ c) (D.ρ c') = 0 := by
  rcases D.line c with h | h <;> rcases D.line c' with h' | h' <;> rw [h, h'] <;> simp [D.sing]

theorem emb_mul (p q : (Fin d → F) × Z) : emb β D.ρ (p + q) = emb β D.ρ p * emb β D.ρ q := by
  ext <;> simp [emb, D.rr]

/-- `H` lies over `W`. -/
def Over (H : Subgroup (E β)) : Prop :=
  ∀ v, (∃ h ∈ H, h.v = v) ↔ ∃ (N : Fin k → F) (c : Fin d → F), v = ∑ i, N i • D.w i + D.ρ c

/-- Elements of `H` over `ρ(F^d)`. -/
def B (H : Subgroup (E β)) : Submodule F ((Fin d → F) × Z) :=
  AddSubgroup.toZModSubmodule 2
    { carrier := {p | emb β D.ρ p ∈ H}
      zero_mem' := by
        change emb β D.ρ 0 ∈ H
        rw [show emb β D.ρ 0 = 1 by ext <;> simp [emb]]; exact H.one_mem
      add_mem' := by
        intro p q hp hq
        change emb β D.ρ (p + q) ∈ H
        rw [D.emb_mul]; exact H.mul_mem hp hq
      neg_mem' := by
        intro p hp
        change emb β D.ρ (-p) ∈ H
        rwa [ZModModule.neg_eq_self] }

theorem mem_B {H : Subgroup (E β)} {p : (Fin d → F) × Z} : p ∈ D.B H ↔ emb β D.ρ p ∈ H := Iff.rfl

/-- Tuples of generators of the kind used to count subgroups. -/
def tup {m : ℕ} (x : Fin k → E β) (t : Fin m → (Fin d → F) × Z) : Fin k ⊕ Fin m → E β :=
  Sum.elim x (fun j => emb β D.ρ (t j))

theorem T0_le (H : Subgroup (E β)) (x : Fin k → E β) (hx : ∀ i, x i ∈ H)
    (hw : ∀ i, (x i).v = D.w i) : T0 β d D.w ≤ D.B H := by
  intro p hp
  obtain ⟨h1, h2⟩ := mem_T0.mp hp
  obtain ⟨M, hM, h3⟩ := (mem_Th β).mp h2
  have h4 := ev_mem_closure x (mem_of_sym hM)
  have h5 : Subgroup.closure (Set.range x) ≤ H := by
    rw [Subgroup.closure_le]; rintro _ ⟨i, rfl⟩; exact hx i
  have h6 : emb β D.ρ p = ev x ⟨0, M⟩ := by
    ext
    · simp [emb, h1, ev_v]
    · rw [ev_z]
      simp only [emb, Pi.zero_apply, zero_smul, sum_const_zero, zero_add, hw]
      exact h3.symm
  rw [mem_B, h6]
  exact h5 h4

theorem adm {m : ℕ} (t : Fin m → (Fin d → F) × Z) (ht : IndMod (T0 β d D.w) t) :
    Adm D.w (fun j => emb β D.ρ (t j)) :=
  ⟨⟨D.r, D.sing, D.perp, fun j => D.line _⟩, (ind_emb D.ρ D.inj D.w t).mpr ht⟩

variable [Finite V] [Finite Z]

/-- A frame of `H` generates `H`. -/
theorem closure_eq {m : ℕ} (H : Subgroup (E β)) (hH : D.Over H)
    (hf : Module.finrank F (D.B H) = Module.finrank F (Th β D.w) + m)
    (x : Fin k → E β) (t : Fin m → (Fin d → F) × Z) (hx : ∀ i, x i ∈ H)
    (hw : ∀ i, (x i).v = D.w i) (ht : ∀ j, t j ∈ D.B H) (hI : IndMod (T0 β d D.w) t) :
    Subgroup.closure (Set.range (D.tup x t)) = H := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨i | j, rfl⟩
    · exact hx i
    · exact ht j
  · intro h hh
    set C := Subgroup.closure (Set.range (D.tup x t)) with hC
    have hxC : ∀ i, x i ∈ C := fun i => Subgroup.subset_closure ⟨.inl i, rfl⟩
    have htC : ∀ j, t j ∈ D.B C := fun j => Subgroup.subset_closure ⟨.inr j, rfl⟩
    obtain ⟨N, c, hNc⟩ := (hH h.v).mp ⟨h, hh, rfl⟩
    obtain ⟨n, hn, rfl⟩ := exists_mem_S N
    have hg : ev x n ∈ C := by
      have h5 : Subgroup.closure (Set.range x) ≤ C := by
        rw [Subgroup.closure_le]; rintro _ ⟨i, rfl⟩; exact hxC i
      exact h5 (ev_mem_closure x hn)
    have hgH : ev x n ∈ H := by
      have h5 : Subgroup.closure (Set.range x) ≤ H := by
        rw [Subgroup.closure_le]; rintro _ ⟨i, rfl⟩; exact hx i
      exact h5 (ev_mem_closure x hn)
    have hv : ((ev x n)⁻¹ * h).v = D.ρ c := by
      rw [E.mul_v, E.inv_v, hNc, ev_v]
      simp only [hw]
      rw [← add_assoc, add_self', zero_add]
    set p : (Fin d → F) × Z := (c, ((ev x n)⁻¹ * h).z) with hp
    have hpe : emb β D.ρ p = (ev x n)⁻¹ * h := by
      ext1
      · exact hv.symm
      · rfl
    have hpB : p ∈ D.B H := by
      rw [mem_B, hpe]; exact H.mul_mem (H.inv_mem hgH) hh
    have hT := D.T0_le H x hx hw
    have hpC : p ∈ D.B C := by
      let T' : Submodule F (D.B H) := (T0 β d D.w).submoduleOf (D.B H)
      have hT' : Module.finrank F T' = Module.finrank F (Th β D.w) := by
        rw [← finrank_T0 d D.w]
        exact (Submodule.submoduleOfEquivOfLe hT).finrank_eq
      have hI' : IndMod T' (fun j => (⟨t j, ht j⟩ : D.B H)) := by
        intro μ hμ
        apply hI μ
        have : ((∑ j, μ j • (⟨t j, ht j⟩ : D.B H) : D.B H) : (Fin d → F) × Z) ∈ T0 β d D.w := hμ
        simpa using this
      obtain ⟨μ, hμ⟩ := indMod_span T' _ hI' (by rw [hf, hT']) ⟨p, hpB⟩
      have h1 : p + ∑ j, μ j • t j ∈ T0 β d D.w := by
        have : (((⟨p, hpB⟩ : D.B H) + ∑ j, μ j • (⟨t j, ht j⟩ : D.B H) : D.B H) :
          (Fin d → F) × Z) ∈ T0 β d D.w := hμ
        simpa using this
      have h2 : p = (p + ∑ j, μ j • t j) + ∑ j, μ j • t j := by
        rw [add_assoc, add_self', add_zero]
      rw [h2]
      exact Submodule.add_mem _ (D.T0_le C x hxC hw h1)
        (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (htC j))
    rw [mem_B, hpe] at hpC
    have := C.mul_mem hg hpC
    rwa [mul_inv_cancel_left] at this

/-- The first components of `t` span `F^d`. -/
def Span {m : ℕ} (t : Fin m → (Fin d → F) × Z) : Prop :=
  ∀ c : Fin d → F, ∃ μ : Fin m → F, (∑ j, μ j • t j).1 = c

theorem span_of_frame {m : ℕ} (H : Subgroup (E β)) (hH : D.Over H)
    (hf : Module.finrank F (D.B H) = Module.finrank F (Th β D.w) + m)
    (x : Fin k → E β) (t : Fin m → (Fin d → F) × Z) (hx : ∀ i, x i ∈ H)
    (hw : ∀ i, (x i).v = D.w i) (ht : ∀ j, t j ∈ D.B H) (hI : IndMod (T0 β d D.w) t) :
    Span t := by
  intro c
  obtain ⟨h, hh, hv⟩ := (hH (D.ρ c)).mpr ⟨0, c, by simp⟩
  have hpB : ((c, h.z) : (Fin d → F) × Z) ∈ D.B H := by
    rw [mem_B, show emb β D.ρ (c, h.z) = h by ext1; exacts [hv.symm, rfl]]; exact hh
  have hT := D.T0_le H x hx hw
  let T' : Submodule F (D.B H) := (T0 β d D.w).submoduleOf (D.B H)
  have hT' : Module.finrank F T' = Module.finrank F (Th β D.w) := by
    rw [← finrank_T0 d D.w]
    exact (Submodule.submoduleOfEquivOfLe hT).finrank_eq
  have hI' : IndMod T' (fun j => (⟨t j, ht j⟩ : D.B H)) := by
    intro μ hμ
    apply hI μ
    have : ((∑ j, μ j • (⟨t j, ht j⟩ : D.B H) : D.B H) : (Fin d → F) × Z) ∈ T0 β d D.w := hμ
    simpa using this
  obtain ⟨μ, hμ⟩ := indMod_span T' _ hI' (by rw [hf, hT']) ⟨_, hpB⟩
  have h1 : ((c, h.z) : (Fin d → F) × Z) + ∑ j, μ j • t j ∈ T0 β d D.w := by
    have : (((⟨(c, h.z), hpB⟩ : D.B H) + ∑ j, μ j • (⟨t j, ht j⟩ : D.B H) : D.B H) :
      (Fin d → F) × Z) ∈ T0 β d D.w := hμ
    simpa using this
  exact ⟨μ, (eq_of_add (mem_T0.mp h1).1).symm⟩

theorem mem_closure_iff {m : ℕ} (x : Fin k → E β) (t : Fin m → (Fin d → F) × Z)
    (hw : ∀ i, (x i).v = D.w i) (p : (Fin d → F) × Z)
    (hp : emb β D.ρ p ∈ Subgroup.closure (Set.range (D.tup x t))) :
    ∃ μ : Fin m → F, p + ∑ j, μ j • t j ∈ T0 β d D.w := by
  obtain ⟨n, hn, h⟩ := exists_ev _ hp
  have hv := congrArg E.v h
  have hz := congrArg E.z h
  have hsum : ∑ j, n.v (.inr j) • (emb β D.ρ (t j)).v = D.ρ (∑ j, n.v (.inr j) • t j).1 := by
    rw [Prod.fst_sum, map_sum]; simp [emb]
  rw [tup, ev_sum_v, hsum] at hv
  simp only [hw] at hv
  have h1 : ∑ i, n.v (.inl i) • D.w i = D.ρ (p.1 + (∑ j, n.v (.inr j) • t j).1) := by
    rw [map_add]
    apply eq_of_add
    rw [← add_assoc, add_right_comm, hv]
    exact add_self' _
  have hN : (fun i => n.v (.inl i)) = 0 := by
    apply D.noRad
    · rw [h1]; exact D.rr _ _
    · intro i
      rw [h1]
      rcases D.line (p.1 + (∑ j, n.v (.inr j) • t j).1) with h | h <;> rw [h]
      · simp
      · exact D.perp i
  have h0 : ∀ i, n.v (.inl i) = 0 := fun i => congrFun hN i
  have h2 : p.1 + (∑ j, n.v (.inr j) • t j).1 = 0 := by
    apply D.inj
    rw [← h1, map_zero]; simp [h0]
  have hx' : (fun i => (x i).v) = D.w := funext hw
  rw [tup, ev_sum_z x _ D.r D.sing (by intro i; rw [hw]; exact D.perp i) (fun j => D.line _) n hn h0,
    hx'] at hz
  refine ⟨fun j => n.v (.inr j), mem_T0.mpr ⟨h2, (mem_Th β).mpr ⟨_, sym11 hn h0, ?_⟩⟩⟩
  rw [Prod.snd_add, Prod.snd_sum]
  apply eq_of_add
  change _ = p.2 at hz
  rw [← hz]
  simp only [emb, Prod.smul_snd]
  rw [show ∀ a b : Z, b + (a + b + a) = (a + a) + (b + b) by intros; abel, add_self', add_self',
    add_zero]

theorem over_closure {m : ℕ} (x : Fin k → E β) (t : Fin m → (Fin d → F) × Z)
    (hw : ∀ i, (x i).v = D.w i) (hs : Span t) :
    D.Over (Subgroup.closure (Set.range (D.tup x t))) := by
  have hsum : ∀ μ : Fin m → F,
      ∑ j, μ j • (emb β D.ρ (t j)).v = D.ρ (∑ j, μ j • t j).1 := by
    intro μ
    rw [Prod.fst_sum, map_sum]; simp [emb]
  intro v
  constructor
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨n, hn, rfl⟩ := exists_ev _ hh
    refine ⟨fun i => n.v (.inl i), (∑ j, n.v (.inr j) • t j).1, ?_⟩
    rw [tup, ev_sum_v, hsum (fun j => n.v (.inr j))]
    simp only [hw]
  · rintro ⟨N, c, rfl⟩
    obtain ⟨μ, rfl⟩ := hs c
    obtain ⟨n, hn, h⟩ := exists_mem_S (Sum.elim N μ)
    refine ⟨ev (D.tup x t) n, ev_mem_closure _ hn, ?_⟩
    rw [tup, ev_sum_v, h]
    simp only [Sum.elim_inl, Sum.elim_inr, hw, hsum]

theorem finrank_closure {m : ℕ} (x : Fin k → E β) (t : Fin m → (Fin d → F) × Z)
    (hw : ∀ i, (x i).v = D.w i) (hI : IndMod (T0 β d D.w) t) :
    Module.finrank F (D.B (Subgroup.closure (Set.range (D.tup x t)))) =
      Module.finrank F (Th β D.w) + m := by
  set C := Subgroup.closure (Set.range (D.tup x t)) with hC
  have hxC : ∀ i, x i ∈ C := fun i => Subgroup.subset_closure ⟨.inl i, rfl⟩
  have htC : ∀ j, t j ∈ D.B C := fun j => Subgroup.subset_closure ⟨.inr j, rfl⟩
  have hT := D.T0_le C x hxC hw
  let T' : Submodule F (D.B C) := (T0 β d D.w).submoduleOf (D.B C)
  have hT' : Module.finrank F T' = Module.finrank F (Th β D.w) := by
    rw [← finrank_T0 d D.w]
    exact (Submodule.submoduleOfEquivOfLe hT).finrank_eq
  rw [← hT']
  apply indMod_finrank T' (fun j => (⟨t j, htC j⟩ : D.B C))
  · intro μ hμ
    apply hI μ
    have : ((∑ j, μ j • (⟨t j, htC j⟩ : D.B C) : D.B C) : (Fin d → F) × Z) ∈ T0 β d D.w := hμ
    simpa using this
  · rintro ⟨p, hp⟩
    obtain ⟨μ, hμ⟩ := D.mem_closure_iff x t hw p hp
    refine ⟨μ, ?_⟩
    change (((⟨p, hp⟩ : D.B C) + ∑ j, μ j • (⟨t j, htC j⟩ : D.B C) : D.B C) :
      (Fin d → F) × Z) ∈ T0 β d D.w
    simpa using hμ

end Dat
end K1920
