/-
Kourovka Notebook, Problem 3.22 (V. I. Kuz'minov): the answer is "no", in ZFC.

The example is the one described in S. Corson's letter of 26 August 2024 (Kourovka Notebook,
21st ed.): `A = ℤ^X / N` with `|X| = ℵ₁` and `N` the functions with countable support.
The proof below is independent of the public proof in facebookresearch/atlas-lean.
-/
module

public import Kourovka322.Forms

@[expose] public section

namespace Kourovka322

open Filter Cardinal

/-! ### Homomorphisms from `ℤ^ℕ` and from `ℤ^X` to `ℤ` -/

/-- A weak form of Specker's theorem: a homomorphism `ℤ^ℕ → ℤ` kills some unit vector. -/
theorem exists_single_eq_zero (ψ : (ℕ → ℤ) →+ ℤ) : ∃ n, ψ (Pi.single n 1) = 0 := by
  by_contra! hb
  let b (n : ℕ) : ℤ := ψ (Pi.single n 1)
  let m (n : ℕ) : ℤ := ∏ i ∈ Finset.range n, (|b i| + 1)
  have hm0 (n : ℕ) : m n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity
  have hmdvd {k n : ℕ} (h : k ≤ n) : m k ∣ m n :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono h)
  let S (ε : ℕ → Bool) : ℕ → ℤ := fun n ↦ if ε n then m n else 0
  have hnotinj : ¬ Function.Injective fun ε ↦ ψ (S ε) := by
    intro h
    have h1 : #(ℕ → Bool) ≤ ℵ₀ := mk_le_aleph0_iff.mpr h.countable
    have h2 : #(ℕ → Bool) = 𝔠 := by simp
    exact absurd (h2 ▸ h1) (not_le.mpr aleph0_lt_continuum)
  obtain ⟨ε, δ, heq, hne⟩ : ∃ ε δ, ψ (S ε) = ψ (S δ) ∧ ε ≠ δ := by
    simpa [Function.Injective] using hnotinj
  classical
  have hex : ∃ n, ε n ≠ δ n := Function.ne_iff.mp hne
  let n := Nat.find hex
  have hn : ε n ≠ δ n := Nat.find_spec hex
  have hlt (k : ℕ) (hk : k < n) : ε k = δ k := not_not.mp (Nat.find_min hex hk)
  -- the difference is `± m n` at `n`, zero before `n`, and divisible by `m (n+1)` after `n`
  have hdvd (k : ℕ) (hk : n < k) : m (n + 1) ∣ S ε k - S δ k := by
    have : m (n + 1) ∣ m k := hmdvd hk
    apply dvd_sub <;> · dsimp only [S]; split <;> simp [this]
  choose! q hq using hdvd
  let y : ℕ → ℤ := fun k ↦ if n < k then q k else 0
  have hdecomp : S ε - S δ = (S ε n - S δ n) • Pi.single n (1 : ℤ) + m (n + 1) • y := by
    funext k
    rcases lt_trichotomy k n with h | h | h
    · simp [S, y, hlt k h, h.ne, h.not_gt]
    · subst h; simp [y]
    · simp [y, h, h.ne', hq k h]
  have h0 : (S ε n - S δ n) * b n + m (n + 1) * ψ y = 0 := by
    have := congrArg ψ hdecomp
    rw [map_sub, heq, sub_self, map_add, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul] at this
    exact this.symm
  have hpm : S ε n - S δ n = m n ∨ S ε n - S δ n = - m n := by
    dsimp only [S]
    cases h1 : ε n <;> cases h2 : δ n <;> simp_all
  have hms : m (n + 1) = m n * (|b n| + 1) := Finset.prod_range_succ _ _
  have hd : |b n| + 1 ∣ b n := by
    apply (mul_dvd_mul_iff_left (hm0 n)).mp
    rw [← hms]
    rcases hpm with h | h <;> rw [h] at h0
    · exact ⟨-ψ y, by linarith⟩
    · exact ⟨ψ y, by linarith⟩
  exact hb n (Int.eq_zero_of_abs_lt_dvd hd (by linarith))

/-- If `u n x = 0` for all large `n` (depending on `x`), a homomorphism `ℤ^X → ℤ` kills some
`u n`. -/
theorem exists_apply_eq_zero {X : Type} (φ : (X → ℤ) →+ ℤ) (u : ℕ → X → ℤ)
    (hu : ∀ x, ∃ N, ∀ n ≥ N, u n x = 0) : ∃ n, φ (u n) = 0 := by
  classical
  choose N hN using hu
  let σ : (ℕ → ℤ) →+ (X → ℤ) := AddMonoidHom.mk'
    (fun a x ↦ ∑ n ∈ Finset.range (N x), a n * u n x) fun a b ↦ by
      funext x; simp [add_mul, Finset.sum_add_distrib]
  have hσ (n : ℕ) : σ (Pi.single n 1) = u n := by
    funext x
    change ∑ k ∈ Finset.range (N x), (Pi.single n 1 : ℕ → ℤ) k * u k x = u n x
    by_cases h : n < N x
    · rw [Finset.sum_eq_single n (fun k _ hk ↦ by simp [hk]) (fun h' ↦ by simp [h] at h')]
      simp
    · rw [hN x n (not_lt.mp h)]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have : k ≠ n := fun hkn ↦ h (hkn ▸ Finset.mem_range.mp hk)
      simp [this]
  obtain ⟨n, hn⟩ := exists_single_eq_zero (φ.comp σ)
  exact ⟨n, by rw [← hσ n]; exact hn⟩

theorem indicator_split {X : Type} (W T : Set X) (f : X → ℤ) :
    W.indicator f = (W ∩ T).indicator f + (W ∩ Tᶜ).indicator f := by
  classical
  funext x
  rw [Pi.add_apply]
  by_cases h1 : x ∈ W <;> by_cases h2 : x ∈ T <;> simp [Set.indicator, h1, h2]

/-- If `X` embeds in the Cantor space, a homomorphism `ℤ^X → ℤ` that kills all functions with
countable support is zero. -/
theorem hom_eq_zero {X : Type} (ι : X → ℕ → Bool) (hι : Function.Injective ι)
    (φ : (X → ℤ) →+ ℤ) (hφ : ∀ f : X → ℤ, (Function.support f).Countable → φ f = 0) : φ = 0 := by
  classical
  by_contra hne
  obtain ⟨f, hf⟩ : ∃ f, φ f ≠ 0 := by
    by_contra! h; exact hne (AddMonoidHom.ext h)
  let Good (W : Set X) : Prop := φ (W.indicator f) ≠ 0
  -- halve the set again and again, keeping `φ (f restricted to W) ≠ 0`
  let half (n : ℕ) (W : Set X) : Set X :=
    if Good (W ∩ {x | ι x n = true}) then W ∩ {x | ι x n = true} else W ∩ {x | ι x n = true}ᶜ
  let W (n : ℕ) : Set X := Nat.rec Set.univ half n
  have hWs (n : ℕ) : W (n + 1) = half n (W n) := rfl
  have hgood (n : ℕ) : Good (W n) := by
    induction n with
    | zero => change φ (Set.univ.indicator f) ≠ 0; rwa [Set.indicator_univ]
    | succ n ih =>
      rw [hWs]
      by_cases h : Good (W n ∩ {x | ι x n = true})
      · simpa only [half, ite_eq_left h] using h
      · simp only [half, ite_eq_right h]
        intro h'
        apply ih
        have hsplit := indicator_split (W n) {x | ι x n = true} f
        rw [hsplit, map_add, not_not.mp h, h', add_zero]
  have hanti : Antitone W := antitone_nat_of_succ_le fun n ↦ by
    rw [hWs]; dsimp only [half]; split <;> exact Set.inter_subset_left
  have hagree (n : ℕ) (x y : X) (hx : x ∈ W (n + 1)) (hy : y ∈ W (n + 1)) : ι x n = ι y n := by
    rw [hWs] at hx hy
    dsimp only [half] at hx hy
    split at hx
    · rw [ite_eq_left ‹_›] at hy
      exact hx.2.trans hy.2.symm
    · rw [ite_eq_right ‹_›] at hy
      exact (Bool.eq_false_of_not_eq_true hx.2).trans (Bool.eq_false_of_not_eq_true hy.2).symm
  let K : Set X := ⋂ n, W n
  have hK : K.Subsingleton := fun x hx y hy ↦ hι (funext fun n ↦
    hagree n x y (Set.mem_iInter.mp hx (n + 1)) (Set.mem_iInter.mp hy (n + 1)))
  have hK0 : φ (K.indicator f) = 0 :=
    hφ _ (hK.countable.mono Set.support_indicator_subset)
  obtain ⟨n, hn⟩ := exists_apply_eq_zero φ (fun n ↦ (W n).indicator f - K.indicator f) fun x ↦ by
    by_cases hx : x ∈ K
    · exact ⟨0, fun n _ ↦ by simp [hx, Set.mem_iInter.mp hx n]⟩
    · obtain ⟨N, hN⟩ : ∃ N, x ∉ W N := by simpa [K] using hx
      refine ⟨N, fun n hn ↦ ?_⟩
      have hxn : x ∉ W n := fun h ↦ hN (hanti hn h)
      simp [hx, hxn]
  rw [map_sub, hK0, sub_zero] at hn
  exact hgood n hn

/-! ### The group -/

/-- `N`: the elements of `ℤ^X` with countable support. -/
def countableSupp (X : Type) : AddSubgroup (X → ℤ) where
  carrier := {f | (Function.support f).Countable}
  zero_mem' := by simp
  add_mem' hf hg := (hf.union hg).mono (Function.support_add _ _)
  neg_mem' {f} hf := by
    change (Function.support (-f)).Countable
    rwa [Function.support_neg]

/-- `ℤ^X / N`. -/
abbrev Q (X : Type) : Type := (X → ℤ) ⧸ countableSupp X

/-- Two functions have the same class iff they agree outside a countable set. -/
theorem mk_eq_mk_iff {X : Type} (f g : X → ℤ) :
    (QuotientAddGroup.mk f : Q X) = QuotientAddGroup.mk g ↔ {x | f x ≠ g x}.Countable := by
  rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
  change (Function.support (f - g)).Countable ↔ _
  simp [Function.support, sub_eq_zero]

theorem nontrivial_Q (X : Type) [Uncountable X] : Nontrivial (Q X) := by
  refine nontrivial_of_ne (QuotientAddGroup.mk fun _ ↦ 1) (QuotientAddGroup.mk fun _ ↦ 0) ?_
  rw [Ne, mk_eq_mk_iff]
  simpa using Set.not_countable_univ (α := X)

theorem locallyPureFree_Q (X : Type) : LocallyPureFree (Q X) := by
  classical
  intro S
  -- lift the elements of `S` to functions and collect them in one map `r : X → ℤ^S`
  choose f hf using fun i : S ↦ QuotientAddGroup.mk_surjective (s := countableSupp X) i.val
  let r (x : X) (i : S) : ℤ := f i x
  -- the values that `r` takes uncountably often, and the lattice they span
  let T : Set (S → ℤ) := {v | ¬ (r ⁻¹' {v}).Countable}
  let L : Submodule ℤ (S → ℤ) := Submodule.span ℤ T
  have hTL {v} (hv : v ∈ T) : v ∈ L := Submodule.subset_span hv
  have hbad : {x | r x ∉ T}.Countable := by
    refine (Set.countable_iUnion (ι := {v // v ∉ T}) (t := fun v ↦ r ⁻¹' {v.1})
      fun v ↦ not_not.mp v.2).mono fun x hx ↦ ?_
    exact Set.mem_iUnion.mpr ⟨⟨r x, hx⟩, rfl⟩
  -- outside a countable set we can still hit every `v ∈ T`
  have hhit {C : Set X} (hC : C.Countable) {v} (hv : v ∈ T) : ∃ x, x ∉ C ∧ r x = v := by
    by_contra! h
    exact hv (hC.mono fun x hx ↦ by_contra fun hxC ↦ h x hxC hx)
  -- divisibility of a functional on `L` can be tested on `T`
  have htest (n : ℤ) (α : L →ₗ[ℤ] ℤ) (h : ∀ v (hv : v ∈ T), n ∣ α ⟨v, hTL hv⟩) (w : L) :
      n ∣ α w := by
    obtain ⟨w, hw⟩ := w
    induction hw using Submodule.span_induction with
    | mem v hv => exact h v hv
    | zero => exact (map_zero α).symm ▸ dvd_zero n
    | add v w hv hw h1 h2 =>
      have : α ⟨v + w, add_mem hv hw⟩ = α ⟨v, hv⟩ + α ⟨w, hw⟩ := map_add α ⟨v, hv⟩ ⟨w, hw⟩
      exact this ▸ dvd_add h1 h2
    | smul z v hv h1 =>
      have : α ⟨z • v, L.smul_mem z hv⟩ = z * α ⟨v, hv⟩ := map_smul α z ⟨v, hv⟩
      exact this ▸ h1.mul_left z
  -- the dual lattice maps to `ℤ^X` by composition with `r`
  let g : (L →ₗ[ℤ] ℤ) →ₗ[ℤ] (X → ℤ) :=
    { toFun := fun α x ↦ if h : r x ∈ L then α ⟨r x, h⟩ else 0
      map_add' := fun α β ↦ by funext x; dsimp; split <;> simp
      map_smul' := fun z α ↦ by funext x; dsimp; split <;> simp }
  have hg (α : L →ₗ[ℤ] ℤ) (x : X) (h : r x ∈ L) : g α x = α ⟨r x, h⟩ := dite_eq_left h
  have hgT (α : L →ₗ[ℤ] ℤ) (x : X) (v) (hv : v ∈ T) (h : r x = v) :
      g α x = α ⟨v, hTL hv⟩ := by subst h; exact hg α x (hTL hv)
  let G : (L →ₗ[ℤ] ℤ) →ₗ[ℤ] Q X := (QuotientAddGroup.mk' (countableSupp X)).toIntLinearMap ∘ₗ g
  have hG (α : L →ₗ[ℤ] ℤ) : G α = QuotientAddGroup.mk (g α) := rfl
  have hGinj : Function.Injective G := by
    rw [injective_iff_map_eq_zero]
    intro α hα
    have hc : {x | g α x ≠ 0}.Countable := (mk_eq_mk_iff (g α) 0).mp hα
    refine LinearMap.ext fun w ↦ zero_dvd_iff.mp (htest 0 α (fun v hv ↦ ?_) w)
    obtain ⟨x, hx, hxv⟩ := hhit hc hv
    rw [← hgT α x v hv hxv]
    exact zero_dvd_iff.mpr (not_not.mp hx)
  have : Module.Free ℤ L := Module.Free.of_basis (Submodule.basisOfPid (Pi.basisFun ℤ S) L).2
  refine ⟨(LinearMap.range G).toAddSubgroup, ?_, ?_, ?_, ?_⟩
  · -- `S` is contained in the image: use the coordinate functionals
    intro a ha
    let i : S := ⟨a, ha⟩
    refine ⟨(LinearMap.proj i : (S → ℤ) →ₗ[ℤ] ℤ) ∘ₗ L.subtype, ?_⟩
    rw [hG, show a = QuotientAddGroup.mk (f i) from (hf i).symm, mk_eq_mk_iff]
    refine hbad.mono ?_
    intro x hx hxT
    apply hx
    rw [hg _ x (hTL hxT)]
    rfl
  · -- the image is pure
    rintro n a ⟨α, hα⟩
    by_cases hn : n = 0
    · subst hn; exact ⟨0, zero_mem _, by simp⟩
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective (s := countableSupp X) a
    have hc : {x | g α x ≠ (n • u) x}.Countable := (mk_eq_mk_iff (g α) (n • u)).mp hα
    have hdvd := htest n α fun v hv ↦ by
      obtain ⟨x, hx, hxv⟩ := hhit hc hv
      rw [← hgT α x v hv hxv, not_not.mp hx]
      exact ⟨u x, rfl⟩
    choose q hq using hdvd
    let β : L →ₗ[ℤ] ℤ :=
      { toFun := q
        map_add' := fun v w ↦ mul_left_cancel₀ hn (by
          rw [← hq, mul_add, ← hq, ← hq, map_add])
        map_smul' := fun z v ↦ mul_left_cancel₀ hn (by
          rw [← hq, map_smul, RingHom.id_apply, smul_eq_mul, smul_eq_mul, mul_left_comm, ← hq]) }
    have hβ : α = n • β := LinearMap.ext hq
    exact ⟨G β, ⟨β, rfl⟩, by rw [← map_smul, ← hβ, hα]⟩
  · exact (Submodule.fg_iff_addSubgroup_fg _).mp (Submodule.fg_range G)
  · exact Module.Free.of_equiv (LinearEquiv.ofInjective G hGinj)

theorem hom_Q_eq_zero {X : Type} (ι : X → ℕ → Bool) (hι : Function.Injective ι)
    (φ : Q X →+ ℤ) : φ = 0 := by
  have h := hom_eq_zero ι hι (φ.comp (QuotientAddGroup.mk' (countableSupp X))) fun f hf ↦ by
    change φ (QuotientAddGroup.mk f) = 0
    rw [(QuotientAddGroup.eq_zero_iff f).mpr hf, map_zero]
  ext f
  exact DFunLike.congr_fun h f

/-- **Corson's example, exactly as in the Notebook.** Let `|X| = ℵ₁`. In `A = ℤ^X / N` every
finite set lies in a pure finitely generated free subgroup, `A` is not zero, the only
homomorphism `A → ℤ` is zero, and `A` has no direct summand isomorphic to `ℤ`. -/
theorem corson_example (X : Type) (hX : #X = ℵ₁) :
    Nontrivial (Q X) ∧ LocallyPureFree (Q X) ∧ (∀ φ : Q X →+ ℤ, φ = 0) ∧ ¬ HasZSummand (Q X) := by
  have : Uncountable X := by
    rw [← aleph0_lt_mk_iff, hX]; exact aleph0_lt_aleph_one
  obtain ⟨ι⟩ : Nonempty (X ↪ (ℕ → Bool)) := by
    have h : #X ≤ #(ℕ → Bool) := by
      rw [hX]; simpa using aleph_one_le_continuum
    exact h
  have hz := hom_Q_eq_zero ι ι.injective
  exact ⟨nontrivial_Q X, locallyPureFree_Q X, hz,
    fun h ↦ let ⟨ψ, hψ⟩ := (hasZSummand_iff _).mp h; hψ (hz ψ)⟩

/-- **Kourovka Notebook 3.22: the answer is no**, for both forms of the question. -/
theorem kourovka_3_22 : ¬ FirstForm ∧ ¬ FirstFormPoset ∧ ¬ SecondForm := by
  have h2 : ¬ SecondForm := fun h ↦ by
    obtain ⟨h1, h2, -, h3⟩ := corson_example (ℵ₁ : Cardinal.{0}).out (mk_out _)
    exact h3 (h _ h1 h2)
  exact ⟨fun h ↦ h2 (forms_equivalent.1.mp h), fun h ↦ h2 (forms_equivalent.2.mp h), h2⟩

end Kourovka322
