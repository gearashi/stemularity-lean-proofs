module

public import Mathlib

@[expose] public section

/-! The group theory, for an abstract finite group: a counting argument that replaces the
classification of maximal subgroups, and the reduction of Kourovka 8.75 to four facts. -/

namespace Derangement875

section Counting

variable {M : Type*} [Group M] [Finite M] (H : Subgroup M)

/-- If `H` meets each of its other conjugates trivially and has two different involutions,
then `H` is the whole group. -/
theorem eq_top_of_trivial_intersections {z₁ z₂ : M} (h₁ : z₁ ∈ H) (h₂ : z₂ ∈ H) (hne : z₁ ≠ z₂)
    (h₁' : z₁ ≠ 1) (h₂' : z₂ ≠ 1) (hi₁ : z₁ * z₁ = 1) (hi₂ : z₂ * z₂ = 1)
    (hTI : ∀ m, m ∉ H → ∀ h ∈ H, m⁻¹ * h * m ∈ H → h = 1) : H = ⊤ := by
  classical
  -- `g` fixes the coset `p`
  let F : M → M ⧸ H → Prop := fun g p => p.out⁻¹ * g * p.out ∈ H
  have huniq : ∀ g p q, g ≠ 1 → F g p → F g q → p = q := by
    intro g p q hg hp hq
    by_contra hpq
    have hk : p.out⁻¹ * q.out ∉ H := by
      intro hk
      apply hpq
      rw [← QuotientGroup.out_eq' p, ← QuotientGroup.out_eq' q]
      exact QuotientGroup.eq.2 hk
    have h3 := hTI _ hk _ hp (by
      have : (p.out⁻¹ * q.out)⁻¹ * (p.out⁻¹ * g * p.out) * (p.out⁻¹ * q.out) =
          q.out⁻¹ * g * q.out := by group
      rw [this]; exact hq)
    apply hg
    have : g = p.out * (p.out⁻¹ * g * p.out) * p.out⁻¹ := by group
    rw [this, h3]; group
  let o : M ⧸ H := ((1 : M) : M ⧸ H)
  have ho : o.out ∈ H := by
    have : ((o.out : M) : M ⧸ H) = ((1 : M) : M ⧸ H) := QuotientGroup.out_eq' o
    have := QuotientGroup.eq.1 this
    simpa using H.inv_mem this
  have hFo : ∀ g, F g o ↔ g ∈ H := by
    intro g
    show o.out⁻¹ * g * o.out ∈ H ↔ g ∈ H
    rw [H.mul_mem_cancel_right ho, H.mul_mem_cancel_left (H.inv_mem ho)]
  let zz : Bool → M := fun b => if b then z₁ else z₂
  have hzH : ∀ b, zz b ∈ H := by intro b; cases b <;> simp [zz, h₁, h₂]
  have hz1 : ∀ b, zz b ≠ 1 := by intro b; cases b <;> simp [zz, h₁', h₂']
  have hzi : ∀ b, zz b * zz b = 1 := by intro b; cases b <;> simp [zz, hi₁, hi₂]
  have hzinj : ∀ b c, zz b = zz c → b = c := by
    intro b c; cases b <;> cases c <;> simp [zz, hne, hne.symm]
  -- the involution `zz b` moved to the coset `p`
  let t : M ⧸ H → Bool → M := fun p b => p.out * zz b * p.out⁻¹
  have htF : ∀ p b, F (t p b) p := by
    intro p b
    show p.out⁻¹ * (p.out * zz b * p.out⁻¹) * p.out ∈ H
    have : p.out⁻¹ * (p.out * zz b * p.out⁻¹) * p.out = zz b := by group
    rw [this]; exact hzH b
  have ht1 : ∀ p b, t p b ≠ 1 := by
    intro p b h
    apply hz1 b
    have : zz b = p.out⁻¹ * t p b * p.out := by simp only [t]; group
    rw [this, h]; group
  have hti : ∀ p b, t p b * t p b = 1 := by
    intro p b
    have : t p b * t p b = p.out * (zz b * zz b) * p.out⁻¹ := by simp only [t]; group
    rw [this, hzi]; group
  have htH : ∀ p b, p ≠ o → t p b ∉ H := by
    intro p b hp h
    exact hp (huniq _ _ _ (ht1 p b) (htF p b) ((hFo _).2 h))
  -- products of `z₁` with an involution outside `H` fix no coset
  have hw1 : ∀ p b, p ≠ o → z₁ * t p b ≠ 1 := by
    intro p b hp h
    apply htH p b hp
    have : t p b = z₁⁻¹ := (inv_eq_of_mul_eq_one_right h).symm
    rw [this]; exact H.inv_mem h₁
  have hwF : ∀ p b q, p ≠ o → ¬ F (z₁ * t p b) q := by
    intro p b q hp hq
    have hz₁inv : z₁⁻¹ = z₁ := inv_eq_of_mul_eq_one_right hi₁
    -- `z₁` moves `q` to a coset that is fixed as well
    have hq' : F (z₁ * t p b) (((z₁ * q.out : M)) : M ⧸ H) := by
      set r : M ⧸ H := ((z₁ * q.out : M) : M ⧸ H)
      have hr : (z₁ * q.out)⁻¹ * r.out ∈ H :=
        QuotientGroup.eq.1 (QuotientGroup.out_eq' r).symm
      have h5 : (z₁ * q.out)⁻¹ * (z₁ * t p b) * (z₁ * q.out) ∈ H := by
        have h6 : (z₁ * t p b)⁻¹ = t p b * z₁ := by
          rw [mul_inv_rev, hz₁inv, inv_eq_of_mul_eq_one_right (hti p b)]
        have h7 : (z₁ * q.out)⁻¹ * (z₁ * t p b) * (z₁ * q.out) =
            q.out⁻¹ * (z₁ * t p b)⁻¹ * q.out := by
          rw [h6, mul_inv_rev, hz₁inv]
          calc q.out⁻¹ * z₁ * (z₁ * t p b) * (z₁ * q.out)
              = q.out⁻¹ * (z₁ * z₁) * t p b * z₁ * q.out := by group
            _ = q.out⁻¹ * (t p b * z₁) * q.out := by rw [hi₁]; group
        have h8 : q.out⁻¹ * (z₁ * t p b)⁻¹ * q.out = (q.out⁻¹ * (z₁ * t p b) * q.out)⁻¹ := by group
        rw [h7, h8]; exact H.inv_mem hq
      show r.out⁻¹ * (z₁ * t p b) * r.out ∈ H
      have h9 : r.out⁻¹ * (z₁ * t p b) * r.out =
          ((z₁ * q.out)⁻¹ * r.out)⁻¹ * ((z₁ * q.out)⁻¹ * (z₁ * t p b) * (z₁ * q.out)) *
            ((z₁ * q.out)⁻¹ * r.out) := by group
      rw [h9]
      exact H.mul_mem (H.mul_mem (H.inv_mem hr) h5) hr
    have hqq := huniq _ _ _ (hw1 p b hp) hq hq'
    have hz₁q : F z₁ q := by
      have := QuotientGroup.eq.1 ((QuotientGroup.out_eq' q).trans hqq)
      show q.out⁻¹ * z₁ * q.out ∈ H
      rwa [mul_assoc]
    have hqo : q = o := huniq _ _ _ h₁' hz₁q ((hFo _).2 h₁)
    subst hqo
    have h10 := (hFo _).1 hq
    exact htH p b hp ((H.mul_mem_cancel_left h₁).1 h10)
  -- the injection used for counting
  let f : ((M ⧸ H) × {h : H // h ≠ 1}) ⊕ (({p : M ⧸ H // p ≠ o} × Bool) ⊕ Unit) → M := fun a =>
    match a with
    | .inl (p, h) => p.out * (h.1 : M) * p.out⁻¹
    | .inr (.inl (p, b)) => z₁ * t p.1 b
    | .inr (.inr ()) => 1
  have hAF : ∀ (p : M ⧸ H) (h : {h : H // h ≠ 1}), F (p.out * (h.1 : M) * p.out⁻¹) p := by
    intro p h
    show p.out⁻¹ * (p.out * (h.1 : M) * p.out⁻¹) * p.out ∈ H
    have : p.out⁻¹ * (p.out * (h.1 : M) * p.out⁻¹) * p.out = (h.1 : M) := by group
    rw [this]; exact h.1.2
  have hA1 : ∀ (p : M ⧸ H) (h : {h : H // h ≠ 1}), p.out * (h.1 : M) * p.out⁻¹ ≠ 1 := by
    intro p h h'
    apply h.2
    have : (h.1 : M) = p.out⁻¹ * (p.out * (h.1 : M) * p.out⁻¹) * p.out := by group
    rw [h'] at this
    apply Subtype.ext
    rw [this]; simp
  have hf : Function.Injective f := by
    rintro (⟨p, h⟩ | ⟨p, b⟩ | ⟨⟩) (⟨q, k⟩ | ⟨q, c⟩ | ⟨⟩) heq
    · have heq : p.out * (h.1 : M) * p.out⁻¹ = q.out * (k.1 : M) * q.out⁻¹ := heq
      have hpq : p = q := huniq _ _ _ (hA1 p h) (hAF p h) (heq ▸ hAF q k)
      subst hpq
      have : (h.1 : M) = k.1 := by simpa using heq
      have : h = k := Subtype.ext (Subtype.ext this)
      rw [this]
    · have heq : p.out * (h.1 : M) * p.out⁻¹ = z₁ * t q.1 c := heq
      exact absurd (heq ▸ hAF p h) (hwF q.1 c p q.2)
    · exact absurd heq (hA1 p h)
    · have heq : z₁ * t p.1 b = q.out * (k.1 : M) * q.out⁻¹ := heq
      exact absurd (heq ▸ hAF q k) (hwF p.1 b q p.2)
    · have heq : t p.1 b = t q.1 c := mul_left_cancel heq
      have hpq : p.1 = q.1 := huniq _ _ _ (ht1 p.1 b) (htF p.1 b) (heq ▸ htF q.1 c)
      have hpq : p = q := Subtype.ext hpq
      subst hpq
      have : zz b = zz c := by simpa [t] using heq
      rw [hzinj _ _ this]
    · exact absurd heq (hw1 p.1 b p.2)
    · exact absurd heq.symm (hA1 q k)
    · exact absurd heq.symm (hw1 q.1 c q.2)
    · rfl
  have hcard := Nat.card_le_card_of_injective f hf
  have hsub1 : Nat.card {h : H // h ≠ 1} + 1 = Nat.card H := by
    have := Fintype.ofFinite H
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    have : 0 < Fintype.card H := Fintype.card_pos
    simp; omega
  have hsub2 : Nat.card {p : M ⧸ H // p ≠ o} + 1 = Nat.card (M ⧸ H) := by
    have := Fintype.ofFinite (M ⧸ H)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    have : 0 < Fintype.card (M ⧸ H) := Fintype.card_pos_iff.2 ⟨o⟩
    simp; omega
  rw [Nat.card_sum, Nat.card_sum, Nat.card_prod, Nat.card_prod,
    Subgroup.card_eq_card_quotient_mul_card_subgroup H, ← hsub1, ← hsub2] at hcard
  simp only [Nat.card_eq_fintype_card (α := Bool), Nat.card_eq_fintype_card (α := Unit),
    Fintype.card_bool, Fintype.card_unit] at hcard
  have hzero : Nat.card {p : M ⧸ H // p ≠ o} = 0 := by nlinarith
  rw [← Subgroup.index_eq_one, Subgroup.index, ← hsub2, hzero]

end Counting

section Reduction

/-- Kourovka Notebook 8.75, asked by J. G. Thompson: for every finite primitive permutation group
`G` on `Ω` and any two different points `α, β` there is `g` in `G` that sends `α` to `β` and
fixes no point. -/
def Question875 : Prop :=
  ∀ (Ω : Type) [Finite Ω] (G : Subgroup (Equiv.Perm Ω)), MulAction.IsPreprimitive G Ω →
    ∀ α β : Ω, α ≠ β → ∃ g : G, g • α = β ∧ ∀ ω : Ω, g • ω ≠ ω

/-- A maximal subgroup `H` of a finite group `G` and an element `x` outside `H` such that every
element of `x H` is conjugate to an element of `H` answer the question in the negative. -/
theorem not_question_of_coset {G : Type} [Group G] [Finite G] (H : Subgroup G) (hH : IsCoatom H)
    (x : G) (hx : x ∉ H) (hcov : ∀ h ∈ H, ∃ c : G, c⁻¹ * (x * h) * c ∈ H) : ¬ Question875 := by
  intro hQ
  let φ : G →* Equiv.Perm (G ⧸ H) := MulAction.toPermHom G (G ⧸ H)
  have hprim : MulAction.IsPreprimitive G (G ⧸ H) := by
    have : Nontrivial (G ⧸ H) := ⟨((x : G) : G ⧸ H), ((1 : G) : G ⧸ H), by
      intro h; apply hx; simpa using H.inv_mem (QuotientGroup.eq.1 h)⟩
    rw [← MulAction.isCoatom_stabilizer_iff_preprimitive G ((1 : G) : G ⧸ H)]
    rwa [MulAction.stabilizer_quotient]
  have hprim' : MulAction.IsPreprimitive φ.range (G ⧸ H) := by
    let f : (G ⧸ H) →ₑ[φ.rangeRestrict] (G ⧸ H) := { toFun := id, map_smul' := fun g p => rfl }
    exact MulAction.IsPreprimitive.of_surjective (f := f) Function.surjective_id
  obtain ⟨g, hg1, hg2⟩ := hQ (G ⧸ H) φ.range hprim' ((1 : G) : G ⧸ H) ((x : G) : G ⧸ H) (by
    intro h; apply hx; simpa using (QuotientGroup.eq.1 h))
  obtain ⟨_, ⟨g, rfl⟩⟩ := g
  have h1 : ((g : G) : G ⧸ H) = ((x : G) : G ⧸ H) := by
    have : φ g ((1 : G) : G ⧸ H) = ((g * 1 : G) : G ⧸ H) := rfl
    rw [mul_one] at this
    rw [← this]; exact hg1
  have h2 : x⁻¹ * g ∈ H := QuotientGroup.eq.1 h1.symm
  obtain ⟨c, hc⟩ := hcov _ h2
  apply hg2 ((c : G) : G ⧸ H)
  show ((g * c : G) : G ⧸ H) = ((c : G) : G ⧸ H)
  apply Eq.symm
  apply QuotientGroup.eq.2
  have : c⁻¹ * (x * (x⁻¹ * g)) * c = c⁻¹ * (g * c) := by group
  rwa [this] at hc

variable {Γ : Type} [Group Γ] [Finite Γ] {s y x : Γ}

/-- the group `{s ^ i * y ^ j}` -/
def frob (s y : Γ) (hs : s ^ 13 = 1) (hsy : s * y = y * s ^ 8) : Subgroup Γ :=
  have key : ∀ i : ℕ, y * s ^ i = s ^ (5 * i) * y := by
    have h1 : ∀ i : ℕ, s ^ i * y = y * s ^ (8 * i) := by
      intro i
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ, mul_assoc, hsy, ← mul_assoc, ih, mul_assoc, ← pow_add]; ring_nf
    intro i
    rw [h1, show 8 * (5 * i) = 13 * (3 * i) + i by ring, pow_add, pow_mul, hs, one_pow, one_mul]
  have key2 : ∀ j i : ℕ, ∃ k : ℕ, y ^ j * s ^ i = s ^ k * y ^ j := by
    intro j
    induction j with
    | zero => intro i; exact ⟨i, by simp⟩
    | succ j ih =>
      intro i
      obtain ⟨k, hk⟩ := ih (5 * i)
      exact ⟨k, by rw [pow_succ, mul_assoc, key, ← mul_assoc, hk, mul_assoc]⟩
  let S : Submonoid Γ :=
    { carrier := {g | ∃ i j : ℕ, g = s ^ i * y ^ j}
      one_mem' := ⟨0, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨i, j, rfl⟩ ⟨k, l, rfl⟩
        obtain ⟨m, hm⟩ := key2 j k
        refine ⟨i + m, j + l, ?_⟩
        calc s ^ i * y ^ j * (s ^ k * y ^ l) = s ^ i * (y ^ j * s ^ k) * y ^ l := by group
          _ = s ^ i * (s ^ m * y ^ j) * y ^ l := by rw [hm]
          _ = s ^ (i + m) * y ^ (j + l) := by rw [pow_add, pow_add]; group }
  { S with
    inv_mem' := by
      intro g hg
      have : g⁻¹ = g ^ (orderOf g - 1) := by
        rw [inv_eq_iff_mul_eq_one, ← pow_succ',
          Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one]
      show g⁻¹ ∈ S
      rw [this]; exact S.pow_mem hg _ }

theorem mem_frob {hs : s ^ 13 = 1} {hsy : s * y = y * s ^ 8} {g : Γ} :
    g ∈ frob s y hs hsy ↔ ∃ i j : ℕ, g = s ^ i * y ^ j := Iff.rfl

theorem frob_eq_closure (hs : s ^ 13 = 1) (hsy : s * y = y * s ^ 8) :
    frob s y hs hsy = Subgroup.closure {s, y} := by
  apply le_antisymm
  · rintro _ ⟨i, j, rfl⟩
    exact mul_mem (pow_mem (Subgroup.subset_closure (by simp)) _)
      (pow_mem (Subgroup.subset_closure (by simp)) _)
  · rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩

/-- The reduction: these facts about `s, y, x` give a counterexample to the question. -/
theorem not_question_of_facts
    (hs : s ^ 13 = 1) (hs1 : s ≠ 1) (hy : y ^ 4 = 1) (hy2 : y ^ 2 ≠ 1) (hsy : s * y = y * s ^ 8)
    (hx : x ∉ Subgroup.closure {s, y})
    -- the normaliser of `⟨s⟩`
    (hN : ∀ A ∈ Subgroup.closure {s, y, x}, ∀ k : ℕ, 1 ≤ k → k ≤ 12 → s * A = A * s ^ k →
      A ∈ Subgroup.closure {s, y})
    -- the centraliser of the involution `y ^ 2`
    (hC : ∀ A ∈ Subgroup.closure {s, y, x}, y ^ 2 * A = A * y ^ 2 →
      A ∈ Subgroup.closure {s, y} ∨ x ∈ Subgroup.closure {s, y, A})
    -- every element of `x H` is conjugate to an element of `H`
    (hcov : ∀ h ∈ Subgroup.closure {s, y}, ∃ c ∈ Subgroup.closure {s, y, x},
      c⁻¹ * (x * h) * c ∈ Subgroup.closure {s, y}) :
    ¬ Question875 := by
  classical
  set G := Subgroup.closure {s, y, x} with hG
  set H := Subgroup.closure {s, y} with hHdef
  have hHf : frob s y hs hsy = H := frob_eq_closure hs hsy
  have hmem : ∀ g, g ∈ H ↔ ∃ i j : ℕ, g = s ^ i * y ^ j := by
    intro g; rw [← hHf]; exact mem_frob
  have hsG : s ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hsH : s ∈ H := Subgroup.subset_closure (by simp)
  have hyH : y ∈ H := Subgroup.subset_closure (by simp)
  have hHG : H ≤ G := by
    rw [hHdef, Subgroup.closure_le]; rintro g (rfl | rfl) <;> assumption
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have hos : orderOf s = 13 := orderOf_eq_prime hs hs1
  have hoy : orderOf y = 4 := by
    have := orderOf_eq_prime_pow (x := y) (p := 2) (n := 1) (by simpa using hy2) (by simpa using hy)
    simpa using this
  -- powers of `s` and of `y` only share `1`
  have hdisj : ∀ a b : ℕ, s ^ a = y ^ b → y ^ b = 1 := by
    intro a b h
    have h1 : y ^ (13 * b) = 1 := by
      rw [mul_comm, pow_mul, ← h, ← pow_mul, mul_comm, pow_mul, hs, one_pow]
    have h2 : y ^ (13 * b) = y ^ b := by
      rw [show 13 * b = 4 * (3 * b) + b by ring, pow_add, pow_mul, hy, one_pow, one_mul]
    rw [← h2, h1]
  have hsyi : ∀ i : ℕ, s ^ i * y = y * s ^ (8 * i) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, mul_assoc, hsy, ← mul_assoc, ih, mul_assoc, ← pow_add]; ring_nf
  -- `y ^ 2` inverts `s`
  have hz : ∀ i : ℕ, s ^ i * y ^ 2 = y ^ 2 * s ^ (12 * i) := by
    intro i
    rw [pow_two, ← mul_assoc, hsyi, mul_assoc, hsyi, ← mul_assoc]
    congr 1
    rw [show 8 * (8 * i) = 13 * (4 * i) + 12 * i by ring, pow_add, pow_mul, hs, one_pow, one_mul]
  have hsysy : ∀ a b n : ℕ, ∃ c : ℕ, (s ^ a * y ^ b) ^ n = s ^ c * y ^ (b * n) := by
    have key : ∀ j i : ℕ, ∃ k : ℕ, y ^ j * s ^ i = s ^ k * y ^ j := by
      intro j i
      obtain ⟨k, l, h⟩ := (hmem _).1 (H.mul_mem (H.pow_mem hyH j) (H.pow_mem hsH i))
      have hk5 : ∀ i : ℕ, y * s ^ i = s ^ (5 * i) * y := by
        intro i
        rw [hsyi, show 8 * (5 * i) = 13 * (3 * i) + i by ring, pow_add, pow_mul, hs, one_pow,
          one_mul]
      clear h k l
      induction j generalizing i with
      | zero => exact ⟨i, by simp⟩
      | succ j ih =>
        obtain ⟨k, hk⟩ := ih (5 * i)
        exact ⟨k, by rw [pow_succ, mul_assoc, hk5, ← mul_assoc, hk, mul_assoc]⟩
    intro a b n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨k, hk⟩ := key (b * n) a
      refine ⟨c + k, ?_⟩
      calc (s ^ a * y ^ b) ^ (n + 1) = s ^ c * (y ^ (b * n) * s ^ a) * y ^ b := by
            rw [pow_succ, hc]; group
        _ = s ^ (c + k) * y ^ (b * (n + 1)) := by
            rw [hk, pow_add, mul_add, pow_add, mul_one]; group
  -- the involutions of `H`
  have hinv : ∀ u ∈ H, u ≠ 1 → u * u = 1 → ∃ c : ℕ, u = s ^ c * y ^ 2 := by
    intro u hu hu1 hu2
    obtain ⟨a, b, rfl⟩ := (hmem u).1 hu
    obtain ⟨c, hc⟩ := hsysy a b 2
    rw [pow_two, hu2] at hc
    have h1 : y ^ (b * 2) = 1 := by
      apply hdisj (12 * c)
      have : s ^ (12 * c) * (s ^ c * y ^ (b * 2)) = s ^ (12 * c) * 1 := by rw [← hc]
      rw [mul_one, ← mul_assoc, ← pow_add, show 12 * c + c = 13 * c by ring, pow_mul, hs, one_pow,
        one_mul] at this
      exact this.symm
    have h2 : 4 ∣ b * 2 := hoy ▸ orderOf_dvd_of_pow_eq_one h1
    have h3 : b % 4 = 0 ∨ b % 4 = 2 := by omega
    have h4 : y ^ b = y ^ (b % 4) := by rw [← hoy, pow_mod_orderOf]
    rcases h3 with h3 | h3
    · exfalso
      rw [h4, h3, pow_zero, mul_one] at hu1 hu2
      apply hu1
      rw [← pow_add] at hu2
      have h5 : 13 ∣ a + a := hos ▸ orderOf_dvd_of_pow_eq_one hu2
      have h6 : 13 ∣ a := by omega
      exact orderOf_dvd_iff_pow_eq_one.1 (hos.symm ▸ h6)
    · exact ⟨a, by rw [h4, h3]⟩
  have hsq : ∀ i : ℕ, s ^ i * y ^ 2 * (s ^ i * y ^ 2) = 1 := by
    intro i
    calc s ^ i * y ^ 2 * (s ^ i * y ^ 2) = y ^ 2 * (s ^ (12 * i) * s ^ i) * y ^ 2 := by
          rw [show s ^ i * y ^ 2 * (s ^ i * y ^ 2) = s ^ i * y ^ 2 * s ^ i * y ^ 2 by group, hz]
          group
      _ = 1 := by
          rw [← pow_add, show 12 * i + i = 13 * i by ring, pow_mul, hs, one_pow, mul_one,
            ← pow_add, hy]
  -- the key step: a group between `H` and `G` is `G`, or meets the conditions of the counting lemma
  have hstep : ∀ M : Subgroup Γ, H ≤ M → M ≤ G → ¬ G ≤ M →
      ∀ m ∈ M, m ∉ H → ∀ h ∈ H, m⁻¹ * h * m ∈ H → h = 1 := by
    intro M hHM hMG hGM m hm hmH h hh hh'
    by_contra hne
    have hzcase : ∀ u ∈ H, u ≠ 1 → u * u = 1 → m⁻¹ * u * m ∈ H → False := by
      intro u hu hu1 hu2 hu'
      obtain ⟨c, hc⟩ := hinv u hu hu1 hu2
      obtain ⟨d, hd⟩ := hinv _ hu' (by
        intro h0; apply hu1
        have : u = m * (m⁻¹ * u * m) * m⁻¹ := by group
        rw [this, h0]; group) (by
        have : m⁻¹ * u * m * (m⁻¹ * u * m) = m⁻¹ * (u * u) * m := by group
        rw [this, hu2]; group)
      have h1 : u * m = m * (s ^ d * y ^ 2) := by rw [← hd]; group
      rw [hc] at h1
      -- `s ^ c * y ^ 2` is the conjugate of `y ^ 2` by a power of `s`
      have hconj : ∀ c : ℕ, s ^ c * y ^ 2 = s ^ (7 * c) * y ^ 2 * s ^ (6 * c + 13 * c - 13 * c) := by
        intro c
        rw [Nat.add_sub_cancel, hz (7 * c), mul_assoc, ← pow_add, hz c]
        congr 1
        rw [show 12 * (7 * c) + 6 * c = 13 * (6 * c) + 12 * c by ring, pow_add, pow_mul s 13, hs,
          one_pow, one_mul]
      have hc1 := hconj c
      have hd1 := hconj d
      rw [Nat.add_sub_cancel] at hc1 hd1
      set m₁ := s ^ (6 * c) * m * s ^ (7 * d) with hm₁
      have hinv6 : ∀ c : ℕ, s ^ (6 * c) * s ^ (7 * c) = 1 := by
        intro c
        rw [← pow_add, show 6 * c + 7 * c = 13 * c by ring, pow_mul, hs, one_pow]
      have hcomm : y ^ 2 * m₁ = m₁ * y ^ 2 := by
        rw [hc1, hd1] at h1
        calc y ^ 2 * m₁ = (s ^ (6 * c) * s ^ (7 * c)) * y ^ 2 * m₁ := by rw [hinv6, one_mul]
          _ = s ^ (6 * c) * (s ^ (7 * c) * y ^ 2 * s ^ (6 * c) * m) * s ^ (7 * d) := by
              rw [hm₁]; group
          _ = s ^ (6 * c) * (m * (s ^ (7 * d) * y ^ 2 * s ^ (6 * d))) * s ^ (7 * d) := by rw [h1]
          _ = m₁ * y ^ 2 * (s ^ (6 * d) * s ^ (7 * d)) := by rw [hm₁]; group
          _ = m₁ * y ^ 2 := by rw [hinv6, mul_one]
      have hm₁M : m₁ ∈ M :=
        M.mul_mem (M.mul_mem (M.pow_mem (hHM hsH) _) hm) (M.pow_mem (hHM hsH) _)
      rcases hC m₁ (hMG hm₁M) hcomm with h2 | h2
      · apply hmH
        rw [hm₁, H.mul_mem_cancel_right (H.pow_mem hsH _),
          H.mul_mem_cancel_left (H.pow_mem hsH _)] at h2
        exact h2
      · apply hGM
        have h3 : Subgroup.closure {s, y, m₁} ≤ M := by
          rw [Subgroup.closure_le]
          rintro g (rfl | rfl | rfl)
          · exact hHM hsH
          · exact hHM hyH
          · exact hm₁M
        rw [hG, Subgroup.closure_le]
        rintro g (rfl | rfl | rfl)
        · exact hHM hsH
        · exact hHM hyH
        · exact h3 h2
    obtain ⟨i, j, hij⟩ := (hmem h).1 hh
    have h4 : y ^ j = y ^ (j % 4) := by rw [← hoy, pow_mod_orderOf]
    have hj : j % 4 = 0 ∨ j % 4 = 2 ∨ j % 4 = 1 ∨ j % 4 = 3 := by omega
    rcases hj with hj | hj | hj
    · -- an element of order 13
      rw [h4, hj, pow_zero, mul_one] at hij
      obtain ⟨a, b, hab⟩ := (hmem _).1 hh'
      obtain ⟨c, hc⟩ := hsysy a b 13
      have h13 : (m⁻¹ * h * m) ^ 13 = 1 := by
        have : (m⁻¹ * h * m) ^ 13 = m⁻¹ * h ^ 13 * m := by
          have := map_pow (MulAut.conj m⁻¹) h 13
          simp only [MulAut.conj_apply, inv_inv] at this
          exact this.symm
        rw [this, hij, ← pow_mul, mul_comm, pow_mul, hs, one_pow]; group
      rw [← hab, h13] at hc
      have h5 : y ^ (b * 13) = 1 := by
        apply hdisj (12 * c)
        have : s ^ (12 * c) * (s ^ c * y ^ (b * 13)) = s ^ (12 * c) * 1 := by rw [← hc]
        rw [mul_one, ← mul_assoc, ← pow_add, show 12 * c + c = 13 * c by ring, pow_mul, hs,
          one_pow, one_mul] at this
        exact this.symm
      have h6 : 4 ∣ b * 13 := hoy ▸ orderOf_dvd_of_pow_eq_one h5
      have h7 : y ^ b = 1 := orderOf_dvd_iff_pow_eq_one.1 (hoy.symm ▸ (by omega : 4 ∣ b))
      rw [h7, mul_one] at hab
      have h8 : s ^ i * m = m * s ^ a := by rw [← hab, ← hij]; group
      have hi : ¬ 13 ∣ i := by
        intro h9; apply hne; rw [hij]; exact orderOf_dvd_iff_pow_eq_one.1 (hos.symm ▸ h9)
      -- an exponent `e` with `i * e = 1` modulo 13
      obtain ⟨e, he⟩ : ∃ e : ℕ, (i * e) % 13 = 1 := by
        have h10 : i % 13 < 13 := Nat.mod_lt _ (by norm_num)
        have h11 : i % 13 ≠ 0 := fun h => hi (Nat.dvd_of_mod_eq_zero h)
        have h12 : ∀ r < 13, r ≠ 0 → ∃ e < 13, (r * e) % 13 = 1 := by decide
        obtain ⟨e, -, he⟩ := h12 _ h10 h11
        exact ⟨e, by simpa [Nat.mul_mod] using he⟩
      have h9 : ∀ e : ℕ, (s ^ i) ^ e * m = m * (s ^ a) ^ e := by
        intro e
        induction e with
        | zero => simp
        | succ e ih => rw [pow_succ, mul_assoc, h8, ← mul_assoc, ih, mul_assoc, ← pow_succ]
      have h10 : s * m = m * s ^ ((a * e) % 13) := by
        have h11 := h9 e
        rw [← pow_mul, ← pow_mul, ← pow_mod_orderOf s (i * e), hos, he, pow_one,
          ← pow_mod_orderOf s (a * e), hos] at h11
        exact h11
      apply hmH
      refine hN m (hMG hm) _ ?_ ?_ h10
      · by_contra h11
        have h12 : (a * e) % 13 = 0 := by omega
        rw [h12, pow_zero, mul_one] at h10
        exact hs1 (mul_eq_right.1 h10)
      · have := Nat.mod_lt (a * e) (by norm_num : 0 < 13)
        omega
    · -- an involution
      rw [h4, hj] at hij
      exact hzcase h hh hne (by rw [hij]; exact hsq i) hh'
    · -- an element of order 4; its square is an involution
      obtain ⟨c, hc⟩ := hsysy i j 2
      have h5 : y ^ (j * 2) = y ^ 2 := by
        rw [← pow_mod_orderOf y (j * 2), hoy]; congr 1; omega
      rw [← hij, h5, pow_two] at hc
      refine hzcase (h * h) (H.mul_mem hh hh) ?_ (by rw [hc]; exact hsq c) ?_
      · intro h6
        rw [hc] at h6
        apply hy2
        apply hdisj (12 * c)
        have : s ^ (12 * c) * (s ^ c * y ^ 2) = s ^ (12 * c) * 1 := by rw [h6]
        rw [mul_one, ← mul_assoc, ← pow_add, show 12 * c + c = 13 * c by ring, pow_mul, hs,
          one_pow, one_mul] at this
        exact this.symm
      · have : m⁻¹ * (h * h) * m = m⁻¹ * h * m * (m⁻¹ * h * m) := by group
        rw [this]; exact H.mul_mem hh' hh'
  -- `H` is maximal in `G`
  have hmax : ∀ M : Subgroup Γ, H ≤ M → M ≤ G → ¬ G ≤ M → M ≤ H := by
    intro M hHM hMG hGM
    have h1 := hstep M hHM hMG hGM
    have h2 : H.subgroupOf M = ⊤ := by
      have hz1 : s ^ 0 * y ^ 2 ∈ H := H.mul_mem (H.pow_mem hsH _) (H.pow_mem hyH _)
      have hz2 : s ^ 1 * y ^ 2 ∈ H := H.mul_mem (H.pow_mem hsH _) (H.pow_mem hyH _)
      refine eq_top_of_trivial_intersections (H.subgroupOf M)
        (z₁ := ⟨s ^ 0 * y ^ 2, hHM hz1⟩) (z₂ := ⟨s ^ 1 * y ^ 2, hHM hz2⟩) hz1 hz2 ?_ ?_ ?_ ?_ ?_ ?_
      · intro h
        apply hs1
        simpa using (congrArg Subtype.val h).symm
      · intro h
        apply hy2
        simpa using congrArg Subtype.val h
      · intro h
        have h3 : s ^ 1 * y ^ 2 = 1 := congrArg Subtype.val h
        apply hy2
        apply hdisj 12
        have : s ^ 12 * (s ^ 1 * y ^ 2) = s ^ 12 * 1 := by rw [h3]
        rw [mul_one, ← mul_assoc, ← pow_add, hs, one_mul] at this
        exact this.symm
      · exact Subtype.ext (hsq 0)
      · exact Subtype.ext (hsq 1)
      · intro m hm h hh hh'
        exact Subtype.ext (h1 m m.2 hm h hh hh')
    intro g hg
    have h3 : (⟨g, hg⟩ : M) ∈ H.subgroupOf M := by rw [h2]; trivial
    exact h3
  have hco : IsCoatom (H.subgroupOf G) := by
    constructor
    · intro h
      apply hx
      have : (⟨x, hxG⟩ : G) ∈ H.subgroupOf G := by rw [h]; trivial
      exact this
    · intro M' hM'
      by_contra hne
      have h1 : H ≤ M'.map G.subtype := by
        intro g hg
        exact ⟨⟨g, hHG hg⟩, hM'.le (show (⟨g, hHG hg⟩ : G) ∈ H.subgroupOf G from hg), rfl⟩
      have h2 : M'.map G.subtype ≤ G := by
        rintro _ ⟨g, -, rfl⟩; exact g.2
      have h3 : ¬ G ≤ M'.map G.subtype := by
        intro h
        apply hne
        rw [eq_top_iff]
        rintro ⟨g, hg⟩ -
        obtain ⟨g', hg', h4⟩ := h hg
        have : g' = ⟨g, hg⟩ := Subtype.ext h4
        rwa [← this]
      apply hM'.not_ge
      intro g hg
      exact hmax _ h1 h2 h3 ⟨g, hg, rfl⟩
  refine not_question_of_coset (H.subgroupOf G) hco ⟨x, hxG⟩ hx ?_
  intro h hh
  obtain ⟨c, hc, hc'⟩ := hcov h hh
  exact ⟨⟨c, hc⟩, hc'⟩

end Reduction

end Derangement875
