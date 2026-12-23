module

public import STS15.Checker

@[expose] public section

/-!
# Systems given by tables, and Pasch switches in normal position
-/

namespace STS15

/-! ### The system of a full table -/

theorem perm3 (a b c : Fin 15) : ({a, c, b} : Finset (Fin 15)) = {a, b, c} ∧
    ({b, a, c} : Finset (Fin 15)) = {a, b, c} ∧ ({b, c, a} : Finset (Fin 15)) = {a, b, c} ∧
    ({c, a, b} : Finset (Fin 15)) = {a, b, c} ∧ ({c, b, a} : Finset (Fin 15)) = {a, b, c} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (ext u; simp; tauto)


/-- The table `T` describes a Steiner triple system. -/
noncomputable def okT (T : ℕ) : Bool :=
  allTo 15 fun a => allTo 15 fun b => cond (Nat.beq a b) (Nat.beq (look T a b) 0)
    (cond (Nat.blt 0 (look T a b)) (cond (Nat.blt (look T a b) 16)
      (cond (Nat.beq (look T a b) (Nat.succ a)) false
      (cond (Nat.beq (look T a b) (Nat.succ b)) false
      (cond (Nat.beq (look T b a) (look T a b))
      (cond (Nat.beq (look T a (Nat.pred (look T a b))) (Nat.succ b))
        (Nat.beq (look T b (Nat.pred (look T a b))) (Nat.succ a)) false) false))) false) false)

theorem okT_spec {T : ℕ} (h : okT T = true) {a b : ℕ} (ha : a < 15) (hb : b < 15) (hab : a ≠ b) :
    ∃ c < 15, c ≠ a ∧ c ≠ b ∧ look T a b = c + 1 ∧ look T b a = c + 1 ∧ look T a c = b + 1 ∧
      look T b c = a + 1 := by
  have h1 := allTo_iff.mp (allTo_iff.mp h a ha) b hb
  have h2 : Nat.beq a b = false := by
    rw [Bool.eq_false_iff]; intro e; exact hab (Nat.eq_of_beq_eq_true e)
  rw [h2, Bool.cond_false] at h1
  obtain ⟨p1, h1⟩ := cond_false_right h1
  obtain ⟨p2, h1⟩ := cond_false_right h1
  rw [Nat.blt_eq] at p1 p2
  obtain ⟨c, hc⟩ : ∃ c, look T a b = c + 1 := ⟨look T a b - 1, by omega⟩
  rw [hc] at h1 p2
  cases h3 : Nat.beq (c + 1) (Nat.succ a) with
  | true => rw [h3] at h1; simp at h1
  | false =>
    cases h4 : Nat.beq (c + 1) (Nat.succ b) with
    | true => rw [h3, h4] at h1; simp at h1
    | false =>
      rw [h3, h4, Bool.cond_false, Bool.cond_false] at h1
      obtain ⟨p3, h1⟩ := cond_false_right h1
      obtain ⟨p4, h1⟩ := cond_false_right h1
      refine ⟨c, by omega, ?_, ?_, hc, Nat.eq_of_beq_eq_true p3, Nat.eq_of_beq_eq_true p4,
        Nat.eq_of_beq_eq_true h1⟩
      · rintro rfl; rw [Nat.beq_refl] at h3; cases h3
      · rintro rfl; rw [Nat.beq_refl] at h4; cases h4

/-- Third point of the block through `a, b` according to the table. -/
def third (T : ℕ) (a b : Fin 15) : Fin 15 :=
  if h : look T a b - 1 < 15 then ⟨look T a b - 1, h⟩ else 0

theorem third_eq {T : ℕ} {a b c : Fin 15} (h : look T a b = c + 1) : third T a b = c := by
  unfold third
  have : look T a b - 1 = c := by omega
  rw [dite_eq_left (by rw [this]; exact c.2)]
  exact Fin.ext this

/-- All six entries of a block. -/
def Six (T : ℕ) (a b c : Fin 15) : Prop :=
  look T a b = c + 1 ∧ look T b a = c + 1 ∧ look T a c = b + 1 ∧ look T c a = b + 1 ∧
    look T b c = a + 1 ∧ look T c b = a + 1

theorem okT_six {T : ℕ} (h : okT T = true) {a b : Fin 15} (hab : a ≠ b) :
    ∃ c, c ≠ a ∧ c ≠ b ∧ Six T a b c := by
  obtain ⟨c, hc, h1, h2, h3, h4, h5, h6⟩ := okT_spec h a.2 b.2 (fun e => hab (Fin.ext e))
  refine ⟨⟨c, hc⟩, fun e => h1 (congrArg Fin.val e), fun e => h2 (congrArg Fin.val e),
    h3, h4, h5, ?_, h6, ?_⟩
  · obtain ⟨d, _, _, _, k1, k2, _, _⟩ := okT_spec h a.2 hc (Ne.symm h1)
    simp only at *; omega
  · obtain ⟨d, _, _, _, k1, k2, _, _⟩ := okT_spec h b.2 hc (Ne.symm h2)
    simp only at *; omega

/-- The Steiner triple system of a correct table. -/
def sys (T : ℕ) (h : okT T = true) : STS where
  blocks := (Finset.univ : Finset (Fin 15)).offDiag.image fun p => {p.1, p.2, third T p.1 p.2}
  card_three := by
    intro B hB
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hB
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hab
    obtain ⟨c, h1, h2, h3, _⟩ := okT_six h hab
    simp only [third_eq h3]
    exact Finset.card_eq_three.mpr ⟨a, b, c, hab, h1.symm, h2.symm, rfl⟩
  pair := by
    intro x y hxy
    obtain ⟨z, _, _, hz, _⟩ := okT_six h hxy
    refine ⟨{x, y, z}, ⟨?_, by simp, by simp⟩, ?_⟩
    · refine Finset.mem_image.mpr ⟨(x, y), by simpa using hxy, ?_⟩
      simp only [third_eq hz]
    · rintro B ⟨hB, hx, hy⟩
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hB
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hab
      obtain ⟨c, h1, h2, h3, h4, h5, h6, h7, h8⟩ := okT_six h hab
      simp only [third_eq h3, Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
      have key : ∀ {w : Fin 15}, look T x y = w + 1 → z = w := fun hw => by
        rw [hz] at hw; exact Fin.ext (by omega)
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · rw [key h3]
      · rw [key h5]; exact (perm3 _ _ _).1.symm
      · rw [key h4]; exact (perm3 _ _ _).2.1.symm
      · exact absurd rfl hxy
      · rw [key h7]; exact (perm3 _ _ _).2.2.1.symm
      · rw [key h6]; exact (perm3 _ _ _).2.2.2.1.symm
      · rw [key h8]; exact (perm3 _ _ _).2.2.2.2.symm
      · exact absurd rfl hxy

theorem okT_diag {T : ℕ} (h : okT T = true) (a : Fin 15) : look T a a = 0 := by
  have h1 := allTo_iff.mp (allTo_iff.mp h a a.2) a a.2
  rw [Nat.beq_refl, Bool.cond_true] at h1
  exact Nat.eq_of_beq_eq_true h1

theorem tri_sys {T : ℕ} (h : okT T = true) {a b c : Fin 15} :
    Tri (sys T h) a b c ↔ look T a b = c + 1 := by
  constructor
  · intro ht
    have hab := ht.ne.1
    obtain ⟨d, _, _, hd, _⟩ := okT_six h hab
    have : Tri (sys T h) a b d := by
      refine Finset.mem_image.mpr ⟨(a, b), by simpa using hab, ?_⟩
      simp only [third_eq hd]
    rw [ht.unique this]; exact hd
  · intro hc
    have hab : a ≠ b := by
      rintro rfl; rw [okT_diag h] at hc; omega
    refine Finset.mem_image.mpr ⟨(a, b), by simpa using hab, ?_⟩
    simp only [third_eq hc]

/-- If all entries of a correct table are right for `S`, then `S` is the system of the table. -/
theorem eq_sys {S : STS} {T : ℕ} (h : okT T = true) (hS : Ext S T) : S = sys T h := by
  apply STS.ext
  symm
  apply blocks_eq_of_subset
  intro B hB
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hB
  simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hab
  obtain ⟨c, _, _, hc, _⟩ := okT_six h hab
  simp only [third_eq hc]
  exact triN_val.mp (hS a b c a.2 b.2 hc)

/-! ### Pasch switches with names for the points -/

/-- The four blocks of a Pasch configuration. -/
def old (a b c d e f : Fin 15) : Finset (Finset (Fin 15)) :=
  {{a, b, c}, {a, d, e}, {f, b, d}, {f, c, e}}

/-- The four blocks that replace them. -/
def new (a b c d e f : Fin 15) : Finset (Finset (Fin 15)) :=
  {{a, b, d}, {a, c, e}, {f, b, c}, {f, d, e}}

/-- `S` has the Pasch configuration `abc, ade, fbd, fce`. -/
def HasP (S : STS) (a b c d e f : Fin 15) : Prop :=
  [a, b, c, d, e, f].Nodup ∧ Tri S a b c ∧ Tri S a d e ∧ Tri S f b d ∧ Tri S f c e

theorem paschSwitch_iff {S S' : STS} : PaschSwitch S S' ↔ ∃ a b c d e f, HasP S a b c d e f ∧
    S'.blocks = (S.blocks \ old a b c d e f) ∪ new a b c d e f := by
  constructor
  · rintro ⟨a, b, c, d, e, f, h0, h1, h2, h3, h4, h5⟩
    exact ⟨a, b, c, d, e, f, ⟨h0, h1, h2, h3, h4⟩, h5⟩
  · rintro ⟨a, b, c, d, e, f, ⟨h0, h1, h2, h3, h4⟩, h5⟩
    exact ⟨a, b, c, d, e, f, h0, h1, h2, h3, h4, h5⟩

theorem antiPasch_iff {S : STS} : AntiPasch S ↔ ¬ ∃ a b c d e f, HasP S a b c d e f := Iff.rfl

/-- A Pasch configuration together with the blocks involved in its switch. -/
def Cfg (S : STS) (O N : Finset (Finset (Fin 15))) (a b c d e f : Fin 15) : Prop :=
  HasP S a b c d e f ∧ O = old a b c d e f ∧ N = new a b c d e f

theorem four_ext {α : Type*} [DecidableEq α] {p q r s : α} :
    ({p, q, r, s} : Finset α) = {q, p, r, s} ∧ ({p, q, r, s} : Finset α) = {p, q, s, r} ∧
    ({p, q, r, s} : Finset α) = {r, s, p, q} ∧ ({p, q, r, s} : Finset α) = {p, r, q, s} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext u; simp; tauto)

variable {S : STS} {O N : Finset (Finset (Fin 15))} {a b c d e f : Fin 15}

theorem Cfg.g1 (h : Cfg S O N a b c d e f) : Cfg S O N a d e b c f := by
  obtain ⟨⟨h0, h1, h2, h3, h4⟩, rfl, rfl⟩ := h
  refine ⟨⟨by simp at h0 ⊢; tauto, h2, h1, h3.rot, h4.rot⟩, ?_, ?_⟩
  · unfold old
    rw [(perm3 f b d).1, (perm3 f c e).1]; exact four_ext.1
  · unfold new
    rw [(perm3 a b d).1, (perm3 a c e).1]; exact four_ext.2.1

theorem Cfg.g2 (h : Cfg S O N a b c d e f) : Cfg S O N a c b e d f := by
  obtain ⟨⟨h0, h1, h2, h3, h4⟩, rfl, rfl⟩ := h
  refine ⟨⟨by simp at h0 ⊢; tauto, h1.rot, h2.rot, h4, h3⟩, ?_, ?_⟩
  · unfold old
    rw [(perm3 a b c).1, (perm3 a d e).1]; exact four_ext.2.1
  · unfold new
    rw [(perm3 f b c).1, (perm3 f d e).1]; exact four_ext.1

theorem Cfg.g3 (h : Cfg S O N a b c d e f) : Cfg S O N b a c d f e := by
  obtain ⟨⟨h0, h1, h2, h3, h4⟩, rfl, rfl⟩ := h
  refine ⟨⟨by simp at h0 ⊢; tauto, h1.swap, h3.swap.rot, h2.rot.swap, h4.swap.rot.swap⟩,
    ?_, ?_⟩
  · unfold old
    rw [(perm3 a b c).2.1, (perm3 f b d).2.2.1, (perm3 a d e).2.2.2.1, (perm3 f c e).2.2.2.2]
    exact four_ext.2.2.2
  · unfold new
    rw [(perm3 a b d).2.1, (perm3 f b c).2.2.1, (perm3 a c e).2.2.2.1, (perm3 f d e).2.2.2.2]
    exact four_ext.2.2.2

theorem Cfg.g4 (h : Cfg S O N a b c d e f) : Cfg S O N f b d c e a := by
  obtain ⟨⟨h0, h1, h2, h3, h4⟩, rfl, rfl⟩ := h
  refine ⟨⟨by simp at h0 ⊢; tauto, h3, h4, h1, h2⟩, ?_, ?_⟩
  · unfold old; exact four_ext.2.2.1
  · unfold new; exact four_ext.2.2.1

theorem Cfg.normal (h : Cfg S O N a b c d e f) :
    ∃ a b c d e f, Cfg S O N a b c d e f ∧ a < b ∧ a < f ∧ b < c ∧ b < d ∧ b < e := by
  have step1 : ∃ a b c d e f, Cfg S O N a b c d e f ∧
      a < b ∧ a < c ∧ a < d ∧ a < e ∧ a < f := by
    have h0 := h.1.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true] at h0
    obtain ⟨⟨ab, ac, ad, ae, af⟩, ⟨bc, bd, be, bf⟩, ⟨cd, ce, cf⟩, ⟨de, df⟩, ef⟩ := h0
    obtain ⟨m, hm, hle⟩ := Finset.exists_min_image {a, b, c, d, e, f} (fun x : Fin 15 => x)
      ⟨a, by simp⟩
    have la := hle a (by simp)
    have lb := hle b (by simp)
    have lc := hle c (by simp)
    have ld := hle d (by simp)
    have le := hle e (by simp)
    have lf := hle f (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    clear hle
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, _, _, _, _, _, h, lt_of_le_of_ne lb ab, lt_of_le_of_ne lc ac,
        lt_of_le_of_ne ld ad, lt_of_le_of_ne le ae, lt_of_le_of_ne lf af⟩
    · exact ⟨_, _, _, _, _, _, h.g3, lt_of_le_of_ne la (Ne.symm ab), lt_of_le_of_ne lc bc,
        lt_of_le_of_ne ld bd, lt_of_le_of_ne lf bf, lt_of_le_of_ne le be⟩
    · exact ⟨_, _, _, _, _, _, h.g2.g3, lt_of_le_of_ne la (Ne.symm ac),
        lt_of_le_of_ne lb (Ne.symm bc), lt_of_le_of_ne le ce, lt_of_le_of_ne lf cf,
        lt_of_le_of_ne ld cd⟩
    · exact ⟨_, _, _, _, _, _, h.g1.g3, lt_of_le_of_ne la (Ne.symm ad), lt_of_le_of_ne le de,
        lt_of_le_of_ne lb (Ne.symm bd), lt_of_le_of_ne lf df, lt_of_le_of_ne lc (Ne.symm cd)⟩
    · exact ⟨_, _, _, _, _, _, h.g1.g2.g3, lt_of_le_of_ne la (Ne.symm ae),
        lt_of_le_of_ne ld (Ne.symm de), lt_of_le_of_ne lc (Ne.symm ce), lt_of_le_of_ne lf ef,
        lt_of_le_of_ne lb (Ne.symm be)⟩
    · exact ⟨_, _, _, _, _, _, h.g4, lt_of_le_of_ne lb (Ne.symm bf),
        lt_of_le_of_ne ld (Ne.symm df), lt_of_le_of_ne lc (Ne.symm cf),
        lt_of_le_of_ne le (Ne.symm ef), lt_of_le_of_ne la (Ne.symm af)⟩
  obtain ⟨a, b, c, d, e, f, h, hab, hac, had, hae, haf⟩ := step1
  have h0 := h.1.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at h0
  obtain ⟨_, ⟨bc, bd, be, bf⟩, ⟨cd, ce, cf⟩, ⟨de, df⟩, ef⟩ := h0
  obtain ⟨m, hm, hle⟩ := Finset.exists_min_image {b, c, d, e} (fun x : Fin 15 => x) ⟨b, by simp⟩
  have lb := hle b (by simp)
  have lc := hle c (by simp)
  have ld := hle d (by simp)
  have le := hle e (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  clear hle
  rcases hm with rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, _, _, h, hab, haf, lt_of_le_of_ne lc bc, lt_of_le_of_ne ld bd,
      lt_of_le_of_ne le be⟩
  · exact ⟨_, _, _, _, _, _, h.g2, hac, haf, lt_of_le_of_ne lb (Ne.symm bc),
      lt_of_le_of_ne le ce, lt_of_le_of_ne ld cd⟩
  · exact ⟨_, _, _, _, _, _, h.g1, had, haf, lt_of_le_of_ne le de,
      lt_of_le_of_ne lb (Ne.symm bd), lt_of_le_of_ne lc (Ne.symm cd)⟩
  · exact ⟨_, _, _, _, _, _, h.g1.g2, hae, haf, lt_of_le_of_ne ld (Ne.symm de),
      lt_of_le_of_ne lc (Ne.symm ce), lt_of_le_of_ne lb (Ne.symm be)⟩

/-! ### The switched system exists -/

theorem cover (x y : Fin 15) (hxy : x ≠ y) {B : Finset (Fin 15)} (hB : B ∈ new a b c d e f)
    (hx : x ∈ B) (hy : y ∈ B) : ∃ C ∈ old a b c d e f, x ∈ C ∧ y ∈ C := by
  simp only [new, Finset.mem_insert, Finset.mem_singleton] at hB
  simp only [old, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
  rcases hB with rfl | rfl | rfl | rfl <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy <;>
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact absurd rfl hxy | simp

theorem new_eq_old : new a b c d e f = old a b d c e f := rfl

theorem HasP.old_subset (h : HasP S a b c d e f) : old a b c d e f ⊆ S.blocks := by
  intro B hB
  simp only [old, Finset.mem_insert, Finset.mem_singleton] at hB
  rcases hB with rfl | rfl | rfl | rfl
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2

theorem new_unique (h : [a, b, c, d, e, f].Nodup) (x y : Fin 15) (hxy : x ≠ y)
    {B C : Finset (Fin 15)} (hB : B ∈ new a b c d e f) (hC : C ∈ new a b c d e f)
    (hx : x ∈ B) (hy : y ∈ B) (hx' : x ∈ C) (hy' : y ∈ C) : B = C := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at h
  obtain ⟨⟨ab, ac, ad, ae, af⟩, ⟨bc, bd, be, bf⟩, ⟨cd, ce, cf⟩, ⟨de, df⟩, ef⟩ := h
  have ba := Ne.symm ab
  have ca := Ne.symm ac
  have da := Ne.symm ad
  have ea := Ne.symm ae
  have fa := Ne.symm af
  have cb := Ne.symm bc
  have db := Ne.symm bd
  have eb := Ne.symm be
  have fb := Ne.symm bf
  have dc := Ne.symm cd
  have ec := Ne.symm ce
  have fc := Ne.symm cf
  have ed := Ne.symm de
  have fd := Ne.symm df
  have fe := Ne.symm ef
  simp only [new, Finset.mem_insert, Finset.mem_singleton] at hB hC
  rcases hB with rfl | rfl | rfl | rfl <;> rcases hC with rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | (exfalso
       simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hx' hy'
       rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
         simp_all)

theorem HasP.exists_switch (h : HasP S a b c d e f) :
    ∃ S' : STS, S'.blocks = (S.blocks \ old a b c d e f) ∪ new a b c d e f := by
  have h0 := h.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at h0
  refine ⟨⟨(S.blocks \ old a b c d e f) ∪ new a b c d e f, ?_, ?_⟩, rfl⟩
  · intro B hB
    rcases Finset.mem_union.mp hB with hB | hB
    · exact S.card_three B (Finset.mem_sdiff.mp hB).1
    · simp only [new, Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl | rfl | rfl <;> refine Finset.card_eq_three.mpr
        ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;> tauto
  · intro x y hxy
    obtain ⟨B, ⟨hB, hx, hy⟩, hu⟩ := S.pair x y hxy
    by_cases hO : B ∈ old a b c d e f
    · obtain ⟨C, hC, hx', hy'⟩ := cover (a := a) (b := b) (c := d) (d := c) (e := e) (f := f)
        x y hxy (B := B) (by rw [new_eq_old]; exact hO) hx hy
      rw [← new_eq_old] at hC
      refine ⟨C, ⟨Finset.mem_union_right _ hC, hx', hy'⟩, ?_⟩
      rintro D ⟨hD, hx'', hy''⟩
      rcases Finset.mem_union.mp hD with hD | hD
      · have := hu D ⟨(Finset.mem_sdiff.mp hD).1, hx'', hy''⟩
        exact absurd (this ▸ hO) (Finset.mem_sdiff.mp hD).2
      · exact new_unique h.1 x y hxy hD hC hx'' hy'' hx' hy'
    · refine ⟨B, ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hB, hO⟩), hx, hy⟩, ?_⟩
      rintro D ⟨hD, hx'', hy''⟩
      rcases Finset.mem_union.mp hD with hD | hD
      · exact hu D ⟨(Finset.mem_sdiff.mp hD).1, hx'', hy''⟩
      · obtain ⟨C, hC, hx', hy'⟩ := cover x y hxy hD hx'' hy''
        have := hu C ⟨h.old_subset hC, hx', hy'⟩
        exact absurd (this ▸ hC) hO

end STS15
