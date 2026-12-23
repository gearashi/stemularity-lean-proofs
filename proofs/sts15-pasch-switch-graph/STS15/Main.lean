module

public import STS15.Search0
public import STS15.Search1
public import STS15.Search2
public import STS15.Search3
public import STS15.Search4
public import STS15.Search5
public import STS15.Search6
public import STS15.Search7
public import STS15.Search8
public import STS15.Search9
public import STS15.Search10
public import STS15.Search11
public import STS15.Search12
public import STS15.Search13
public import STS15.Search14
public import STS15.Search15
public import STS15.Switch0
public import STS15.Switch1
public import STS15.Switch2
public import STS15.Switch3
public import STS15.Switch4
public import STS15.Switch5
public import STS15.Switch6
public import STS15.Switch7

@[expose] public section

/-!
# The Pasch-switch graph on the isomorphism classes of STS(15)

Main theorem: `pasch_switch_graph_STS15`.
-/

namespace STS15

/-! ### The classification -/

theorem wfQ {i : ℕ} (h : i < 912) : wf (Q.get i) = true := by
  have : allTo 912 (fun i => wf (Q.get i)) = true := by decide +kernel
  exact allTo_iff.mp this i h

theorem relabel_one (S : STS) : relabel S (Equiv.refl _) = S := STS.ext (image_refl' _)

theorem exists_cert (i : ℕ) (h1 : 80 ≤ i) (h2 : i < 912) : ∃ w, step Q i w = true := by
  rcases Nat.lt_or_ge i 115 with h0 | h0
  · exact steps_sound search0 i (by omega) (by rw [length0]; omega)
  rcases Nat.lt_or_ge i 155 with h1 | h1
  · exact steps_sound search1 i (by omega) (by rw [length1]; omega)
  rcases Nat.lt_or_ge i 190 with h2 | h2
  · exact steps_sound search2 i (by omega) (by rw [length2]; omega)
  rcases Nat.lt_or_ge i 227 with h3 | h3
  · exact steps_sound search3 i (by omega) (by rw [length3]; omega)
  rcases Nat.lt_or_ge i 264 with h4 | h4
  · exact steps_sound search4 i (by omega) (by rw [length4]; omega)
  rcases Nat.lt_or_ge i 301 with h5 | h5
  · exact steps_sound search5 i (by omega) (by rw [length5]; omega)
  rcases Nat.lt_or_ge i 336 with h6 | h6
  · exact steps_sound search6 i (by omega) (by rw [length6]; omega)
  rcases Nat.lt_or_ge i 395 with h7 | h7
  · exact steps_sound search7 i (by omega) (by rw [length7]; omega)
  rcases Nat.lt_or_ge i 440 with h8 | h8
  · exact steps_sound search8 i (by omega) (by rw [length8]; omega)
  rcases Nat.lt_or_ge i 489 with h9 | h9
  · exact steps_sound search9 i (by omega) (by rw [length9]; omega)
  rcases Nat.lt_or_ge i 524 with h10 | h10
  · exact steps_sound search10 i (by omega) (by rw [length10]; omega)
  rcases Nat.lt_or_ge i 583 with h11 | h11
  · exact steps_sound search11 i (by omega) (by rw [length11]; omega)
  rcases Nat.lt_or_ge i 637 with h12 | h12
  · exact steps_sound search12 i (by omega) (by rw [length12]; omega)
  rcases Nat.lt_or_ge i 702 with h13 | h13
  · exact steps_sound search13 i (by omega) (by rw [length13]; omega)
  rcases Nat.lt_or_ge i 780 with h14 | h14
  · exact steps_sound search14 i (by omega) (by rw [length14]; omega)
  exact steps_sound search15 i (by omega) (by rw [length15]; omega)

theorem good (i : ℕ) (h : i < 912) : Good Q i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases Nat.lt_or_ge i 80 with h1 | h1
    · intro S hS
      exact ⟨i, h1, Equiv.refl _, by rwa [relabel_one]⟩
    · obtain ⟨w, hw⟩ := exists_cert i h1 h
      exact step_sound (fun j hj => wfQ (by omega)) (fun j hj => ih j hj (by omega)) hw

theorem classified (S : STS) : Classified Q S := by
  apply good 911 (by omega) S
  have : len (Q.get 911) = 0 := by decide +kernel
  intro k hk
  omega

/-! ### The checks for the 80 systems -/

theorem exists_list (i : ℕ) (h : i < 80) : ∃ l, repOK Q NB IV l i = true := by
  rcases Nat.lt_or_ge i 10 with h0 | h0
  · exact repsOK_sound switches0 i (by omega) (by rw [slength0]; omega)
  rcases Nat.lt_or_ge i 20 with h1 | h1
  · exact repsOK_sound switches1 i (by omega) (by rw [slength1]; omega)
  rcases Nat.lt_or_ge i 30 with h2 | h2
  · exact repsOK_sound switches2 i (by omega) (by rw [slength2]; omega)
  rcases Nat.lt_or_ge i 40 with h3 | h3
  · exact repsOK_sound switches3 i (by omega) (by rw [slength3]; omega)
  rcases Nat.lt_or_ge i 50 with h4 | h4
  · exact repsOK_sound switches4 i (by omega) (by rw [slength4]; omega)
  rcases Nat.lt_or_ge i 60 with h5 | h5
  · exact repsOK_sound switches5 i (by omega) (by rw [slength5]; omega)
  rcases Nat.lt_or_ge i 70 with h6 | h6
  · exact repsOK_sound switches6 i (by omega) (by rw [slength6]; omega)
  exact repsOK_sound switches7 i (by omega) (by rw [slength7]; omega)

theorem repOK_spec {l : List ℕ} {i : ℕ} (h : repOK Q NB IV l i = true) :
    okT (table (Q.get i)) = true ∧ selfOK (table (Q.get i)) (Q.get i) = true ∧
    (∀ w ∈ l, entryOK Q (table (Q.get i)) (Q.get i) w = true) ∧
    complete (table (Q.get i)) l = true ∧ nbr i l = NB.get i ∧
    invT (table (Q.get i)) = IV.get i := by
  obtain ⟨_, h⟩ := cond_false_right h
  obtain ⟨h1, h⟩ := cond_false_right h
  obtain ⟨h2, h⟩ := cond_false_right h
  obtain ⟨h3, h⟩ := cond_false_right h
  obtain ⟨h4, h⟩ := cond_false_right h
  obtain ⟨h5, h6⟩ := cond_false_right h
  exact ⟨h1, h2, allL_iff.mp h3, h4, Nat.eq_of_beq_eq_true h5, Nat.eq_of_beq_eq_true h6⟩

theorem okQ (i : Fin 80) : okT (table (Q.get i)) = true := by
  obtain ⟨l, hl⟩ := exists_list i i.2
  exact (repOK_spec hl).1

/-- The 80 systems. -/
noncomputable def rep (i : Fin 80) : STS := sys (table (Q.get i)) (okQ i)

attribute [local irreducible] table sys look Q NB IV BT.get

theorem has_rep (i : Fin 80) : Has (rep i) (Q.get i) := by
  obtain ⟨l, hl⟩ := exists_list i i.2
  have h := (repOK_spec hl).2.1
  intro k hk
  obtain ⟨hx, hy, hz⟩ := wf_iff (wfQ (i := i) (by omega)) k hk
  refine ⟨hx, hy, hz, ?_⟩
  unfold rep
  rw [tri_sys]
  exact Nat.eq_of_beq_eq_true (allTo_iff.mp h k hk)

theorem eq_rep {S : STS} {i : Fin 80} (h : Has S (Q.get i)) : S = rep i :=
  eq_sys (okQ i) (ext_table h)

theorem exists_iso (S : STS) : ∃ i, Iso S (rep i) := by
  obtain ⟨k, hk, σ, h⟩ := classified S
  exact ⟨⟨k, hk⟩, iso_iff.mpr ⟨σ, eq_rep (i := ⟨k, hk⟩) h⟩⟩

theorem inv_rep (i : Fin 80) : inv (rep i) = IV.get i := by
  obtain ⟨l, hl⟩ := exists_list i i.2
  unfold rep
  rw [← invT_eq, (repOK_spec hl).2.2.2.2.2]

theorem rep_inj {i j : Fin 80} (h : Iso (rep i) (rep j)) : i = j := by
  have h1 : IV.get i = IV.get j := by rw [← inv_rep, ← inv_rep, inv_iso h]
  have h2 : allTo 80 (fun i => allTo 80 fun j =>
      imp (Nat.beq (IV.get i) (IV.get j)) (Nat.beq i j)) = true := by decide +kernel
  have h3 := imp_spec (allTo_iff.mp (allTo_iff.mp h2 i i.2) j j.2) (by rw [h1, Nat.beq_refl])
  exact Fin.ext (Nat.eq_of_beq_eq_true h3)

theorem entOK_spec {T q w a b c d e f : ℕ} (h : entOK Q T q w a b c d e f = true) :
    (look T a b = c + 1 ∧ look T a d = e + 1 ∧ look T f b = d + 1 ∧ look T f c = e + 1) ∧
    (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f) ∧ (b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f) ∧
    (c ≠ d ∧ c ≠ e ∧ c ≠ f) ∧ (d ≠ e ∧ d ≠ f) ∧ e ≠ f ∧
    (a < 15 ∧ b < 15 ∧ c < 15 ∧ d < 15 ∧ e < 15 ∧ f < 15) ∧ entJ w < 80 ∧
    permOK (entS w) (entI w) = true ∧
    mapsTo (swT q a b c d e f) (Q.get (entJ w)) (entS w) = true := by
  unfold entOK at h
  obtain ⟨h1, h⟩ := cond_false_right h
  obtain ⟨h2, h⟩ := cond_false_right h
  obtain ⟨h3, h⟩ := cond_false_right h
  obtain ⟨h4, h⟩ := cond_false_right h
  obtain ⟨n1, h⟩ := cond_false_right h
  obtain ⟨n2, h⟩ := cond_false_right h
  obtain ⟨n3, h⟩ := cond_false_right h
  obtain ⟨n4, h⟩ := cond_false_right h
  obtain ⟨n5, h⟩ := cond_false_right h
  obtain ⟨l1, h⟩ := cond_false_right h
  obtain ⟨l2, h⟩ := cond_false_right h
  obtain ⟨l3, h⟩ := cond_false_right h
  obtain ⟨l4, h⟩ := cond_false_right h
  obtain ⟨l5, h⟩ := cond_false_right h
  obtain ⟨l6, h⟩ := cond_false_right h
  obtain ⟨l7, h⟩ := cond_false_right h
  obtain ⟨p, h⟩ := cond_false_right h
  rw [Nat.blt_eq] at l1 l2 l3 l4 l5 l6 l7
  have m1 := ne5_spec n1
  have m2 := ne5_spec n2
  have m3 := ne5_spec n3
  have m4 := ne5_spec n4
  have m5 := ne5_spec n5
  exact ⟨⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
    Nat.eq_of_beq_eq_true h4⟩, m1, m2.2, m3.2.2, m4.2.2.2, m5.2.2.2.2,
    ⟨l1, l2, l3, l4, l5, l6⟩, l7, p, h⟩

/-- Every entry describes a Pasch switch of system `i` and names the class of the result. -/
theorem entry_spec {i : Fin 80} {w : ℕ}
    (h : entryOK Q (table (Q.get i)) (Q.get i) w = true) :
    ∃ (a b c d e f : Fin 15) (j : Fin 80), (a : ℕ) = entA w ∧ (b : ℕ) = entB w ∧
      (d : ℕ) = entD w ∧ (j : ℕ) = entJ w ∧ HasP (rep i) a b c d e f ∧
      ∀ S' : STS, S'.blocks = ((rep i).blocks \ old a b c d e f) ∪ new a b c d e f →
        Iso S' (rep j) := by
  unfold entryOK at h
  obtain ⟨⟨e1, e2, e3, e4⟩, n1, n2, n3, n4, n5, ⟨l1, l2, l3, l4, l5, l6⟩, l7, p, m⟩ := entOK_spec h
  generalize Nat.pred (look (table (Q.get i)) (entA w) (entB w)) = c at *
  generalize Nat.pred (look (table (Q.get i)) (entA w) (entD w)) = e at *
  generalize Nat.pred (look (table (Q.get i)) (entB w) (entD w)) = f at *
  have hP : HasP (rep i) ⟨_, l1⟩ ⟨_, l2⟩ ⟨_, l3⟩ ⟨_, l4⟩ ⟨_, l5⟩ ⟨_, l6⟩ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true, Fin.mk.injEq]
      exact ⟨n1, n2, n3, n4, n5⟩
    · unfold rep; exact (tri_sys _).mpr e1
    · unfold rep; exact (tri_sys _).mpr e2
    · unfold rep; exact (tri_sys _).mpr e3
    · unfold rep; exact (tri_sys _).mpr e4
  refine ⟨⟨_, l1⟩, ⟨_, l2⟩, ⟨_, l3⟩, ⟨_, l4⟩, ⟨_, l5⟩, ⟨_, l6⟩, ⟨_, l7⟩, rfl, rfl, rfl, rfl, hP, ?_⟩
  intro S' hS'
  obtain ⟨σ, hσ⟩ := has_of_mapsTo (wfQ (by omega)) (ext_swT (has_rep i) hP hS') p m
  exact iso_iff.mpr ⟨σ.symm, eq_rep (i := ⟨_, l7⟩) hσ⟩

theorem mem_of_complete {T : ℕ} {l : List ℕ} (h : complete T l = true) {a b c d e f : ℕ}
    (ha : a < 15) (hb : b < 15) (hd : d < 15) (hab : a < b) (haf : a < f) (hbc : b < c)
    (hbd : b < d) (hbe : b < e) (h1 : look T a b = c + 1) (h2 : look T a d = e + 1)
    (h3 : look T b d = f + 1) (h4 : look T c e = f + 1) :
    ∃ w ∈ l, entA w = a ∧ entB w = b ∧ entD w = d := by
  have k := imp_spec (allTo_iff.mp (allTo_iff.mp h a ha) b hb) (by rw [Nat.blt_eq]; exact hab)
  have k := imp_spec (allTo_iff.mp k d hd) (by rw [Nat.blt_eq]; exact hbd)
  have k := imp_spec k (by rw [h1, Nat.blt_eq]; exact Nat.succ_lt_succ hbc)
  have k := imp_spec k (by rw [h2, Nat.blt_eq]; exact Nat.succ_lt_succ hbe)
  have k := imp_spec k (by rw [h3, Nat.blt_eq]; exact Nat.succ_lt_succ haf)
  have k := imp_spec k (by
    rw [h1, h2, h3, Nat.pred_succ, Nat.pred_succ, h4, Nat.beq_refl])
  obtain ⟨w, hw, hc⟩ := memC_spec k
  exact ⟨w, hw, ent_code ha hb hd hc⟩

/-- A Pasch configuration of system `i` in normal position has an entry. -/
theorem exists_entry {i : Fin 80} {l : List ℕ} (hl : repOK Q NB IV l i = true)
    {a b c d e f : Fin 15} (h : HasP (rep i) a b c d e f) (hab : a < b) (haf : a < f)
    (hbc : b < c) (hbd : b < d) (hbe : b < e) :
    ∃ w ∈ l, entA w = a ∧ entB w = b ∧ entD w = d := by
  obtain ⟨_, h1, h2, h3, h4⟩ := h
  unfold rep at h1 h2 h3 h4
  exact mem_of_complete (repOK_spec hl).2.2.2.1 a.2 b.2 d.2 hab haf hbc hbd hbe
    ((tri_sys _).mp h1) ((tri_sys _).mp h2) ((tri_sys _).mp h3.swap.rot)
    ((tri_sys _).mp h4.swap.rot)

theorem switch_rep {i : Fin 80} {S' : STS} (h : PaschSwitch (rep i) S') :
    ∃ j : Fin 80, Iso S' (rep j) ∧ (j = i ∨ (NB.get i).testBit j = true) := by
  obtain ⟨l, hl⟩ := exists_list i i.2
  obtain ⟨_, _, h3, _, h5, _⟩ := repOK_spec hl
  obtain ⟨a, b, c, d, e, f, hP, hS'⟩ := paschSwitch_iff.mp h
  obtain ⟨a', b', c', d', e', f', ⟨hP', hO, hN⟩, k1, k2, k3, k4, k5⟩ :=
    Cfg.normal (S := rep i) ⟨hP, rfl, rfl⟩
  obtain ⟨w, hw, wa, wb, wd⟩ := exists_entry hl hP' k1 k2 k3 k4 k5
  obtain ⟨a1, b1, c1, d1, e1, f1, j, ja, jb, jd, jj, hP1, hs⟩ := entry_spec (h3 w hw)
  obtain rfl : a1 = a' := Fin.ext (by omega)
  obtain rfl : b1 = b' := Fin.ext (by omega)
  obtain rfl : d1 = d' := Fin.ext (by omega)
  obtain rfl : c1 = c' := hP1.2.1.unique hP'.2.1
  obtain rfl : e1 = e' := hP1.2.2.1.unique hP'.2.2.1
  obtain rfl : f1 = f' := hP1.2.2.2.1.swap.rot.unique hP'.2.2.2.1.swap.rot
  refine ⟨j, hs S' (by rw [hS', hO, hN]), ?_⟩
  by_cases hji : j = i
  · exact Or.inl hji
  · right
    rw [← h5, nbr_spec]
    exact ⟨fun e => hji (Fin.ext e), w, hw, jj.symm⟩

theorem neighbour {i j : Fin 80} (h : (NB.get i).testBit j = true) :
    j ≠ i ∧ ∃ S', PaschSwitch (rep i) S' ∧ Iso S' (rep j) := by
  obtain ⟨l, hl⟩ := exists_list i i.2
  obtain ⟨_, _, h3, _, h5, _⟩ := repOK_spec hl
  rw [← h5, nbr_spec] at h
  obtain ⟨hne, w, hw, hj⟩ := h
  refine ⟨fun e => hne (congrArg Fin.val e), ?_⟩
  obtain ⟨a, b, c, d, e, f, j', _, _, _, jj, hP, hs⟩ := entry_spec (h3 w hw)
  obtain rfl : j' = j := Fin.ext (by omega)
  obtain ⟨S', hS'⟩ := hP.exists_switch
  exact ⟨S', paschSwitch_iff.mpr ⟨a, b, c, d, e, f, hP, hS'⟩, hs S' hS'⟩

/-! ### The graph -/

/-- The 80 classes. -/
noncomputable def cls (i : Fin 80) : IsoClass := ⟦rep i⟧

theorem cls_eq {S : STS} {i : Fin 80} : (⟦S⟧ : IsoClass) = cls i ↔ Iso S (rep i) :=
  Quotient.eq

theorem cls_bij : Function.Bijective cls := by
  constructor
  · intro i j h; exact rep_inj (cls_eq.mp h)
  · intro p
    obtain ⟨S, rfl⟩ := Quotient.exists_rep p
    obtain ⟨i, hi⟩ := exists_iso S
    exact ⟨i, (cls_eq.mpr hi).symm⟩

theorem rel_cls {i j : Fin 80} (hij : i ≠ j) :
    (∃ S S' : STS, (⟦S⟧ : IsoClass) = cls i ∧ (⟦S'⟧ : IsoClass) = cls j ∧ PaschSwitch S S') ↔
      (NB.get i).testBit j = true := by
  constructor
  · rintro ⟨S, S', h1, h2, h3⟩
    obtain ⟨σ, hσ⟩ := iso_iff.mp (cls_eq.mp h1)
    have h4 := h3.relabel σ
    rw [hσ] at h4
    obtain ⟨k, hk, hk'⟩ := switch_rep h4
    have h5 : cls j = cls k := h2.symm.trans (cls_eq.mpr ((iso_relabel S' σ).trans hk))
    obtain rfl := cls_bij.1 h5
    exact hk'.resolve_left (Ne.symm hij)
  · intro h
    obtain ⟨_, S', h1, h2⟩ := neighbour h
    exact ⟨rep i, S', rfl, cls_eq.mpr h2, h1⟩

theorem adj_cls {i j : Fin 80} : switchGraph.Adj (cls i) (cls j) ↔
    i ≠ j ∧ ((NB.get i).testBit j = true ∨ (NB.get j).testBit i = true) := by
  unfold switchGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h1, h2⟩
    have hij : i ≠ j := fun e => h1 (congrArg cls e)
    exact ⟨hij, h2.imp (rel_cls hij).mp (rel_cls hij.symm).mp⟩
  · rintro ⟨hij, h2⟩
    exact ⟨fun e => hij (cls_bij.1 e), h2.imp (rel_cls hij).mpr (rel_cls hij.symm).mpr⟩

/-! ### Distances -/

/-- Add all neighbours of the members of a set of systems. -/
noncomputable def expand (B : ℕ) : ℕ :=
  Nat.rec B (fun k ih => Nat.lor ih
    (cond (Nat.beq (Nat.land (Nat.shiftRight B k) 1) 1) (NB.get k) 0)) 80

/-- The systems reached from system `i` in at most `r` steps. -/
noncomputable def ball (i r : ℕ) : ℕ := Nat.rec (Nat.shiftLeft 1 i) (fun _ B => expand B) r

theorem testBit_of_beq {B k : ℕ} (h : Nat.beq (Nat.land (Nat.shiftRight B k) 1) 1 = true) :
    B.testBit k = true := by
  have h1 : (B >>> k) &&& 1 = 1 := Nat.eq_of_beq_eq_true h
  have h2 : ((B >>> k) &&& 1).testBit 0 = true := by rw [h1]; rfl
  rw [Nat.testBit_and, Nat.testBit_shiftRight] at h2
  simpa using h2

theorem expand_spec {B j : ℕ} (h : (expand B).testBit j = true) :
    B.testBit j = true ∨ ∃ k < 80, B.testBit k = true ∧ (NB.get k).testBit j = true := by
  unfold expand at h
  have : ∀ n ≤ 80, (Nat.rec B (fun k ih => Nat.lor ih
      (cond (Nat.beq (Nat.land (Nat.shiftRight B k) 1) 1) (NB.get k) 0)) n : ℕ).testBit j = true →
      B.testBit j = true ∨ ∃ k < 80, B.testBit k = true ∧ (NB.get k).testBit j = true := by
    intro n
    induction n with
    | zero => intro _ h; exact Or.inl h
    | succ n ih =>
      intro hn h
      replace h : ((Nat.rec B (fun k ih => Nat.lor ih
        (cond (Nat.beq (Nat.land (Nat.shiftRight B k) 1) 1) (NB.get k) 0)) n : ℕ) |||
        (cond (Nat.beq (Nat.land (Nat.shiftRight B n) 1) 1) (NB.get n) 0)).testBit j = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact ih (by omega) h
      · cases hb : Nat.beq (Nat.land (Nat.shiftRight B n) 1) 1 with
        | true => rw [hb] at h; exact Or.inr ⟨n, by omega, testBit_of_beq hb, h⟩
        | false => rw [hb] at h; simp at h
  exact this 80 le_rfl h

theorem ball_walk {i : Fin 80} (r : ℕ) : ∀ j : Fin 80, (ball i r).testBit j = true →
    ∃ p : switchGraph.Walk (cls i) (cls j), p.length ≤ r := by
  induction r with
  | zero =>
    intro j h
    replace h : (1 <<< (i : ℕ)).testBit j = true := h
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h
    obtain rfl : i = j := Fin.ext (by simpa using h)
    exact ⟨.nil, le_rfl⟩
  | succ r ih =>
    intro j h
    replace h : (expand (ball i r)).testBit j = true := h
    rcases expand_spec h with h | ⟨k, hk, h1, h2⟩
    · obtain ⟨p, hp⟩ := ih j h
      exact ⟨p, by omega⟩
    · obtain ⟨p, hp⟩ := ih ⟨k, hk⟩ h1
      have hne : (⟨k, hk⟩ : Fin 80) ≠ j := fun e => (neighbour (i := ⟨k, hk⟩) h2).1 e.symm
      have ha : switchGraph.Adj (cls ⟨k, hk⟩) (cls j) := adj_cls.mpr ⟨hne, Or.inl h2⟩
      exact ⟨p.concat ha, by rw [SimpleGraph.Walk.length_concat]; omega⟩

theorem ball_full : allTo 79 (fun i => Nat.beq (ball i 11) 604462909807314587353087) = true := by
  decide +kernel

theorem short_walk {i j : Fin 80} (hi : (i : ℕ) < 79) (hj : (j : ℕ) < 79) :
    ∃ p : switchGraph.Walk (cls i) (cls j), p.length ≤ 11 := by
  apply ball_walk
  rw [Nat.eq_of_beq_eq_true (allTo_iff.mp ball_full i hi)]
  have : (604462909807314587353087 : ℕ) = 2 ^ 79 - 1 := by norm_num
  rw [this, Nat.testBit_two_pow_sub_one]
  simpa using hj

/-- Neighbours stay below 79, and their levels differ by at most one. -/
theorem levels : allTo 80 (fun i => allTo 80 fun j =>
    imp (Nat.beq (Nat.land (Nat.shiftRight (NB.get i) j) 1) 1)
      (cond (Nat.blt i 79) (cond (Nat.blt j 79) (cond (Nat.ble (LV.get j) (Nat.succ (LV.get i)))
        (Nat.ble (LV.get i) (Nat.succ (LV.get j))) false) false) false)) = true := by
  decide +kernel

theorem beq_of_testBit {B k : ℕ} (h : B.testBit k = true) :
    Nat.beq (Nat.land (Nat.shiftRight B k) 1) 1 = true := by
  have h1 : (B >>> k) &&& 1 = 1 := by
    rw [Nat.and_one_is_mod]
    rw [Nat.testBit_eq_decide_div_mod_eq] at h
    rw [Nat.shiftRight_eq_div_pow]
    simpa using h
  change Nat.beq ((B >>> k) &&& 1) 1 = true
  rw [h1]
  rfl

theorem level_adj {i j : Fin 80} (h : switchGraph.Adj (cls i) (cls j)) :
    (i : ℕ) < 79 ∧ (j : ℕ) < 79 ∧ LV.get j ≤ LV.get i + 1 := by
  have key : ∀ i j : Fin 80, (NB.get i).testBit j = true → (i : ℕ) < 79 ∧ (j : ℕ) < 79 ∧
      LV.get j ≤ LV.get i + 1 ∧ LV.get i ≤ LV.get j + 1 := by
    intro i j h
    have k := imp_spec (allTo_iff.mp (allTo_iff.mp levels i i.2) j j.2) (beq_of_testBit h)
    obtain ⟨k1, k⟩ := cond_false_right k
    obtain ⟨k2, k⟩ := cond_false_right k
    obtain ⟨k3, k4⟩ := cond_false_right k
    rw [Nat.blt_eq] at k1 k2
    exact ⟨k1, k2, Nat.le_of_ble_eq_true k3, Nat.le_of_ble_eq_true k4⟩
  rcases (adj_cls.mp h).2 with h | h
  · obtain ⟨h1, h2, h3, _⟩ := key i j h; exact ⟨h1, h2, h3⟩
  · obtain ⟨h1, h2, _, h3⟩ := key j i h; exact ⟨h2, h1, h3⟩

/-- The number of a class. -/
noncomputable def num (p : IsoClass) : Fin 80 := (Equiv.ofBijective cls cls_bij).symm p

theorem cls_num (p : IsoClass) : cls (num p) = p :=
  (Equiv.ofBijective cls cls_bij).apply_symm_apply p

theorem num_cls (i : Fin 80) : num (cls i) = i :=
  (Equiv.ofBijective cls cls_bij).symm_apply_apply i

theorem level_step {p q : IsoClass} (h : switchGraph.Adj p q) :
    (num p : ℕ) < 79 ∧ (num q : ℕ) < 79 ∧ LV.get (num q) ≤ LV.get (num p) + 1 := by
  rw [← cls_num p, ← cls_num q] at h
  exact level_adj h

/-- The component with 79 classes. -/
noncomputable def bigC : switchGraph.ConnectedComponent :=
  switchGraph.connectedComponentMk (cls 59)

/-- The component of the class without Pasch configurations. -/
noncomputable def oneC : switchGraph.ConnectedComponent :=
  switchGraph.connectedComponentMk (cls 79)

theorem not_adj_last {p : IsoClass} : ¬ switchGraph.Adj (cls 79) p := by
  intro h
  have := (level_step h).1
  rw [num_cls] at this
  exact absurd this (by decide)

theorem walk_from_last {u v : IsoClass} (p : switchGraph.Walk u v) : u = cls 79 → v = cls 79 := by
  cases p with
  | nil => exact id
  | cons h _ => intro e; rw [e] at h; exact absurd h not_adj_last

theorem mem_big {i : Fin 80} : cls i ∈ bigC.supp ↔ (i : ℕ) < 79 := by
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
  unfold bigC
  rw [SimpleGraph.ConnectedComponent.eq]
  constructor
  · intro h
    by_contra hi
    obtain rfl : i = 79 := Fin.ext (by have := i.2; change (i : ℕ) = 79; omega)
    obtain ⟨p⟩ := h
    exact absurd (cls_bij.1 (walk_from_last p rfl)) (by decide)
  · intro h
    obtain ⟨p, _⟩ := short_walk (i := i) (j := 59) h (by decide)
    exact ⟨p⟩

theorem mem_one {i : Fin 80} : cls i ∈ oneC.supp ↔ i = 79 := by
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
  unfold oneC
  rw [SimpleGraph.ConnectedComponent.eq]
  constructor
  · rintro ⟨p⟩
    exact cls_bij.1 (walk_from_last p.reverse rfl)
  · rintro rfl; exact SimpleGraph.Reachable.refl _

theorem supp_big : bigC.supp = cls '' {i | (i : ℕ) < 79} := by
  ext p
  constructor
  · intro h; exact ⟨num p, mem_big.mp (by rwa [cls_num]), cls_num p⟩
  · rintro ⟨i, hi, rfl⟩; exact mem_big.mpr hi

theorem supp_one : oneC.supp = {cls 79} := by
  ext p
  rw [Set.mem_singleton_iff]
  constructor
  · intro h
    have : num p = 79 := mem_one.mp (by rwa [cls_num])
    rw [← this, cls_num]
  · rintro rfl; exact mem_one.mpr rfl

theorem ncard_big : bigC.supp.ncard = 79 := by
  rw [supp_big, Set.ncard_image_of_injective _ cls_bij.1]
  have : {i : Fin 80 | (i : ℕ) < 79} = ↑(Finset.univ.filter fun i : Fin 80 => (i : ℕ) < 79) := by
    ext i; simp
  rw [this, Set.ncard_coe_finset]
  decide +kernel

/-- A walk in the graph that starts in a component is a walk in that component. -/
theorem lift_walk (C : switchGraph.ConnectedComponent) {u v : IsoClass}
    (p : switchGraph.Walk u v) : ∀ (hu : u ∈ C.supp) (hv : v ∈ C.supp),
    ∃ q : C.toSimpleGraph.Walk ⟨u, hu⟩ ⟨v, hv⟩, q.length = p.length := by
  induction p with
  | nil => intro hu hv; exact ⟨.nil, rfl⟩
  | @cons u w v h p ih =>
    intro hu hv
    have hw : w ∈ C.supp := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu ⊢
      rw [← hu]
      exact SimpleGraph.ConnectedComponent.eq.mpr h.symm.reachable
    obtain ⟨q, hq⟩ := ih hw hv
    have ha : C.toSimpleGraph.Adj ⟨u, hu⟩ ⟨w, hw⟩ := h
    exact ⟨.cons ha q, by simp [hq]⟩

theorem level_walk {C : switchGraph.ConnectedComponent} {u v : C.supp}
    (p : C.toSimpleGraph.Walk u v) : LV.get (num v) ≤ LV.get (num u) + p.length := by
  induction p with
  | nil => simp
  | @cons u w v h p ih =>
    have h' : switchGraph.Adj (u : IsoClass) w := h
    have := (level_step h').2.2
    rw [SimpleGraph.Walk.length_cons]
    omega

theorem ediam_big : bigC.toSimpleGraph.ediam = 11 := by
  apply le_antisymm
  · apply SimpleGraph.ediam_le_of_edist_le
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    have hu' := mem_big.mp (by rwa [cls_num u] : cls (num u) ∈ bigC.supp)
    have hv' := mem_big.mp (by rwa [cls_num v] : cls (num v) ∈ bigC.supp)
    have h := short_walk hu' hv'
    rw [cls_num, cls_num] at h
    obtain ⟨p, hp⟩ := h
    obtain ⟨q, hq⟩ := lift_walk bigC p hu hv
    refine (SimpleGraph.edist_le q).trans ?_
    rw [hq]
    exact_mod_cast hp
  · have h1 : cls 59 ∈ bigC.supp := mem_big.mpr (by decide)
    have h2 : cls 57 ∈ bigC.supp := mem_big.mpr (by decide)
    refine le_trans ?_ (SimpleGraph.edist_le_ediam (u := ⟨cls 59, h1⟩) (v := ⟨cls 57, h2⟩))
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_lt hlt)
    rw [← hp] at hlt
    have h3 := level_walk p
    simp only [num_cls] at h3
    have h4 : LV.get 57 = 11 := by decide +kernel
    have h5 : LV.get 59 = 0 := by decide +kernel
    have h6 : p.length < 11 := by exact_mod_cast hlt
    change LV.get 57 ≤ LV.get 59 + p.length at h3
    omega

theorem ediam_one : oneC.toSimpleGraph.ediam = 0 := by
  have : Subsingleton oneC.supp := by
    rw [supp_one]; infer_instance
  exact SimpleGraph.ediam_eq_zero_of_subsingleton

theorem components (C : switchGraph.ConnectedComponent) : C = bigC ∨ C = oneC := by
  induction C using SimpleGraph.ConnectedComponent.ind with
  | _ p =>
    rw [← cls_num p]
    rcases Nat.lt_or_ge (num p) 79 with h | h
    · exact Or.inl (mem_big.mpr h)
    · right
      have : num p = 79 := Fin.ext (by have := (num p).2; change (num p : ℕ) = 79; omega)
      exact mem_one.mpr this

/-! ### The class without Pasch configurations -/

theorem last_complete : complete (table (Q.get 79)) [] = true := by decide +kernel

theorem last_no_pasch {a b c d e f : Fin 15} : ¬ HasP (rep 79) a b c d e f := by
  intro hP
  obtain ⟨a, b, c, d, e, f, ⟨⟨_, h1, h2, h3, h4⟩, _, _⟩, k1, k2, k3, k4, k5⟩ :=
    Cfg.normal (S := rep 79) ⟨hP, rfl, rfl⟩
  unfold rep at h1 h2 h3 h4
  obtain ⟨w, hw, _⟩ := mem_of_complete last_complete a.2 b.2 d.2 k1 k2 k3 k4 k5
    ((tri_sys _).mp h1) ((tri_sys _).mp h2) ((tri_sys _).mp h3.swap.rot)
    ((tri_sys _).mp h4.swap.rot)
  simp at hw

theorem some_neighbour : ∀ i : Fin 79, ∃ j : Fin 80, (NB.get i).testBit j = true := by
  decide +kernel

theorem mem_one_iff_antiPasch (S : STS) : (⟦S⟧ : IsoClass) ∈ oneC.supp ↔ AntiPasch S := by
  obtain ⟨i, hi⟩ := exists_iso S
  rw [cls_eq.mpr hi, mem_one]
  constructor
  · rintro rfl ⟨a, b, c, d, e, f, hP⟩
    obtain ⟨σ, hσ⟩ := iso_iff.mp hi
    obtain ⟨h0, h1, h2, h3, h4⟩ := hP
    refine last_no_pasch (a := σ a) (b := σ b) (c := σ c) (d := σ d) (e := σ e) (f := σ f) ?_
    rw [← hσ]
    exact ⟨nodup_map σ h0, tri_relabel.mpr h1, tri_relabel.mpr h2, tri_relabel.mpr h3,
      tri_relabel.mpr h4⟩
  · intro hA
    by_contra hne
    have hlt : (i : ℕ) < 79 := by
      have := i.2
      have : (i : ℕ) ≠ 79 := fun e => hne (Fin.ext e)
      omega
    obtain ⟨j, hj⟩ := some_neighbour ⟨i, hlt⟩
    obtain ⟨_, S', hS', _⟩ := neighbour (i := i) hj
    obtain ⟨σ, hσ⟩ := iso_iff.mp hi.symm
    have h := hS'.relabel σ
    rw [hσ] at h
    obtain ⟨a, b, c, d, e, f, h0, h1, h2, h3, h4, _⟩ := h
    exact hA ⟨a, b, c, d, e, f, h0, h1, h2, h3, h4⟩

/-! ### The main theorem -/

/-- There are 80 isomorphism classes of Steiner triple systems of order 15. The graph that joins
two classes when a Pasch switch turns one into the other has exactly two connected components:
one with 79 classes and diameter 11, and one with a single class (diameter 0), which is the class
of the systems without Pasch configurations. -/
theorem pasch_switch_graph_STS15 :
    Nat.card IsoClass = 80 ∧
    ∃ C₁ C₂ : switchGraph.ConnectedComponent, C₁ ≠ C₂ ∧ (∀ C, C = C₁ ∨ C = C₂) ∧
      C₁.supp.ncard = 79 ∧ C₁.toSimpleGraph.ediam = 11 ∧
      C₂.supp.ncard = 1 ∧ C₂.toSimpleGraph.ediam = 0 ∧
      ∀ S : STS, (⟦S⟧ : IsoClass) ∈ C₂.supp ↔ AntiPasch S := by
  refine ⟨?_, bigC, oneC, ?_, components, ncard_big, ediam_big, ?_, ediam_one,
    mem_one_iff_antiPasch⟩
  · rw [← Nat.card_congr (Equiv.ofBijective cls cls_bij), Nat.card_eq_fintype_card,
      Fintype.card_fin]
  · intro h
    have := ncard_big
    rw [h, supp_one, Set.ncard_singleton] at this
    omega
  · rw [supp_one, Set.ncard_singleton]

/-- The same diameters with Mathlib's natural-number `diam`. -/
theorem pasch_switch_graph_diam :
    bigC.toSimpleGraph.diam = 11 ∧ oneC.toSimpleGraph.diam = 0 := by
  constructor
  · unfold SimpleGraph.diam; rw [ediam_big]; rfl
  · unfold SimpleGraph.diam; rw [ediam_one]; rfl

end STS15

#print axioms STS15.pasch_switch_graph_STS15
#print axioms STS15.pasch_switch_graph_diam
