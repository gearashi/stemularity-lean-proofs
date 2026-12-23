/-
From codes to graphs: every labelled simple graph on eight vertices has exactly
one code `(A, m)` with `A < 2^7`, `m < 2^21`, and it is Hamiltonian (in the
sense of Mathlib) exactly when graph `m` on the first seven vertices has a
Hamiltonian path with both ends in the neighbourhood `A` of the last vertex.
-/
module

public import HamEight.Search
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

@[expose] public section

namespace HamEight

theorem eidx_comm : ∀ i j : Fin 8, eidx i j = eidx j i := by decide

/-- The graph on `0, …, 7` with code `(A, m)`: vertex `7` is joined to the vertices in `A`, the
rest is the graph with code `m`. -/
def gr (A m : ℕ) : SimpleGraph (Fin 8) where
  Adj x y := x ≠ y ∧ (if x = 7 then A.testBit y = true
    else if y = 7 then A.testBit x = true else m.testBit (eidx x y) = false)
  symm := ⟨by
    rintro x y ⟨h, h'⟩
    refine ⟨h.symm, ?_⟩
    rw [eidx_comm y x]
    split_ifs at h' ⊢ with h1 h2 h2
    · exact absurd (h2.trans h1.symm) h
    · exact h'
    · exact h'
    · exact h'⟩
  loopless := ⟨fun x h => h.1 rfl⟩

theorem castSucc_ne_seven (i : Fin 7) : i.castSucc ≠ (7 : Fin 8) := (Fin.castSucc_lt_last i).ne

theorem gr_castSucc (A m : ℕ) (i j : Fin 7) :
    (gr A m).Adj i.castSucc j.castSucc ↔ Adj7 m i j := by
  simp only [gr, Adj7, castSucc_ne_seven, ite_false, ne_eq, Fin.castSucc_inj, Fin.val_castSucc]

theorem gr_last (A m : ℕ) (i : Fin 7) :
    (gr A m).Adj 7 i.castSucc ↔ A.testBit i = true := by
  simp [gr, (castSucc_ne_seven i).symm]

/-- Every list of vertices that avoids `7` comes from a list of the first seven vertices. -/
theorem exists_map_castSucc (l : List (Fin 8)) (h : (7 : Fin 8) ∉ l) :
    ∃ l' : List (Fin 7), l'.map Fin.castSucc = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons x l ih =>
    rw [List.mem_cons, not_or] at h
    obtain ⟨l', rfl⟩ := ih h.2
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr (Ne.symm h.1 : x ≠ Fin.last 7)
    exact ⟨i :: l', rfl⟩

theorem isHamiltonian_gr (A m : ℕ) :
    (gr A m).IsHamiltonian ↔ ∃ (w : Fin 7) (l : List (Fin 7)),
      l.length = 6 ∧ (w :: l).IsChain (Adj7 m) ∧ (w :: l).Nodup ∧ A.testBit w = true ∧
        A.testBit ((w :: l).getLast (List.cons_ne_nil _ _)) = true := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := h.exists_isHamiltonianCycle (7 : Fin 8)
    -- drop the last step of the cycle: a Hamiltonian path from `7` to the vertex before it
    have hq := hp.isHamiltonian_dropLast
    have hadj : (gr A m).Adj p.penultimate 7 := p.adj_penultimate hp.not_nil
    generalize p.dropLast = q at hq
    have hlen : q.support.length = 8 := by simpa using hq.length_support
    have hnd := hq.isPath.support_nodup
    have hch := q.isChain_adj_support
    have hlast := q.getLast_support
    obtain ⟨L, hL⟩ : ∃ L, q.support = 7 :: L := ⟨_, q.cons_tail_support.symm⟩
    simp only [hL] at hlen hnd hch hlast
    rw [List.nodup_cons] at hnd
    obtain ⟨L', rfl⟩ := exists_map_castSucc L hnd.1
    rw [List.length_cons, List.length_map] at hlen
    obtain ⟨w, l, rfl⟩ := List.exists_cons_of_length_eq_add_one (Nat.succ.inj hlen)
    rw [List.map_cons, List.isChain_cons_cons] at hch
    refine ⟨w, l, by simpa using hlen, ?_, ?_, (gr_last A m w).mp hch.1, ?_⟩
    · have := hch.2
      rw [← List.map_cons, List.isChain_map] at this
      exact this.imp fun a b hab => (gr_castSucc A m a b).mp hab
    · exact hnd.2.of_map _
    · rw [List.getLast_cons (by simp), List.getLast_map] at hlast
      rw [← gr_last A m, hlast]
      exact hadj.symm
  · rintro ⟨w, l, hl, hc, hn, hw, hA⟩
    have hch : (7 :: (w :: l).map Fin.castSucc).IsChain (gr A m).Adj := by
      rw [List.map_cons, List.isChain_cons_cons, ← List.map_cons, List.isChain_map]
      exact ⟨(gr_last A m w).mpr hw, hc.imp fun a b hab => (gr_castSucc A m a b).mpr hab⟩
    have hnd : (7 :: (w :: l).map Fin.castSucc).Nodup := by
      rw [List.nodup_cons]
      refine ⟨fun h => ?_, hn.map (Fin.castSucc_injective 7)⟩
      obtain ⟨i, -, hi⟩ := List.mem_map.mp h
      exact castSucc_ne_seven i hi
    have hne : (7 :: (w :: l).map Fin.castSucc) ≠ [] := List.cons_ne_nil _ _
    let q := SimpleGraph.Walk.ofSupport _ hne hch
    have hqs : q.support = 7 :: (w :: l).map Fin.castSucc :=
      SimpleGraph.Walk.support_ofSupport hne hch
    have hql : q.length = 7 := by
      rw [SimpleGraph.Walk.length_ofSupport hne hch]; simp [hl]
    have hqh : q.IsHamiltonian := by
      rw [SimpleGraph.Walk.isHamiltonian_iff_isPath_and_length_eq]
      refine ⟨SimpleGraph.Walk.IsPath.mk' ?_, by simpa using hql⟩
      rw [hqs]; exact hnd
    refine hqh.isHamiltonian_of_adj ?_ (by omega)
    have h1 : (7 :: (w :: l).map Fin.castSucc).getLast hne =
        ((w :: l).getLast (List.cons_ne_nil _ _)).castSucc := by
      rw [List.getLast_cons (by simp), List.getLast_map]
    rw [h1]
    exact (gr_last A m _).mpr hA

/-- The pair of vertices that belongs to position `e`. -/
def pair (e : Fin 21) : Fin 7 × Fin 7 :=
  [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3), (0, 4), (1, 4), (2, 4), (3, 4),
    (0, 5), (1, 5), (2, 5), (3, 5), (4, 5), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6)].get e

theorem pair_ne : ∀ e : Fin 21, (pair e).1 ≠ (pair e).2 := by decide

theorem eidx_pair : ∀ e : Fin 21, eidx (pair e).1 (pair e).2 = e := by decide

theorem pair_eidx : ∀ (i j : Fin 7) (h : i ≠ j),
    pair ⟨eidx i j, eidx_lt i j h⟩ = (i, j) ∨ pair ⟨eidx i j, eidx_lt i j h⟩ = (j, i) := by decide

/-- Different codes give different graphs. -/
theorem gr_injective {A A' m m' : ℕ} (hA : A < 2 ^ 7) (hA' : A' < 2 ^ 7) (hm : m < 2 ^ 21)
    (hm' : m' < 2 ^ 21) (h : gr A m = gr A' m') : A = A' ∧ m = m' := by
  constructor
  · refine Nat.eq_of_testBit_eq fun i => ?_
    by_cases hi : i < 7
    · have h1 := gr_last A m ⟨i, hi⟩
      rw [h, gr_last] at h1
      exact (Bool.eq_iff_iff.mpr h1).symm
    · have h7 : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right two_pos (not_lt.mp hi)
      rw [Nat.testBit_lt_two_pow (hA.trans_le h7), Nat.testBit_lt_two_pow (hA'.trans_le h7)]
  · refine Nat.eq_of_testBit_eq fun e => ?_
    by_cases he : e < 21
    · have h1 := gr_castSucc A m (pair ⟨e, he⟩).1 (pair ⟨e, he⟩).2
      rw [h, gr_castSucc, Adj7, Adj7, eidx_pair] at h1
      have h2 := pair_ne ⟨e, he⟩
      simp only [ne_eq, h2, not_false_eq_true, true_and] at h1
      cases h3 : m.testBit e <;> cases h4 : m'.testBit e <;> simp_all
    · have h7 : 2 ^ 21 ≤ 2 ^ e := Nat.pow_le_pow_right two_pos (not_lt.mp he)
      rw [Nat.testBit_lt_two_pow (hm.trans_le h7), Nat.testBit_lt_two_pow (hm'.trans_le h7)]

/-- Every graph has a code. -/
theorem gr_surjective (G : SimpleGraph (Fin 8)) :
    ∃ A < 2 ^ 7, ∃ m < 2 ^ 21, gr A m = G := by
  classical
  refine ⟨Nat.ofBits fun i : Fin 7 => decide (G.Adj 7 i.castSucc), Nat.ofBits_lt_two_pow _,
    Nat.ofBits fun e : Fin 21 => !decide (G.Adj (pair e).1.castSucc (pair e).2.castSucc),
    Nat.ofBits_lt_two_pow _, ?_⟩
  set A := Nat.ofBits fun i : Fin 7 => decide (G.Adj 7 i.castSucc) with hAdef
  set m := Nat.ofBits fun e : Fin 21 =>
    !decide (G.Adj (pair e).1.castSucc (pair e).2.castSucc) with hmdef
  have h1 : ∀ i : Fin 7, (gr A m).Adj 7 i.castSucc ↔ G.Adj 7 i.castSucc := by
    intro i
    rw [gr_last, hAdef, Nat.testBit_ofBits_lt _ _ i.2]
    simp
  have h2 : ∀ i j : Fin 7, (gr A m).Adj i.castSucc j.castSucc ↔ G.Adj i.castSucc j.castSucc := by
    intro i j
    rw [gr_castSucc, Adj7]
    by_cases hij : i = j
    · subst hij; simp
    · rw [hmdef, Nat.testBit_ofBits_lt _ _ (eidx_lt i j hij)]
      rcases pair_eidx i j hij with h | h
      · rw [h]; simp [hij]
      · rw [h]; simp [hij, G.adj_comm]
  ext x y
  by_cases hx : x = 7
  · by_cases hy : y = 7
    · subst hx; subst hy; simp
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (hy : y ≠ Fin.last 7)
      subst hx; exact h1 j
  · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr (hx : x ≠ Fin.last 7)
    by_cases hy : y = 7
    · subst hy; rw [(gr A m).adj_comm, G.adj_comm]; exact h1 i
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (hy : y ≠ Fin.last 7)
      exact h2 i j

/-- Codes and labelled graphs correspond one to one. -/
noncomputable def code : Fin (2 ^ 7) × Fin (2 ^ 21) ≃ SimpleGraph (Fin 8) :=
  Equiv.ofBijective (fun p => gr p.1 p.2) ⟨by
    rintro ⟨A, m⟩ ⟨A', m'⟩ h
    obtain ⟨h1, h2⟩ := gr_injective A.2 A'.2 m.2 m'.2 h
    exact Prod.ext (Fin.ext h1) (Fin.ext h2), by
    intro G
    obtain ⟨A, hA, m, hm, h⟩ := gr_surjective G
    exact ⟨(⟨A, hA⟩, ⟨m, hm⟩), h⟩⟩

theorem code_apply (p : Fin (2 ^ 7) × Fin (2 ^ 21)) : code p = gr p.1 p.2 := rfl

end HamEight
