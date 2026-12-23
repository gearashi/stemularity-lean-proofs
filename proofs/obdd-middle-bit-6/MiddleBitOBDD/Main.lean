module

public import MiddleBitOBDD.Basic
public import MiddleBitOBDD.Diagram
public import MiddleBitOBDD.Cert0
public import MiddleBitOBDD.Cert1
public import MiddleBitOBDD.Cert2
public import MiddleBitOBDD.Cert3

@[expose] public section

/-!
# The minimum OBDD size of the middle bit of 6-bit multiplication is 134

TheoremDB problem P2572.  Main results: `minimum_reduced_obdd_middleBit` and
`minimum_obdd_middleBit`.
-/

namespace MiddleBitOBDD

/-- The twelve input variables: `Sum.inl i` is `x_i`, `Sum.inr i` is `y_i`. -/
abbrev Var : Type := Fin 6 ⊕ Fin 6

/-- The number with binary digits `b 0, ..., b 5` (`b 0` is the lowest digit). -/
def value (b : Fin 6 → Bool) : ℕ := ∑ i : Fin 6, if b i then 2 ^ (i : ℕ) else 0

/-- The middle bit `⌊X * Y / 2 ^ 5⌋ mod 2` of the product of two 6-bit numbers `X` and `Y`. -/
def middleBit (a : Var → Bool) : Bool :=
  decide (value (fun i => a (Sum.inl i)) * value (fun i => a (Sum.inr i)) / 2 ^ 5 % 2 = 1)

/-- The number of a variable: `x_i` has number `i`, `y_i` has number `i + 6`. -/
def idx : Var → ℕ := Sum.elim (fun i => (i : ℕ)) (fun i => (i : ℕ) + 6)

theorem idx_lt (w : Var) : idx w < 12 := by
  rcases w with i | i <;> simp only [idx, Sum.elim_inl, Sum.elim_inr] <;> omega

theorem idx_injective : Function.Injective idx := by decide

theorem idx_surj (j : ℕ) (hj : j < 12) : ∃ w, idx w = j := by
  by_cases h : j < 6
  · exact ⟨Sum.inl ⟨j, h⟩, rfl⟩
  · exact ⟨Sum.inr ⟨j - 6, by omega⟩, by simp only [idx, Sum.elim_inr]; omega⟩

/-- The input coded by a number. -/
def asg (i : ℕ) : Var → Bool := fun w => i.testBit (idx w)

theorem value_testBit : ∀ i < 64, value (fun j => i.testBit j) = i := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem truth_table : ∀ i < 4096,
    truth.testBit i = decide ((i % 64) * (i / 64) / 2 ^ 5 % 2 = 1) := by
  decide +kernel

/-- `truth` is the truth table of the middle bit. -/
theorem truth_spec (i : ℕ) (hi : i < 4096) : middleBit (asg i) = truth.testBit i := by
  have h1 : (fun j : Fin 6 => asg i (Sum.inl j)) = fun j : Fin 6 => (i % 64).testBit j := by
    funext j
    change i.testBit j = _
    rw [show 64 = 2 ^ 6 by norm_num, Nat.testBit_mod_two_pow]
    simp
  have h2 : (fun j : Fin 6 => asg i (Sum.inr j)) = fun j : Fin 6 => (i / 64).testBit j := by
    funext j
    change i.testBit (j + 6) = _
    rw [show 64 = 2 ^ 6 by norm_num, Nat.testBit_div_two_pow]
  rw [middleBit, h1, h2, value_testBit _ (Nat.mod_lt _ (by norm_num)),
    value_testBit _ (by omega), truth_table i hi]

/-! ### Lower bound -/

theorem good (S : ℕ) (h : S < 4096) : Good S := by
  rcases Nat.lt_or_ge S 1024 with h1 | h1
  · exact good0 S (Nat.zero_le _) h1
  rcases Nat.lt_or_ge S 2048 with h2 | h2
  · exact good1 S h1 h2
  rcases Nat.lt_or_ge S 3072 with h3 | h3
  · exact good2 S h2 h3
  · exact good3 S h3 h

/-- An assignment `a` to `S` together with an assignment `x` to the other variables. -/
theorem merge_spec {S a x : ℕ} (hS : S < 4096) (ha : a &&& S = a) (hx : x < 4096)
    (hxS : x &&& S = 0) :
    a + x < 4096 ∧ (∀ j, S.testBit j = true → (a + x).testBit j = a.testBit j) ∧
      ∀ j, S.testBit j = false → (a + x).testBit j = x.testBit j := by
  have hbit : ∀ j, (a.testBit j && S.testBit j) = a.testBit j := fun j => by
    rw [← Nat.testBit_and, ha]
  have hbit' : ∀ j, (x.testBit j && S.testBit j) = false := fun j => by
    rw [← Nat.testBit_and, hxS, Nat.zero_testBit]
  have h0 : a &&& x = 0 := Nat.eq_of_testBit_eq fun j => by
    have h1 := hbit j
    have h2 := hbit' j
    rw [Nat.testBit_and, Nat.zero_testBit]
    revert h1 h2
    cases a.testBit j <;> cases x.testBit j <;> cases S.testBit j <;> simp
  have hor := add_eq_or_of_disjoint a x h0
  have ha' : a < 4096 := lt_of_le_of_lt (by rw [← ha]; exact Nat.and_le_right) hS
  refine ⟨?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [hor]
    exact Nat.or_lt_two_pow (n := 12) ha' hx
  · have h2 := hbit' j
    rw [hj, Bool.and_true] at h2
    rw [hor, Nat.testBit_or, h2, Bool.or_false]
  · have h1 := hbit j
    rw [hj, Bool.and_false] at h1
    rw [hor, Nat.testBit_or, ← h1, Bool.false_or]

/-- The code of the set of the first `k` variables in the order `ord`. -/
def code (ord : Var ≃ Fin 12) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if h : k < 12 then code ord k + 2 ^ idx (ord.symm ⟨k, h⟩) else code ord k

theorem code_spec (ord : Var ≃ Fin 12) : ∀ k ≤ 12, code ord k < 4096 ∧
    ∀ w, (code ord k).testBit (idx w) = decide ((ord w : ℕ) < k) := by
  intro k
  induction k with
  | zero => intro _; simp [code]
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hk' : k < 12 := by omega
    have h3 : (code ord k).testBit (idx (ord.symm ⟨k, hk'⟩)) = false := by simp [h2]
    obtain ⟨h4, -, h5⟩ := add_two_pow (S := 0) (idx_lt (ord.symm ⟨k, hk'⟩))
      (Nat.zero_testBit _) h1 (Nat.and_zero _) h3
    have h6 : code ord (k + 1) = code ord k + 2 ^ idx (ord.symm ⟨k, hk'⟩) := by
      simp [code, hk']
    rw [h6]
    refine ⟨h4, fun w => ?_⟩
    rw [h5, h2, ← Bool.decide_or, decide_eq_decide, idx_injective.eq_iff, Equiv.symm_apply_eq,
      Fin.ext_iff]
    simp only
    omega

theorem code_twelve (ord : Var ≃ Fin 12) : code ord 12 = 4095 := by
  obtain ⟨h1, h2⟩ := code_spec ord 12 le_rfl
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [show (4095 : ℕ) = 2 ^ 12 - 1 by norm_num, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < 12
  · obtain ⟨w, rfl⟩ := idx_surj j hj
    simp [h2, hj]
  · rw [testBit_ge_twelve h1 (not_lt.mp hj)]
    simp [hj]

/-- The number of nodes at one level is at least the growth of the potential. -/
theorem pot_step {ord : Var ≃ Fin 12} {m : ℕ} (B : OBDD ord m) (hB : B.Computes middleBit)
    (k : Fin 12) : pot (code ord (k + 1)) ≤ pot (code ord k) +
      (Finset.univ.filter fun u => B.var u = ord.symm k).card := by
  obtain ⟨hS, hbit⟩ := code_spec ord k k.2.le
  set v : Var := ord.symm k with hv
  have hvk : ord v = k := by simp [hv]
  have hvS : (code ord k).testBit (idx v) = false := by simp [hbit, hvk]
  have hcode : code ord (k + 1) = code ord k + 2 ^ idx v := by simp [code, hv]
  obtain ⟨A, hA, hdep, hdist⟩ := good _ hS (idx v) (idx_lt v) hvS
  rw [hcode]
  refine hA.trans (Nat.add_le_add_left ?_ _)
  have hlt : ∀ w, ord w < ord v → (code ord k).testBit (idx w) = true := by
    intro w hw
    rw [hvk] at hw
    simpa [hbit] using hw
  have hge : ∀ w, ord v ≤ ord w → (code ord k).testBit (idx w) = false := by
    intro w hw
    rw [hvk] at hw
    simpa [hbit] using hw
  refine OBDD.level_bound hB v A asg ?_ ?_
  · intro a ha
    obtain ⟨haS, x, hx, hxS, hxv, hne⟩ := hdep a ha
    obtain ⟨hy, hyS, hybit⟩ := add_two_pow (idx_lt v) hvS hx hxS hxv
    obtain ⟨h1, h2, h3⟩ := merge_spec hS haS hx hxS
    obtain ⟨h1', h2', h3'⟩ := merge_spec hS haS hy hyS
    refine ⟨asg (a + x), asg (a + (x + 2 ^ idx v)), fun w hw => h2 _ (hlt w hw),
      fun w hw => h2' _ (hlt w hw), fun w hw => ?_, ?_⟩
    · have hwv : idx v ≠ idx w := fun h => by
        rw [idx_injective h] at hw
        exact lt_irrefl _ hw
      change (a + x).testBit (idx w) = (a + (x + 2 ^ idx v)).testBit (idx w)
      rw [h3 _ (hge w hw.le), h3' _ (hge w hw.le), hybit]
      simp [hwv]
    · rwa [truth_spec _ h1, truth_spec _ h1']
  · intro a ha a' ha' haa
    obtain ⟨x, hx, hxS, hne⟩ := hdist a ha a' ha' haa
    obtain ⟨h1, h2, h3⟩ := merge_spec hS (hdep a ha).1 hx hxS
    obtain ⟨h1', h2', h3'⟩ := merge_spec hS (hdep a' ha').1 hx hxS
    refine ⟨asg (a + x), asg (a' + x), fun w hw => h2 _ (hlt w hw),
      fun w hw => h2' _ (hlt w hw), fun w hw => ?_, ?_⟩
    · exact (h3 _ (hge w hw)).trans (h3' _ (hge w hw)).symm
    · rwa [truth_spec _ h1, truth_spec _ h1']

theorem pot_zero : pot 0 = 0 := by decide +kernel

theorem pot_full : pot 4095 = 134 := by decide +kernel

theorem pot_le_sum {ord : Var ≃ Fin 12} (g : Fin 12 → ℕ)
    (hg : ∀ k : Fin 12, pot (code ord (k + 1)) ≤ pot (code ord k) + g k) :
    pot (code ord 12) ≤ pot (code ord 0) + ∑ k, g k := by
  have h : ∀ k ≤ 12, pot (code ord k) ≤ pot (code ord 0) +
      ∑ j ∈ Finset.range k, if h : j < 12 then g ⟨j, h⟩ else 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hg ⟨k, by omega⟩
      rw [Finset.sum_range_succ, dite_eq_left (show k < 12 by omega)]
      simp only at h2
      omega
  have h12 := h 12 le_rfl
  rw [Finset.sum_range] at h12
  simpa using h12

/-- **Lower bound.**  Whatever the variable order, every OBDD of the middle bit, reduced or not,
has at least 134 nonterminal nodes. -/
theorem lower_bound {ord : Var ≃ Fin 12} {m : ℕ} (B : OBDD ord m)
    (hB : B.Computes middleBit) : 134 ≤ m := by
  have h := pot_le_sum _ (pot_step B hB)
  rwa [code_twelve, pot_full, show code ord 0 = 0 from rfl, pot_zero, zero_add,
    ← B.card_eq_sum] at h

/-! ### The diagram with 134 nodes -/

/-- The variable order `y3, y2, y1, y0, x3, x2, x4, x5, x1, y4, y5, x0`. -/
def bestOrder : Var ≃ Fin 12 where
  toFun := Sum.elim ![11, 8, 5, 4, 6, 7] ![3, 2, 1, 0, 9, 10]
  invFun := ![Sum.inr 3, Sum.inr 2, Sum.inr 1, Sum.inr 0, Sum.inl 3, Sum.inl 2, Sum.inl 4,
    Sum.inl 5, Sum.inl 1, Sum.inr 4, Sum.inr 5, Sum.inl 0]
  left_inv := by decide
  right_inv := by decide

/-- Variable number `n`: `x0..x5` for `0..5`, `y0..y5` for `6..11`. -/
def varOf (n : ℕ) : Var :=
  if h : n < 6 then Sum.inl ⟨n, h⟩ else Sum.inr (Fin.ofNat 6 (n - 6))

/-- A child entry: `0` and `1` are the sinks, `c + 2` is node number `c`. -/
def childOf : ℕ → Fin 134 ⊕ Bool
  | 0 => Sum.inr false
  | 1 => Sum.inr true
  | c + 2 => if h : c < 134 then Sum.inl ⟨c, h⟩ else Sum.inr false

/-- `rows` packed into one number, 32 bits for each node, for quick look-up. -/
def packed : ℕ :=
  rows.foldr (fun r acc => acc * 2 ^ 32 + (r.1 + 2 ^ 8 * r.2.1 + 2 ^ 20 * r.2.2)) 0

/-- Bits `s, ..., s + 7` of the entry of node `u`. -/
def field (u s : ℕ) : ℕ := Nat.mod (Nat.shiftRight packed (Nat.add (Nat.mul 32 u) s)) 256

set_option maxRecDepth 100000 in
/-- `packed` holds exactly the entries of `rows`. -/
theorem field_spec : ∀ u : Fin 134,
    rows[(u : ℕ)]? = some (field u 0, field u 8, field u 20) := by
  decide +kernel

/-- Is the edge from node `u` to `t` compatible with the variable order? -/
def edgeOk (u : Fin 134) : Fin 134 ⊕ Bool → Bool
  | Sum.inr _ => true
  | Sum.inl w => decide (bestOrder (varOf (field u 0)) < bestOrder (varOf (field w 0)))

set_option maxRecDepth 100000 in
theorem edges_ok : ∀ u : Fin 134,
    edgeOk u (childOf (field u 8)) = true ∧ edgeOk u (childOf (field u 20)) = true := by
  decide +kernel

/-- The diagram listed in `rows`. -/
def best : OBDD bestOrder 134 where
  var u := varOf (field u 0)
  lo u := childOf (field u 8)
  hi u := childOf (field u 20)
  root := Sum.inl 133
  ordered u w h := by
    obtain ⟨h1, h2⟩ := edges_ok u
    rcases h with h | h
    · rw [h] at h1
      exact of_decide_eq_true h1
    · rw [h] at h2
      exact of_decide_eq_true h2

/-- Follow at most `n` edges. -/
def run {m : ℕ} {ord : Var ≃ Fin 12} (B : OBDD ord m) (a : Var → Bool) :
    ℕ → Fin m ⊕ Bool → Option Bool
  | _, Sum.inr b => some b
  | 0, Sum.inl _ => none
  | n + 1, Sum.inl u => run B a n (if a (B.var u) then B.hi u else B.lo u)

theorem eval_of_run {m : ℕ} {ord : Var ≃ Fin 12} (B : OBDD ord m) (a : Var → Bool) :
    ∀ (n : ℕ) (t : Fin m ⊕ Bool) (b : Bool), run B a n t = some b → B.Eval a t b := by
  intro n
  induction n with
  | zero =>
    rintro (u | c) b h
    · simp [run] at h
    · simp only [run, Option.some.injEq] at h
      subst h
      exact OBDD.Eval.sink c
  | succ n ih =>
    rintro (u | c) b h
    · exact OBDD.Eval.node u b (ih _ b (by simpa only [run] using h))
    · simp only [run, Option.some.injEq] at h
      subst h
      exact OBDD.Eval.sink c

set_option maxRecDepth 100000 in
theorem best_run : ∀ i < 4096, run best (asg i) 12 best.root = some (truth.testBit i) := by
  decide +kernel

/-- Every input is coded by a number below `4096`. -/
theorem exists_asg (a : Var → Bool) : ∃ i < 4096, asg i = a := by
  refine ⟨Nat.ofBits fun j : Fin 12 => a (varOf j), Nat.ofBits_lt_two_pow _, ?_⟩
  funext w
  change (Nat.ofBits fun j : Fin 12 => a (varOf j)).testBit (idx w) = a w
  rw [Nat.testBit_ofBits_lt _ _ (idx_lt w)]
  congr 1
  revert w
  decide

theorem best_computes : best.Computes middleBit := by
  intro a
  obtain ⟨i, hi, rfl⟩ := exists_asg a
  rw [truth_spec i hi]
  exact eval_of_run best _ 12 _ _ (best_run i hi)

set_option maxRecDepth 100000 in
/-- Every node except the root has a parent with a larger number. -/
theorem best_parent : ∀ u : Fin 134, u = 133 ∨
    ∃ w : Fin 134, u < w ∧ (best.lo w = Sum.inl u ∨ best.hi w = Sum.inl u) := by
  decide +kernel

theorem best_reachable (u : Fin 134) : best.Reach (Sum.inl u) := by
  have h : ∀ n : ℕ, ∀ u : Fin 134, 133 - (u : ℕ) ≤ n → best.Reach (Sum.inl u) := by
    intro n
    induction n with
    | zero =>
      intro u hu
      have : u = 133 := Fin.ext (by have := u.2; change (u : ℕ) = 133; omega)
      rw [this]
      exact OBDD.Reach.root
    | succ n ih =>
      intro u hu
      rcases best_parent u with rfl | ⟨w, huw, hw⟩
      · exact OBDD.Reach.root
      · have h1 : (u : ℕ) < (w : ℕ) := huw
        have h2 := ih w (by omega)
        rcases hw with hw | hw
        · rw [← hw]; exact OBDD.Reach.lo w h2
        · rw [← hw]; exact OBDD.Reach.hi w h2
  exact h 133 u (by omega)

set_option maxRecDepth 100000 in
theorem best_reduced : best.Reduced where
  no_redundant := by decide +kernel
  no_duplicate := by decide +kernel
  reachable := best_reachable

/-- **Main theorem.**  Over all `12!` variable orders, the minimum number of nonterminal nodes of a
reduced ordered binary decision diagram computing the middle bit `⌊XY / 2 ^ 5⌋ mod 2` of the product
of two 6-bit numbers is 134. -/
theorem minimum_reduced_obdd_middleBit :
    IsLeast {m : ℕ | ∃ (ord : Var ≃ Fin 12) (B : OBDD ord m), B.Reduced ∧ B.Computes middleBit}
      134 :=
  ⟨⟨bestOrder, best, best_reduced, best_computes⟩, fun _ ⟨_, B, _, hB⟩ => lower_bound B hB⟩

/-- The same minimum over all ordered diagrams, reduced or not. -/
theorem minimum_obdd_middleBit :
    IsLeast {m : ℕ | ∃ (ord : Var ≃ Fin 12) (B : OBDD ord m), B.Computes middleBit} 134 :=
  ⟨⟨bestOrder, best, best_computes⟩, fun _ ⟨_, B, hB⟩ => lower_bound B hB⟩

end MiddleBitOBDD

#print axioms MiddleBitOBDD.minimum_reduced_obdd_middleBit
#print axioms MiddleBitOBDD.minimum_obdd_middleBit
