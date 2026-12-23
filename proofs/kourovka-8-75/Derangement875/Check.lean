module

public import Derangement875.Basic
public import Derangement875.Data

@[expose] public section

/-! The checking functions, and what a successful check means. -/

namespace Derangement875

/-! ### Loops -/

def allUp (p : ℕ → Bool) (d : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun s => p s)
    (fun d ih s => force s fun s => cond (ih s) (ih (Nat.add s (Nat.pow 2 d))) false) d

theorem allUp_spec (p : ℕ → Bool) (d : ℕ) :
    ∀ s, allUp p d s = true → ∀ k, s ≤ k → k < s + 2 ^ d → p k = true := by
  induction d with
  | zero =>
    intro s h k h1 h2
    have : k = s := by simp at h2; omega
    subst this; exact h
  | succ d ih =>
    intro s h k h1 h2
    have h' : (cond (allUp p d s) (allUp p d (s + 2 ^ d)) false) = true := by
      have : allUp p (d + 1) s =
        force s fun s => cond (allUp p d s) (allUp p d (s + 2 ^ d)) false := rfl
      rw [this, force_eq] at h; exact h
    cases h3 : allUp p d s with
    | false => rw [h3] at h'; simp at h'
    | true =>
      rw [h3, Bool.cond_true] at h'
      rw [pow_succ] at h2
      by_cases h4 : k < s + 2 ^ d
      · exact ih s h3 k h1 h4
      · exact ih _ h' k (by omega) (by omega)

/-- `p k` for all `k < n`, where `n` is at most `2 ^ d` -/
def allBelow (d n : ℕ) (p : ℕ → Bool) : Bool :=
  allUp (fun k => force k fun k => cond (Nat.ble n k) true (p k)) d 0

theorem allBelow_spec {d n : ℕ} {p : ℕ → Bool} (hn : n ≤ 2 ^ d) (h : allBelow d n p = true) :
    ∀ k < n, p k = true := by
  intro k hk
  have := allUp_spec _ d 0 h k (Nat.zero_le _) (by omega)
  rw [force_eq] at this
  have h2 : Nat.ble n k = false := by
    cases h3 : Nat.ble n k with
    | false => rfl
    | true => exact absurd (Nat.le_of_ble_eq_true h3) (by omega)
  rwa [h2, Bool.cond_false] at this

theorem beq_eq {a b : ℕ} (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h

/-! ### The orbit -/

/-- number of rows of `Odata` -/
def nO : ℕ := 23343

/-- `u` is not a row of `Odata` -/
def notInO (u : ℕ) : Bool :=
  force u fun u => cond (Nat.ble u 16777215)
    (allBelow 15 nO fun k => cond (Nat.beq (row Odata k) u) false true) false

theorem notInO_spec {u : ℕ} (h : notInO u = true) : ∀ k < nO, toVec u ≠ rowV Odata k := by
  intro k hk heq
  rw [notInO, force_eq] at h
  cases h1 : Nat.ble u 16777215 with
  | false => rw [h1] at h; simp at h
  | true =>
    rw [h1, Bool.cond_true] at h
    have h2 := allBelow_spec (by norm_num [nO]) h k hk
    have h3 : u ≤ 16777215 := Nat.le_of_ble_eq_true h1
    have h4 : row Odata k = u :=
      toVec_inj (row_lt _ _) (by norm_num; omega) (by rw [toVec_row, heq])
    have h5 : Nat.beq (row Odata k) u = true := by rw [h4]; exact Nat.beq_refl u
    rw [h5] at h2; simp at h2

/-- the matrix `g` sends row `k` to row number `k` of the list `t` -/
def mapsO (g t : ℕ) : Bool :=
  force (mulK (maskOf nO) Odata g) fun X => force t fun t =>
    allBelow 15 nO fun k => force (Nat.mod (Nat.shiftRight t (Nat.mul 15 k)) 32768) fun j =>
      cond (Nat.ble nO j) false (Nat.beq (row X k) (row Odata j))

theorem mapsO_spec {g t : ℕ} (h : mapsO g t = true) :
    ∀ k < nO, ∃ j < nO, Matrix.vecMul (rowV Odata k) (toMat g) = rowV Odata j := by
  intro k hk
  simp only [mapsO, force_eq] at h
  have h2 := allBelow_spec (by norm_num [nO]) h k hk
  set j := Nat.mod (Nat.shiftRight t (Nat.mul 15 k)) 32768
  cases h3 : Nat.ble nO j with
  | true => simp only [h3, Bool.cond_true] at h2; simp at h2
  | false =>
    rw [h3, Bool.cond_false] at h2
    refine ⟨j, ?_, ?_⟩
    · by_contra h4
      rw [Nat.ble_eq_true_of_le (not_lt.1 h4)] at h3; simp at h3
    · rw [← rowV_mulK nO Odata g k hk, ← toVec_row, ← toVec_row, beq_eq h2]

/-! ### Searching the orbit -/

/-- each pair `(A, B)` gives the condition "form `A` at the row = form `B` at `v`" -/
def withForms (v : ℕ) (l : List (ℕ × ℕ)) : (List (ℕ × ℕ) → Bool) → Bool :=
  List.rec (motive := fun _ => (List (ℕ × ℕ) → Bool) → Bool) (fun f => f [])
    (fun p _ ih f => force (mulK (maskOf nO) Odata p.1) fun Y =>
      force (par (Nat.land v (row (vm v p.2) 0))) fun c => ih fun l' => f ((Y, c) :: l')) l

def tests (w k : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun p _ ih => cond (Nat.beq (par (Nat.land w (row p.1 k))) p.2) ih false) l

theorem withForms_spec (v : ℕ) (l : List (ℕ × ℕ)) : ∀ f, withForms v l f =
    f (l.map fun p => (mulK (maskOf nO) Odata p.1, par (Nat.land v (row (vm v p.2) 0)))) := by
  induction l with
  | nil => intro f; rfl
  | cons p l ih =>
    intro f
    have : withForms v (p :: l) f = force (mulK (maskOf nO) Odata p.1) fun Y =>
      force (par (Nat.land v (row (vm v p.2) 0))) fun c =>
        withForms v l fun l' => f ((Y, c) :: l') := rfl
    rw [this, force_eq, force_eq, ih]; rfl

theorem tests_of_forall (w k : ℕ) (l : List (ℕ × ℕ))
    (h : ∀ p ∈ l, par (Nat.land w (row p.1 k)) = p.2) : tests w k l = true := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have h1 : tests w k (p :: l) =
      cond (Nat.beq (par (Nat.land w (row p.1 k))) p.2) (tests w k l) false := rfl
    rw [h1, h p (by simp), Nat.beq_refl, Bool.cond_true]
    exact ih fun q hq => h q (by simp [hq])

/-- Every row of the orbit with the required linear values (`F`, `F₀`, first `nb` digits) and the
required forms `qs` is `allowed`. -/
def search (F F₀ nb : ℕ) (qs : List (ℕ × ℕ)) (v : ℕ) (allowed : ℕ → ℕ → Bool) : Bool :=
  withForms v qs fun l => force (mulK (maskOf nO) Odata F) fun L =>
    force (Nat.mod (row (vm v F₀) 0) (Nat.pow 2 nb)) fun c =>
      allBelow 15 nO fun k => force (row Odata k) fun w =>
        cond (Nat.beq (Nat.mod (row L k) (Nat.pow 2 nb)) c)
          (cond (tests w k l) (allowed k w) true) true

theorem par_eq_of {a b c d : ℕ}
    (h : dotProduct (toVec a) (toVec b) = dotProduct (toVec c) (toVec d)) :
    par (Nat.land a b) = par (Nat.land c d) := by
  rw [par_le (Nat.land a b), par_le (Nat.land c d)]
  rw [← par_spec, ← par_spec] at h
  rw [bit_inj h]

theorem search_spec {F F₀ nb : ℕ} {qs : List (ℕ × ℕ)} {v : ℕ} {allowed : ℕ → ℕ → Bool}
    (h : search F F₀ nb qs v allowed = true) (A J P P' : Mat24)
    (hJ : A * J * A.transpose = J)
    (hF : toMat F = (P' * J).transpose) (hF₀ : toMat F₀ = (P * J).transpose)
    (hP : ∀ i : Fin 24, (i : ℕ) < nb → Matrix.vecMul (P i) A = P' i)
    (hq : ∀ p ∈ qs, A * toMat p.1 * A.transpose = toMat p.2)
    {k : ℕ} (hk : k < nO) (hv : Matrix.vecMul (toVec v) A = rowV Odata k) :
    allowed k (row Odata k) = true := by
  rw [search, withForms_spec, force_eq, force_eq] at h
  have h1 := allBelow_spec (by norm_num [nO]) h k hk
  rw [force_eq] at h1
  have hlin : Nat.mod (row (mulK (maskOf nO) Odata F) k) (Nat.pow 2 nb) =
      Nat.mod (row (vm v F₀) 0) (Nat.pow 2 nb) := by
    show row (mulK (maskOf nO) Odata F) k % 2 ^ nb = row (vm v F₀) 0 % 2 ^ nb
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i < nb
    · simp only [hi, decide_true, Bool.true_and]
      by_cases hi24 : i < 24
      · apply bit_inj
        have e1 : bit ((row (mulK (maskOf nO) Odata F) k).testBit i) =
            Matrix.vecMul (rowV Odata k) (toMat F) ⟨i, hi24⟩ := by
          rw [← rowV_mulK nO Odata F k hk, ← toVec_row]; rfl
        have e2 : bit ((row (vm v F₀) 0).testBit i) =
            Matrix.vecMul (toVec v) (toMat F₀) ⟨i, hi24⟩ := by
          rw [← toVec_vm, ← rowV_zero, ← toVec_row]; rfl
        rw [e1, e2, hF, hF₀, ← hv]
        rw [Matrix.vecMul_transpose, Matrix.vecMul_transpose]
        show dotProduct ((P' * J) ⟨i, hi24⟩) (Matrix.vecMul (toVec v) A) =
          dotProduct ((P * J) ⟨i, hi24⟩) (toVec v)
        rw [Matrix.mul_apply_eq_vecMul, Matrix.mul_apply_eq_vecMul, ← hP ⟨i, hi24⟩ hi]
        rw [← Matrix.mulVec_transpose A (toVec v), Matrix.dotProduct_mulVec,
          Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← mul_assoc, hJ]
      · have hle : (2 : ℕ) ^ 24 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (row_lt _ _) hle),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (row_lt _ _) hle)]
    · simp [hi]
  rw [hlin, Nat.beq_refl, Bool.cond_true] at h1
  have htests : tests (row Odata k) k (qs.map fun p =>
      (mulK (maskOf nO) Odata p.1, par (Nat.land v (row (vm v p.2) 0)))) = true := by
    apply tests_of_forall
    intro p hp
    obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hp
    apply par_eq_of
    rw [toVec_row, toVec_row, toVec_row, rowV_zero, rowV_mulK nO Odata _ k hk, toVec_vm, ← hv,
      ← hq q hq']
    have h3 : Matrix.vecMul (toVec v) (A * toMat q.1 * A.transpose) =
        Matrix.mulVec A (Matrix.vecMul (Matrix.vecMul (toVec v) A) (toMat q.1)) := by
      rw [Matrix.vecMul_vecMul, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul]
    rw [h3, Matrix.dotProduct_mulVec]
  rw [htests, Bool.cond_true] at h1
  exact h1

/-! ### Words -/

/-- number `l` among the matrices packed in `letters` -/
def letterN (l : ℕ) : ℕ := Nat.mod (Nat.shiftRight letters (Nat.mul 576 l)) (Nat.pow 2 576)

/-- multiply `acc` by the first `n` letters of `code` (base 16, letter 0 stands for `E`) -/
def evalW (E n : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ acc => acc)
    (fun _ ih code acc => ih (Nat.shiftRight code 4)
      (mul24 acc (force (Nat.mod code 16) fun l => cond (Nat.beq l 0) E (letterN l)))) n

/-- value of a word; the last five digits are its length -/
def wordN (E w : ℕ) : ℕ := force w fun w => evalW E (Nat.mod w 32) (Nat.shiftRight w 5) oneN

theorem evalW_spec {S : Subgroup Mat24ˣ} {E : ℕ} (hE : ∃ g ∈ S, toMat E = (g : Mat24ˣ).1)
    (hl : ∀ l < 16, l ≠ 0 → ∃ g ∈ S, toMat (letterN l) = (g : Mat24ˣ).1) (n : ℕ) :
    ∀ code acc, (∃ g ∈ S, toMat acc = (g : Mat24ˣ).1) →
      ∃ g ∈ S, toMat (evalW E n code acc) = (g : Mat24ˣ).1 := by
  induction n with
  | zero => intro code acc h; exact h
  | succ n ih =>
    intro code acc h
    have h1 : evalW E (n + 1) code acc = evalW E n (Nat.shiftRight code 4)
      (mul24 acc (force (Nat.mod code 16) fun l => cond (Nat.beq l 0) E (letterN l))) := rfl
    rw [h1, force_eq]
    apply ih
    obtain ⟨a, ha, ha'⟩ := h
    have h2 : ∃ g ∈ S, toMat (cond (Nat.beq (Nat.mod code 16) 0) E (letterN (Nat.mod code 16))) =
        (g : Mat24ˣ).1 := by
      cases h3 : Nat.beq (Nat.mod code 16) 0 with
      | true => exact hE
      | false =>
        apply hl _ (Nat.mod_lt _ (by norm_num))
        intro h4
        have h4 : Nat.mod code 16 = 0 := h4
        rw [h4] at h3; exact absurd h3 (by decide)
    obtain ⟨b, hb, hb'⟩ := h2
    exact ⟨a * b, S.mul_mem ha hb, by rw [toMat_mul24, ha', hb']; rfl⟩

/-! ### Products over a list of generators -/

/-- run through all products `acc * g₁ ^ e₁ * g₂ ^ e₂ * ...` with exponents 0 and 1 -/
def walk (f : ℕ → ℕ → Bool) (gs : List ℕ) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun acc e => f acc e)
    (fun g _ ih acc e => cond (ih acc (Nat.mul 2 e))
      (force (mul24 acc g) fun a => ih a (Nat.succ (Nat.mul 2 e))) false) gs

def prodSel {G : Type} [Monoid G] : List G → List Bool → G
  | [], _ => 1
  | _ :: _, [] => 1
  | g :: gs, b :: bs => (if b then g else 1) * prodSel gs bs

def index : ℕ → List Bool → ℕ
  | e, [] => e
  | e, b :: bs => index (2 * e + if b then 1 else 0) bs

theorem index_surj (n : ℕ) : ∀ e k, e * 2 ^ n ≤ k → k < (e + 1) * 2 ^ n →
    ∃ bs : List Bool, bs.length = n ∧ index e bs = k := by
  induction n with
  | zero => intro e k h1 h2; exact ⟨[], rfl, by simp [index]; simp at h1 h2; omega⟩
  | succ n ih =>
    intro e k h1 h2
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    rw [hp] at h1 h2
    by_cases h : k < (2 * e + 1) * 2 ^ n
    · obtain ⟨bs, hbs, hk⟩ := ih (2 * e) k (by nlinarith) h
      exact ⟨false :: bs, by simp [hbs], by simpa [index] using hk⟩
    · obtain ⟨bs, hbs, hk⟩ := ih (2 * e + 1) k (by omega) (by nlinarith)
      exact ⟨true :: bs, by simp [hbs], by simpa [index] using hk⟩

theorem walk_spec (f : ℕ → ℕ → Bool) (gsN : List ℕ) (gs : List Mat24ˣ)
    (hrep : List.Forall₂ (fun n (g : Mat24ˣ) => toMat n = g.1) gsN gs) :
    ∀ (acc e : ℕ) (a : Mat24ˣ), toMat acc = a.1 → walk f gsN acc e = true →
      ∀ bs : List Bool, bs.length = gsN.length →
        ∃ acc', toMat acc' = (a * prodSel gs bs).1 ∧ f acc' (index e bs) = true := by
  induction hrep with
  | nil =>
    intro acc e a ha h bs hbs
    have : bs = [] := List.length_eq_zero_iff.1 hbs
    subst this
    exact ⟨acc, by simp [prodSel, ha], h⟩
  | @cons n g gsN gs hn hrest ih =>
    intro acc e a ha h bs hbs
    have h1 : walk f (n :: gsN) acc e = cond (walk f gsN acc (2 * e))
      (force (mul24 acc n) fun a => walk f gsN a (2 * e + 1)) false := rfl
    rw [h1, force_eq] at h
    cases h2 : walk f gsN acc (2 * e) with
    | false => rw [h2] at h; simp at h
    | true =>
      rw [h2, Bool.cond_true] at h
      match bs, hbs with
      | b :: bs, hbs =>
        have hbs' : bs.length = gsN.length := by simpa using hbs
        cases b with
        | false =>
          obtain ⟨acc', h3, h4⟩ := ih acc (2 * e) a ha h2 bs hbs'
          exact ⟨acc', by simpa [prodSel] using h3, by simpa [index] using h4⟩
        | true =>
          obtain ⟨acc', h3, h4⟩ := ih (mul24 acc n) (2 * e + 1) (a * g)
            (by rw [toMat_mul24, ha, hn]; rfl) h bs hbs'
          exact ⟨acc', by simpa [prodSel, mul_assoc] using h3, by simpa [index] using h4⟩

/-! ### The concrete checks -/

/-- `z ^ a * w ^ l` for `z = y ^ 2` and `l < 3`, numbered `3 a + l` -/
def zN : ℕ := letterN 14
def w2N : ℕ := mul24 wN wN
def qMat (i : ℕ) : ℕ :=
  match i with
  | 0 => oneN
  | 1 => wN
  | 2 => w2N
  | 3 => zN
  | 4 => mul24 zN wN
  | _ => mul24 zN w2N

/-- the three forms `v ↦ (v z w ^ l, v)` -/
def zForms : List (ℕ × ℕ) :=
  [(mul24 (qMat 3) jN, mul24 (qMat 3) jN), (mul24 (qMat 4) jN, mul24 (qMat 4) jN),
    (mul24 (qMat 5) jN, mul24 (qMat 5) jN)]

/-- the forms `v ↦ (v s ^ (m k) w ^ l, v)` and `v ↦ (v s ^ m w ^ l, v)` -/
def sForm (m l : ℕ) : ℕ := mul24 (mul24 (letterN m) (qMat l)) jN
def sForms (k : ℕ) (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  l.map fun p => (sForm (Nat.mod (Nat.mul p.1 k) 13) p.2, sForm p.1 p.2)

/-- a vector of the orbit whose image under a wrong candidate leaves the orbit -/
def leaves2 (a w : ℕ) : Bool :=
  notInO (Nat.xor (Nat.xor (row (vm a (qMat 0)) 0) (Nat.xor (row (vm a (qMat 1)) 0)
    (row (vm a (qMat 4)) 0))) (Nat.xor (row (vm w (qMat 2)) 0) (row (vm w (qMat 3)) 0)))

def allowed2 (w : ℕ) : Bool :=
  cond (Nat.beq w v2) true (cond (Nat.beq w (row (vm v2 t2N) 0)) true (leaves2 v1 w))

def isPowS (w : ℕ) : Bool :=
  allBelow 4 13 fun j => cond (Nat.beq w (row (vm v0 (letterN j)) 0)) false true

/-- `w` is `v0 s ^ j` for some `j`, or a wrong candidate -/
def allowedS (w : ℕ) : Bool :=
  cond (isPowS w) (notInO (Nat.xor w (row (vm w (mul24 (letterN 10) w2N)) 0))) true

def centWord (e : ℕ) : ℕ := Nat.mod (Nat.shiftRight genWords (Nat.mul 80 e)) (Nat.pow 2 80)

/-- `acc` is a power of `y`, or the word for `e` gives `x` -/
def genOK (acc e : ℕ) : Bool :=
  cond (Nat.beq acc oneN) true <| cond (Nat.beq acc yN) true <|
    cond (Nat.beq acc zN) true <| cond (Nat.beq acc (letterN 15)) true <|
      Nat.beq (wordN acc (centWord e)) xN

def orbOK (acc e : ℕ) : Bool :=
  cond (Nat.beq (row Odata e) (row (vm v1 acc) 0))
    (Nat.beq (row Odata (Nat.add 4096 e)) (row (vm vd acc) 0)) false

def powY (j : ℕ) : ℕ := cond (Nat.beq j 0) oneN (letterN (Nat.add 12 j))

def conjEntry (e : ℕ) : ℕ := Nat.mod (Nat.shiftRight conjWords (Nat.mul 128 e)) (Nat.pow 2 128)

/-- for `h = s ^ (e / 4) y ^ (e % 4)`: a conjugator `c` with `(x h) c = c h'` -/
def conjOK (e : ℕ) : Bool :=
  force (conjEntry e) fun d => force (wordN xN (Nat.mod d (Nat.pow 2 96))) fun c =>
    Nat.beq (mul24 (mul24 xN (mul24 (letterN (Nat.div e 4)) (powY (Nat.mod e 4)))) c)
      (mul24 c (mul24 (letterN (Nat.mod (Nat.shiftRight d 96) 16)) (powY (Nat.mod (Nat.shiftRight d 100) 4))))

end Derangement875
