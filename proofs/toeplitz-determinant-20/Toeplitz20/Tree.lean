module

public import Toeplitz20.Pack

@[expose] public section

/-!
# The trees compute products in an exterior algebra

`Rep B es x v` says that in lane `m` the tree `x` stands for the element `v m` of a ring `A`, where the
levels of the tree belong to the elements `es` of `A`, and that all packed numbers in `x` are at most `B`.
-/

namespace Toeplitz20

variable {A : Type*} [Ring A]

/-- See the header of this file. -/
inductive Rep : ℕ → List A → T → (ℕ → A) → Prop
  | z (B : ℕ) (es : List A) : Rep B es T.z (fun _ => 0)
  | l (B : ℕ) (f g : ℕ → ℕ) (hf : ∀ m, f m ≤ B) (hg : ∀ m, g m ≤ B) :
      Rep B [] (T.l (pk kk f) (pk kk g)) (fun m => (((f m : ℤ) - g m : ℤ) : A))
  | b (B : ℕ) (e : A) (es : List A) (x y : T) (vx vy : ℕ → A) (hx : Rep B es x vx) (hy : Rep B es y vy) :
      Rep B (e :: es) (T.b x y) (fun m => vx m + e * vy m)

theorem Rep.mono {B B' : ℕ} (h : B ≤ B') {es : List A} {x : T} {v : ℕ → A} (hx : Rep B es x v) :
    Rep B' es x v := by
  induction hx with
  | z es => exact Rep.z _ _
  | l f g hf hg => exact Rep.l _ f g (fun m => (hf m).trans h) (fun m => (hg m).trans h)
  | b e es x y vx vy _ _ ihx ihy => exact Rep.b _ e es x y vx vy ihx ihy

theorem Rep.congr {B : ℕ} {es : List A} {x : T} {v v' : ℕ → A} (hx : Rep B es x v) (h : ∀ m, v m = v' m) :
    Rep B es x v' := by
  have : v = v' := funext h
  rwa [← this]

/-- `1` for `true` and `-1` for `false`. -/
def sg (s : Bool) : ℤ := if s then 1 else -1

/-- `1` for `true` and `0` for `false`. -/
def bi (s : Bool) : ℤ := if s then 1 else 0

theorem sg_not (s : Bool) : sg (!s) = -sg s := by cases s <;> simp [sg]

/-- One leaf of `comb`: the packed positive and negative parts of `(± βb ± βh) * (f - g)`. -/
noncomputable def leafP (sb sh : Bool) (βb βh : ℕ → Bool) (f g : ℕ → ℕ) (m : ℕ) : ℕ :=
  (if βb m then sel sb (f m) (g m) else 0) + (if βh m then sel sh (f m) (g m) else 0)

theorem sel_pk (s : Bool) (f g : ℕ → ℕ) : sel s (pk kk f) (pk kk g) = pk kk (fun m => sel s (f m) (g m)) := by
  cases s <;> rfl

theorem sel_le {s : Bool} {a b B : ℕ} (ha : a ≤ B) (hb : b ≤ B) : sel s a b ≤ B := by
  cases s
  · exact hb
  · exact ha

theorem leaf_eq {B : ℕ} (hB : B < 2 ^ w) {kb kh : ℕ} {βb βh : ℕ → Bool} (hb : IsMask kb βb)
    (hh : IsMask kh βh) (sb sh : Bool) {f g : ℕ → ℕ} (hf : ∀ m, f m ≤ B) (hg : ∀ m, g m ≤ B) :
    Nat.add (Nat.land (sel sb (pk kk f) (pk kk g)) kb) (Nat.land (sel sh (pk kk f) (pk kk g)) kh) =
      pk kk (leafP sb sh βb βh f g) := by
  show (sel sb (pk kk f) (pk kk g) &&& kb) + (sel sh (pk kk f) (pk kk g) &&& kh) = _
  rw [sel_pk, sel_pk, pk_mask hb (fun m => (sel_le (hf m) (hg m)).trans_lt hB),
    pk_mask hh (fun m => (sel_le (hf m) (hg m)).trans_lt hB), pk_add]
  rfl

theorem leafP_le {B : ℕ} (sb sh : Bool) (βb βh : ℕ → Bool) {f g : ℕ → ℕ} (hf : ∀ m, f m ≤ B)
    (hg : ∀ m, g m ≤ B) (m : ℕ) : leafP sb sh βb βh f g m ≤ 2 * B := by
  have h1 : sel sb (f m) (g m) ≤ B := sel_le (hf m) (hg m)
  have h2 : sel sh (f m) (g m) ≤ B := sel_le (hf m) (hg m)
  unfold leafP
  split_ifs <;> omega

theorem leafP_sub (sb sh : Bool) (βb βh : ℕ → Bool) (f g : ℕ → ℕ) (m : ℕ) :
    ((leafP sb sh βb βh f g m : ℤ) - leafP sb sh βb βh g f m) =
      (sg sb * bi (βb m) + sg sh * bi (βh m)) * ((f m : ℤ) - g m) := by
  unfold leafP
  cases sb <;> cases sh <;> cases βb m <;> cases βh m <;> simp [sel, sg, bi] <;> ring

theorem comb_spec {B : ℕ} (hB : B < 2 ^ w) {kb kh : ℕ} {βb βh : ℕ → Bool} (hb : IsMask kb βb)
    (hh : IsMask kh βh) (sb sh : Bool) {es : List A} {x : T} {vx : ℕ → A} (hx : Rep B es x vx) :
    ∀ {B' : ℕ} {a : T} {va : ℕ → A}, Rep B' es a va → Rep (B' + 2 * B) es (comb kb kh sb sh x a)
      (fun m => va m + (sg sb * bi (βb m) + sg sh * bi (βh m)) • vx m) := by
  induction hx with
  | z es =>
    intro B' a va ha
    exact (ha.mono (Nat.le_add_right _ _)).congr (fun m => by simp)
  | l f g hf hg =>
    intro B' a va ha
    cases ha with
    | z =>
      show Rep _ _ (T.l _ _) _
      rw [leaf_eq hB hb hh sb sh hf hg, leaf_eq hB hb hh sb sh hg hf]
      refine (Rep.l _ _ _ (fun m => ?_) (fun m => ?_)).congr (fun m => ?_)
      · exact (leafP_le sb sh βb βh hf hg m).trans (Nat.le_add_left _ _)
      · exact (leafP_le sb sh βb βh hg hf m).trans (Nat.le_add_left _ _)
      · rw [leafP_sub, Int.cast_mul, zero_add, zsmul_eq_mul]
    | l f' g' hf' hg' =>
      show Rep _ _ (T.l (Nat.add _ _) (Nat.add _ _)) _
      rw [leaf_eq hB hb hh sb sh hf hg, leaf_eq hB hb hh sb sh hg hf]
      show Rep _ _ (T.l (_ + _) (_ + _)) _
      rw [pk_add, pk_add]
      refine (Rep.l _ _ _ (fun m => ?_) (fun m => ?_)).congr (fun m => ?_)
      · exact Nat.add_le_add (hf' m) (leafP_le sb sh βb βh hf hg m)
      · exact Nat.add_le_add (hg' m) (leafP_le sb sh βb βh hg hf m)
      · have := leafP_sub sb sh βb βh f g m
        rw [zsmul_eq_mul, ← Int.cast_mul, ← Int.cast_add, ← this]
        congr 1
        push_cast
        ring
  | b e es x y vx vy _ _ ihx ihy =>
    intro B' a va ha
    cases ha with
    | z =>
      refine (Rep.b _ e es _ _ _ _ (ihx (Rep.z B' es)) (ihy (Rep.z B' es))).congr (fun m => ?_)
      simp only [zero_add, smul_add, mul_smul_comm]
    | b _ _ x' y' vx' vy' hx' hy' =>
      refine (Rep.b _ e es _ _ _ _ (ihx hx') (ihy hy')).congr (fun m => ?_)
      simp only [smul_add, mul_smul_comm, mul_add]
      abel

/-- The row `r` stands for the vectors `vb m = ∑ βb_j(m) e_j` and `vh m = ∑ βh_j(m) e_j`. -/
inductive RowRep : List A → Row → (ℕ → A) → (ℕ → A) → Prop
  | nil : RowRep [] Row.nil (fun _ => 0) (fun _ => 0)
  | cons (e : A) (es : List A) (kb kh : ℕ) (r : Row) (βb βh : ℕ → Bool) (vb vh : ℕ → A)
      (hb : IsMask kb βb) (hh : IsMask kh βh) (hr : RowRep es r vb vh) :
      RowRep (e :: es) (Row.cons kb kh r) (fun m => bi (βb m) • e + vb m) (fun m => bi (βh m) • e + vh m)

/-- The elements square to zero and anticommute. -/
def AC : List A → Prop
  | [] => True
  | e :: es => e * e = 0 ∧ (∀ e' ∈ es, e' * e = -(e * e')) ∧ AC es

theorem RowRep.anti {es : List A} {r : Row} {vb vh : ℕ → A} (h : RowRep es r vb vh) (e : A)
    (he : ∀ e' ∈ es, e' * e = -(e * e')) (m : ℕ) : vb m * e = -(e * vb m) ∧ vh m * e = -(e * vh m) := by
  induction h with
  | nil => simp
  | cons e' es kb kh r βb βh vb vh _ _ _ ih =>
    have h1 := he e' (by simp)
    have h2 := ih (fun e'' h => he e'' (by simp [h]))
    constructor
    · simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h1, h2.1, smul_neg]; abel
    · simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h1, h2.2, smul_neg]; abel

theorem mul_spec {B : ℕ} (hB : B < 2 ^ w) {es : List A} {r : Row} {vb vh : ℕ → A} (hr : RowRep es r vb vh) :
    AC es → ∀ (sb sh : Bool) {x : T} {vx : ℕ → A}, Rep B es x vx →
      Rep (2 * es.length * B) es (mul r sb sh x) (fun m => (sg sb • vb m + sg sh • vh m) * vx m) := by
  induction hr with
  | nil =>
    intro _ sb sh x vx _
    exact (Rep.z _ _).congr (fun m => by simp)
  | cons e es kb kh r βb βh vb vh hb hh hr ih =>
    intro hac sb sh x vx hx
    obtain ⟨hee, han, hac'⟩ := hac
    cases hx with
    | z => exact (Rep.z _ _).congr (fun m => by simp)
    | b _ _ x y vx vy hx hy =>
      have h1 := ih hac' sb sh hx
      have h2 := comb_spec hB hb hh sb sh hx (ih hac' (!sb) (!sh) hy)
      have hlen : 2 * es.length * B + 2 * B = 2 * (e :: es).length * B := by
        simp only [List.length_cons]; ring
      rw [hlen] at h2
      refine (Rep.b _ e es _ _ _ _ (h1.mono (by rw [← hlen]; exact Nat.le_add_right _ _)) h2).congr
        (fun m => ?_)
      obtain ⟨a1, a2⟩ := hr.anti e han m
      have a3 : ∀ u : A, vb m * (e * u) = -(e * (vb m * u)) := fun u => by
        rw [← mul_assoc, a1, neg_mul, mul_assoc]
      have a4 : ∀ u : A, vh m * (e * u) = -(e * (vh m * u)) := fun u => by
        rw [← mul_assoc, a2, neg_mul, mul_assoc]
      have a5 : ∀ u : A, e * (e * u) = 0 := fun u => by rw [← mul_assoc, hee, zero_mul]
      simp only [sg_not, add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, a3, a4, a5, neg_smul,
        smul_neg, smul_zero, add_smul, mul_smul, neg_mul, mul_neg]
      abel

theorem isZ_spec {B : ℕ} {es : List A} {x : T} {v : ℕ → A} (hx : Rep B es x v) (h : isZ x = true) (m : ℕ) :
    v m = 0 := by
  induction hx with
  | z => rfl
  | l => exact absurd h (by simp [isZ])
  | b e es x y vx vy _ _ ihx ihy =>
    change Bool.rec (motive := fun _ => Bool) false (isZ y) (isZ x) = true at h
    cases hx : isZ x
    · rw [hx] at h; exact absurd h (by simp)
    · rw [hx] at h
      show vx m + e * vy m = 0
      rw [ihx hx, ihy h]; simp

theorem ok_spec {B : ℕ} {es : List A} {x : T} {v : ℕ → A} (hx : Rep B es x v) (h : ok x = true) :
    ∃ f g : ℕ → ℕ, (∀ m, f m ≤ B) ∧ (∀ m, g m ≤ B) ∧ topP x = pk kk f ∧ topN x = pk kk g ∧
      ∀ m, v m = es.prod * (((f m : ℤ) - g m : ℤ) : A) := by
  induction hx with
  | z =>
    exact ⟨fun _ => 0, fun _ => 0, by simp, by simp, (pk_zero kk).symm, (pk_zero kk).symm, by simp⟩
  | l f g hf hg => exact ⟨f, g, hf, hg, rfl, rfl, by simp⟩
  | b e es x y vx vy hx _ _ ihy =>
    change Bool.rec (motive := fun _ => Bool) false (ok y) (isZ x) = true at h
    cases hz : isZ x
    · rw [hz] at h; exact absurd h (by simp)
    · rw [hz] at h
      obtain ⟨f, g, hf, hg, h1, h2, h3⟩ := ihy h
      refine ⟨f, g, hf, hg, h1, h2, fun m => ?_⟩
      show vx m + e * vy m = _
      rw [isZ_spec hx hz m, h3 m, List.prod_cons, zero_add, mul_assoc]

theorem start_spec (es : List A) : Rep 1 es (start kk es.length) (fun _ => 1) := by
  induction es with
  | nil =>
    show Rep 1 [] (T.l (ones kk) 0) _
    rw [ones_eq, ← pk_zero kk]
    exact (Rep.l 1 (fun _ => 1) (fun _ => 0) (by simp) (by simp)).congr (fun m => by simp)
  | cons e es ih =>
    exact (Rep.b 1 e es _ _ _ _ ih (Rep.z 1 es)).congr (fun m => by simp)

end Toeplitz20
