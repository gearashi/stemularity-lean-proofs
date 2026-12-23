module

public import FiveDist.Defs

@[expose] public section
/- The kernel re-checks the number table of `Defs.lean`. No Mathlib here. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace FiveDist

theorem force_eq (x : Nat) (k : Nat → Bool) : force x k = k x := by cases x <;> rfl

/-- `f 0`, ..., `f (b - 1)` are all `true`. -/
noncomputable def allBelow (f : Nat → Bool) (b : Nat) : Bool :=
  @Nat.rec (fun _ => Bool) true (fun j ih => and (f j) ih) b

theorem allBelow_spec (f : Nat → Bool) : ∀ b, allBelow f b = true → ∀ j, j < b → f j = true := by
  intro b
  induction b with
  | zero => intro _ j hj; omega
  | succ b ih =>
    intro h j hj
    have h' : (f b && allBelow f b) = true := h
    have h2 := (Bool.and_eq_true _ _).mp h'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
    · exact ih h2.2 j hlt
    · exact h2.1

/-- One digit of the table is right. -/
def digitOK (s m j : Nat) : Bool :=
  cond (valid j) (cond (Nat.beq (nsq j) s) (bt m j) (not (bt m j))) true

theorem table_ok : allBelow (fun s => force (vm s) fun m => allBelow (digitOK s m) 801) 163 = true := by
  decide +kernel

/-- The table: digit `j` of `vm s` says whether `j` is a valid index of squared length `s`. -/
theorem vm_table (s : Nat) (hs : s < 163) (j : Nat) (hj : j < 801) (hv : valid j = true) :
    bt (vm s) j = Nat.beq (nsq j) s := by
  have h := allBelow_spec _ _ table_ok s hs
  simp only [force_eq] at h
  have h1 := allBelow_spec _ _ h j hj
  unfold digitOK at h1
  rw [hv] at h1
  cases h2 : Nat.beq (nsq j) s <;> rw [h2] at h1 <;> simpa using h1

theorem valid_lt {j : Nat} (h : valid j = true) : j < 801 := by
  simp only [valid, Bool.and_eq_true, Nat.ble_eq] at h
  omega

theorem nsq_ok : allBelow (fun j => cond (valid j) (Nat.ble (nsq j) 162) true) 801 = true := by
  decide +kernel

theorem nsq_lt_table (j : Nat) (hj : j < 801) (hv : valid j = true) : nsq j < 163 := by
  have h := allBelow_spec _ _ nsq_ok j hj
  simp only [hv, Bool.cond_true, Nat.ble_eq] at h
  omega

end FiveDist
