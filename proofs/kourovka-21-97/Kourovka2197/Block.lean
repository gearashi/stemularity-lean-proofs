module

public import Kourovka2197.Prod

@[expose] public section

/-!
# Kourovka 21.97, part 3: the block group and its first properties

For a field `F`, an additive map `π : F → Z` and a subgroup `C` of `Fˣ`, `Blk π C` is the set of
`(x, y, z, k)` with `x y : F`, `z : Z`, `k : C` and product
`(x, y, z, k) (x', y', z', k') = (x + k x', y + k⁻¹ y', z + z' + π (x k⁻¹ y'), k k')`.
-/

namespace Kourovka2197

@[ext] structure Blk {F Z : Type} [Field F] [AddCommGroup Z] (π : F →+ Z) (C : Subgroup Fˣ) where
  x : F
  y : F
  z : Z
  k : C

namespace Blk

variable {F Z : Type} [Field F] [AddCommGroup Z] {π : F →+ Z} {C : Subgroup Fˣ}

/-- the last coordinate as an element of `F` -/
def u (g : Blk π C) : F := ((g.k : Fˣ) : F)

theorem u_ne_zero (g : Blk π C) : g.u ≠ 0 := Units.ne_zero _

instance : Mul (Blk π C) :=
  ⟨fun a b => ⟨a.x + a.u * b.x, a.y + a.u⁻¹ * b.y, a.z + b.z + π (a.x * (a.u⁻¹ * b.y)), a.k * b.k⟩⟩
instance : One (Blk π C) := ⟨⟨0, 0, 0, 1⟩⟩
instance : Inv (Blk π C) :=
  ⟨fun a => ⟨-(a.u⁻¹ * a.x), -(a.u * a.y), -a.z + π (a.x * a.y), a.k⁻¹⟩⟩

@[simp] theorem mul_x (a b : Blk π C) : (a * b).x = a.x + a.u * b.x := rfl
@[simp] theorem mul_y (a b : Blk π C) : (a * b).y = a.y + a.u⁻¹ * b.y := rfl
@[simp] theorem mul_z (a b : Blk π C) :
    (a * b).z = a.z + b.z + π (a.x * (a.u⁻¹ * b.y)) := rfl
@[simp] theorem mul_k (a b : Blk π C) : (a * b).k = a.k * b.k := rfl
@[simp] theorem one_x : (1 : Blk π C).x = 0 := rfl
@[simp] theorem one_y : (1 : Blk π C).y = 0 := rfl
@[simp] theorem one_z : (1 : Blk π C).z = 0 := rfl
@[simp] theorem one_k : (1 : Blk π C).k = 1 := rfl
@[simp] theorem mul_u (a b : Blk π C) : (a * b).u = a.u * b.u := by simp [u]
@[simp] theorem one_u : (1 : Blk π C).u = 1 := by simp [u]
@[simp] theorem mk_u (x y : F) (z : Z) (k : C) :
    (⟨x, y, z, k⟩ : Blk π C).u = ((k : Fˣ) : F) := rfl

theorem inv_x (a : Blk π C) : (a⁻¹).x = -(a.u⁻¹ * a.x) := rfl
theorem inv_y (a : Blk π C) : (a⁻¹).y = -(a.u * a.y) := rfl
theorem inv_z (a : Blk π C) : (a⁻¹).z = -a.z + π (a.x * a.y) := rfl
theorem inv_k (a : Blk π C) : (a⁻¹).k = a.k⁻¹ := rfl
theorem inv_u (a : Blk π C) : (a⁻¹).u = a.u⁻¹ := by simp [u, inv_k]

instance : Group (Blk π C) :=
  Group.ofLeftAxioms
    (fun a b c => by
      have ha := a.u_ne_zero
      have hb := b.u_ne_zero
      ext
      · simp only [mul_x, mul_u]; ring
      · simp only [mul_y, mul_u, mul_inv]; ring
      · simp only [mul_x, mul_y, mul_z, mul_u, mul_inv]
        have e : (a.x + a.u * b.x) * (a.u⁻¹ * b.u⁻¹ * c.y) + a.x * (a.u⁻¹ * b.y) =
            a.x * (a.u⁻¹ * (b.y + b.u⁻¹ * c.y)) + b.x * (b.u⁻¹ * c.y) := by
          field_simp
          ring
        have e' := congrArg π e
        rw [map_add, map_add] at e'
        calc a.z + b.z + π (a.x * (a.u⁻¹ * b.y)) + c.z +
              π ((a.x + a.u * b.x) * (a.u⁻¹ * b.u⁻¹ * c.y))
            = a.z + b.z + c.z + (π ((a.x + a.u * b.x) * (a.u⁻¹ * b.u⁻¹ * c.y)) +
              π (a.x * (a.u⁻¹ * b.y))) := by abel
          _ = _ := by rw [e']; abel
      · simp [mul_assoc])
    (fun a => by ext <;> simp)
    (fun a => by
      have ha := a.u_ne_zero
      ext
      · rw [mul_x, inv_x, inv_u]; simp
      · rw [mul_y, inv_y, inv_u]; simp
      · rw [mul_z, inv_z, inv_x, inv_u]
        have : -(a.u⁻¹ * a.x) * (a.u⁻¹⁻¹ * a.y) = -(a.x * a.y) := by
          field_simp
        rw [this, map_neg]; simp
      · simp [inv_k])

/-- `Blk π C` as a set of quadruples. -/
def equivProd : Blk π C ≃ F × F × Z × C where
  toFun g := (g.x, g.y, g.z, g.k)
  invFun q := ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_eq :
    Nat.card (Blk π C) = Nat.card F * (Nat.card F * (Nat.card Z * Nat.card C)) := by
  rw [Nat.card_congr equivProd, Nat.card_prod, Nat.card_prod, Nat.card_prod]

instance [Finite F] [Finite Z] : Finite (Blk π C) := Finite.of_equiv _ equivProd.symm

/-- the element `(x, 0, 0, 1)` -/
def X (π : F →+ Z) (C : Subgroup Fˣ) (x : F) : Blk π C := ⟨x, 0, 0, 1⟩
/-- the element `(0, y, 0, 1)` -/
def Y (π : F →+ Z) (C : Subgroup Fˣ) (y : F) : Blk π C := ⟨0, y, 0, 1⟩
/-- the element `(0, 0, z, 1)` -/
def W (π : F →+ Z) (C : Subgroup Fˣ) (z : Z) : Blk π C := ⟨0, 0, z, 1⟩
/-- the element `(0, 0, 0, k)` -/
def T (π : F →+ Z) (C : Subgroup Fˣ) (k : C) : Blk π C := ⟨0, 0, 0, k⟩

section
variable (x x' y y' : F) (z z' : Z) (k k' : C)
@[simp] theorem X_x : (X π C x).x = x := rfl
@[simp] theorem X_y : (X π C x).y = 0 := rfl
@[simp] theorem X_z : (X π C x).z = 0 := rfl
@[simp] theorem X_k : (X π C x).k = 1 := rfl
@[simp] theorem X_u : (X π C x).u = 1 := by simp [u]
@[simp] theorem Y_x : (Y π C y).x = 0 := rfl
@[simp] theorem Y_y : (Y π C y).y = y := rfl
@[simp] theorem Y_z : (Y π C y).z = 0 := rfl
@[simp] theorem Y_k : (Y π C y).k = 1 := rfl
@[simp] theorem Y_u : (Y π C y).u = 1 := by simp [u]
@[simp] theorem W_x : (W π C z).x = 0 := rfl
@[simp] theorem W_y : (W π C z).y = 0 := rfl
@[simp] theorem W_z : (W π C z).z = z := rfl
@[simp] theorem W_k : (W π C z).k = 1 := rfl
@[simp] theorem W_u : (W π C z).u = 1 := by simp [u]
@[simp] theorem T_x : (T π C k).x = 0 := rfl
@[simp] theorem T_y : (T π C k).y = 0 := rfl
@[simp] theorem T_z : (T π C k).z = 0 := rfl
@[simp] theorem T_k : (T π C k).k = k := rfl
@[simp] theorem T_u : (T π C k).u = ((k : Fˣ) : F) := rfl

theorem X_mul : X π C x * X π C x' = X π C (x + x') := by ext <;> simp
theorem Y_mul : Y π C y * Y π C y' = Y π C (y + y') := by ext <;> simp
theorem W_mul : W π C z * W π C z' = W π C (z + z') := by ext <;> simp
theorem T_mul : T π C k * T π C k' = T π C (k * k') := by ext <;> simp
theorem X_zero : X π C 0 = 1 := rfl
theorem Y_zero : Y π C 0 = 1 := rfl
theorem W_zero : W π C 0 = 1 := rfl
theorem T_one : T π C 1 = 1 := rfl

theorem T_X : T π C k * X π C x = X π C (((k : Fˣ) : F) * x) * T π C k := by ext <;> simp
theorem T_Y : T π C k * Y π C y = Y π C (((k : Fˣ) : F)⁻¹ * y) * T π C k := by ext <;> simp
theorem X_Y : X π C x * Y π C y = W π C (π (x * y)) * (Y π C y * X π C x) := by ext <;> simp

/-- Every element is a product of the four kinds. -/
theorem decomp (g : Blk π C) : g = Y π C g.y * (X π C g.x * (W π C g.z * T π C g.k)) := by
  ext <;> simp
end

theorem T_pow (k : C) (n : ℕ) : T π C k ^ n = T π C (k ^ n) := by
  induction n with
  | zero => simp [T_one]
  | succ n ih => rw [pow_succ, ih, T_mul, pow_succ]

theorem W_pow (z : Z) (n : ℕ) : W π C z ^ n = W π C (n • z) := by
  induction n with
  | zero => simp [W_zero]
  | succ n ih => rw [pow_succ, ih, W_mul, succ_nsmul]

theorem pow_k (g : Blk π C) (n : ℕ) : (g ^ n).k = g.k ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_k, ih, pow_succ]

theorem pow_xy (g : Blk π C) (hg : g.k = 1) (n : ℕ) :
    (g ^ n).x = n * g.x ∧ (g ^ n).y = n * g.y := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (g ^ n).u = 1 := by simp [u, pow_k, hg]
    rw [pow_succ, mul_x, mul_y, ih.1, ih.2, h1]
    push_cast
    constructor <;> ring

/-! ### The automorphisms -/

/-- The diagonal automorphism `(x, y, z, k) ↦ (α x, β α⁻¹ y, ζ z, k)` where `ζ (π t) = π (β t)`. -/
def diagAut (α β : Fˣ) (ζ : Z ≃+ Z) (h : ∀ t, ζ (π t) = π (β * t)) : MulAut (Blk π C) where
  toFun g := ⟨α * g.x, β * ((α : F)⁻¹ * g.y), ζ g.z, g.k⟩
  invFun g := ⟨(α : F)⁻¹ * g.x, α * ((β : F)⁻¹ * g.y), ζ.symm g.z, g.k⟩
  left_inv g := by
    have ha := α.ne_zero
    have hb := β.ne_zero
    ext <;> simp
  right_inv g := by
    have ha := α.ne_zero
    have hb := β.ne_zero
    ext <;> simp
  map_mul' g g' := by
    have ha := α.ne_zero
    have hb := β.ne_zero
    ext
    · simp only [mul_x, mk_u, u]; ring
    · simp only [mul_y, mk_u, u]; ring
    · simp only [mul_z, mk_u, map_add, h]
      congr 2
      change _ = α * g.x * (g.u⁻¹ * (β * ((α : F)⁻¹ * g'.y)))
      field_simp
    · rfl

/-- The swap `(x, y, z, k) ↦ (y, x, π (x y) - z, k⁻¹)`. -/
def swap (π : F →+ Z) (C : Subgroup Fˣ) : MulAut (Blk π C) where
  toFun g := ⟨g.y, g.x, π (g.x * g.y) - g.z, g.k⁻¹⟩
  invFun g := ⟨g.y, g.x, π (g.x * g.y) - g.z, g.k⁻¹⟩
  left_inv g := by ext <;> simp [mul_comm]
  right_inv g := by ext <;> simp [mul_comm]
  map_mul' g g' := by
    have hg := g.u_ne_zero
    have hu : ((((g.k)⁻¹ : C) : Fˣ) : F) = g.u⁻¹ := by simp [u]
    ext
    · simp only [mul_x, mul_y, mk_u, hu]
    · simp only [mul_x, mul_y, mk_u, hu, inv_inv]
    · simp only [mul_x, mul_y, mul_z, mk_u, hu, inv_inv]
      have e : (g.x + g.u * g'.x) * (g.y + g.u⁻¹ * g'.y) =
          g.x * g.y + g'.x * g'.y + g.y * (g.u * g'.x) + g.x * (g.u⁻¹ * g'.y) := by
        field_simp
        ring
      rw [e, map_add, map_add, map_add]
      abel
    · simp [mul_comm]

@[simp] theorem swap_X (x : F) : swap π C (X π C x) = Y π C x := by
  ext <;> simp [swap]
@[simp] theorem swap_Y (x : F) : swap π C (Y π C x) = X π C x := by
  ext <;> simp [swap]
@[simp] theorem swap_T (k : C) : swap π C (T π C k) = T π C k⁻¹ := by
  ext <;> simp [swap]
theorem swap_swap (g : Blk π C) : swap π C (swap π C g) = g := (swap π C).left_inv g

end Blk

end Kourovka2197
