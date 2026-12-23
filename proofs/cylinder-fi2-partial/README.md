# cylinder-fi2-partial

**Problem.** [AimPL, Representation stability, 2.2](http://aimpl.org/repnstability/2/)

**In short.** H₁ of configuration spaces of the cylinder as an FI₂-module

**What is proved.** Only the algebra: the extension of the two modules does not split.

**This is a partial result.** It does not settle the whole problem.

**Earlier and related work.** J. Ellenberg asked the question; the topological part is not in Lean.

## Main theorem

`Cyl17.not_split` in [`Cyl17.lean`](Cyl17.lean)

```lean
theorem not_split [Nontrivial k] : IsEmpty (seq k).Splitting
```

## Definitions used in the statement

From [`Cyl17.lean`](Cyl17.lean), line 262:

```lean
/-- `0 → M̃((2)) → V → M̃(1) → 0` -/
def seq : ShortComplex (FI2 ⥤ ModuleCat k) :=
  ShortComplex.mk (incl k) (proj k) (NatTrans.ext (funext fun _ => rfl))
```

From [`Cyl17.lean`](Cyl17.lean), line 34:

```lean
/-- finite sets, as objects of FI₂ -/
structure FI2 where
  T : Type
  [fin : Finite T]
```

From [`Cyl17.lean`](Cyl17.lean), line 238:

```lean
/-- pairs include into `V` as the classes with no winding around the core -/
def incl : forget ⋙ M2 k ⟶ V k where
  app T := ModuleCat.ofHom (X := Pairs k T.T) (Y := (T.T → k) × Pairs k T.T)
    (LinearMap.inr k (T.T → k) (Pairs k T.T))
  naturality S T g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun l => ?_)
    refine vext ?_ ?_
    · funext t
      change (0 : k) = wv k 0 (g.1 t)
      rcases g.1 t with a | a <;> rfl
    · funext t u
      change l1 k l.1 ((g.1 t).elim some fun _ => none) ((g.1 u).elim some fun _ => none) =
        lv k 0 l.1 (g.1 t) (g.1 u)
      rcases g.1 t with a | a <;> rcases g.1 u with b | b <;> first | rfl | (cases b <;> rfl) | (cases a <;> rfl)
```

From [`Cyl17.lean`](Cyl17.lean), line 253:

```lean
/-- the winding numbers around the core -/
def proj : V k ⟶ forget ⋙ M1 k where
  app T := ModuleCat.ofHom (X := (T.T → k) × Pairs k T.T) (Y := T.T → k)
    (LinearMap.fst k (T.T → k) (Pairs k T.T))
  naturality S T g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun t => ?_)
    change wv k x.1 (g.1 t) = w1 k x.1 ((g.1 t).elim some fun _ => none)
    rcases g.1 t with a | a <;> rfl
```

From [`Cyl17.lean`](Cyl17.lean), line 86:

```lean
/-- forget the colours: the functor FI₂ ⥤ FI -/
def forget : FI2 ⥤ FI where
  obj S := @FI.mk S.T S.fin
  map {S T} g := ⟨fun t => (g.1 t).elim some (fun _ => none), fun s => by
    obtain ⟨t, ht, ht'⟩ := g.2 s
    refine ⟨t, by simp [ht], fun v hv => ht' v ?_⟩
    rcases h : g.1 v with a | b
    · simp only [h, Sum.elim_inl, Option.some.injEq] at hv; exact h.trans (congrArg Sum.inl hv)
    · simp [h] at hv⟩
  map_id S := rfl
  map_comp {S T U} f g := by
    apply Subtype.ext; funext u
    change Sum.elim some (fun _ => none) (Sum.elim f.1 Sum.inr (g.1 u)) =
      ((g.1 u).elim some (fun _ => none)).bind (fun t => (f.1 t).elim some (fun _ => none))
    rcases g.1 u with a | b <;> rfl
```

From [`Cyl17.lean`](Cyl17.lean), line 154:

```lean
/-- the FI-module M((2)): free on unordered pairs, in coordinates -/
def M2 : FI ⥤ ModuleCat k where
  obj T := ModuleCat.of k (Pairs k T.T)
  map g := ModuleCat.ofHom
    { toFun := fun l => ⟨fun t u => l1 k l.1 (g.1 t) (g.1 u),
        fun _ _ => l1_symm l _ _, fun _ => l1_diag l _⟩
      map_add' := fun a b => by
        apply Subtype.ext; funext t u
        change l1 k (a.1 + b.1) _ _ = l1 k a.1 _ _ + l1 k b.1 _ _
        cases g.1 t <;> cases g.1 u <;> simp [l1]
      map_smul' := fun c a => by
        apply Subtype.ext; funext t u
        change l1 k (c • a.1) _ _ = c * l1 k a.1 _ _
        cases g.1 t <;> cases g.1 u <;> simp [l1] }
  map_id S := by ext l; rfl
  map_comp f g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun l => Subtype.ext ?_); funext u v
    change l1 k l.1 ((g.1 u).bind f.1) ((g.1 v).bind f.1) =
      l1 k (fun t t' => l1 k l.1 (f.1 t) (f.1 t')) (g.1 u) (g.1 v)
    rcases g.1 u with _ | a <;> rcases g.1 v with _ | b
    · rfl
    · rfl
    · simp only [Option.bind_some, Option.bind_none, l1, Option.elim_none]
      cases f.1 a <;> rfl
    · rfl
```

`V` is defined in [`Cyl17.lean`](Cyl17.lean), line 203.

From [`Cyl17.lean`](Cyl17.lean), line 120:

```lean
/-- symmetric functions with zero diagonal: free on the unordered pairs of `T` -/
def Pairs (T : Type) : Submodule k (T → T → k) where
  carrier := {l | (∀ t u, l t u = l u t) ∧ ∀ t, l t t = 0}
  add_mem' ha hb := ⟨fun t u => by simp [ha.1 t u, hb.1 t u], fun t => by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
  smul_mem' c _ ha := ⟨fun t u => by simp [ha.1 t u], fun t => by simp [ha.2]⟩
```

From [`Cyl17.lean`](Cyl17.lean), line 180:

```lean
/-- winding around the core after stabilisation: new points do not move -/
def wv {S : Type} (w : S → k) : S ⊕ Bool → k := Sum.elim w (fun _ => 0)
```

From [`Cyl17.lean`](Cyl17.lean), line 129:

```lean
/-- extension of `l` by zero to the new points -/
def l1 {S : Type} (l : S → S → k) : Option S → Option S → k :=
  fun x y => x.elim 0 (fun s => y.elim 0 (l s))
```

From [`Cyl17.lean`](Cyl17.lean), line 183:

```lean
/-- mutual winding after stabilisation: an old point `s` winds `w s` times around a new point near
the inner end, and does not wind around a new point near the outer end -/
def lv {S : Type} (w : S → k) (l : S → S → k) : S ⊕ Bool → S ⊕ Bool → k
  | .inl s, .inl s' => l s s'
  | .inl s, .inr b => if b then w s else 0
  | .inr b, .inl s => if b then w s else 0
  | .inr _, .inr _ => 0
```

From [`Cyl17.lean`](Cyl17.lean), line 141:

```lean
/-- the FI-module M(1): `k[T]`, in coordinates -/
def M1 : FI ⥤ ModuleCat k where
  obj T := ModuleCat.of k (T.T → k)
  map g := ModuleCat.ofHom
    { toFun := fun w t => w1 k w (g.1 t)
      map_add' := fun a b => by funext t; simp only [w1, Pi.add_apply]; cases g.1 t <;> simp
      map_smul' := fun c a => by funext t; simp only [w1, Pi.smul_apply]; cases g.1 t <;> simp }
  map_id S := by ext w; rfl
  map_comp f g := by
    ext w u
    change w1 k w ((g.1 u).bind f.1) = w1 k (fun t => w1 k w (f.1 t)) (g.1 u)
    cases g.1 u <;> rfl
```

From [`Cyl17.lean`](Cyl17.lean), line 127:

```lean
/-- extension of `w` by zero to the new points -/
def w1 {S : Type} (w : S → k) : Option S → k := fun x => x.elim 0 w
```

From [`Cyl17.lean`](Cyl17.lean), line 39:

```lean
/-- finite sets, as objects of FI -/
structure FI where
  T : Type
  [fin : Finite T]
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Cyl17
python3 scripts/check.py Cyl17
```
