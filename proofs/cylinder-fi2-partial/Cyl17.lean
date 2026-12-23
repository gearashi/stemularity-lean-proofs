module

public import Mathlib

@[expose] public section

/-!
The algebra behind
"is the first homology of the configuration spaces of a cylinder a non-split
extension of two projective FI-modules, viewed as an FI_2-module?"

A morphism `S ⟶ T` of `FI₂` is an injection `S → T` with a colouring of the complement by `Bool`
(`true` = new point near the inner end, `false` = near the outer end).  It is stored as the map
`T → S ⊕ Bool` that sends `f s` to `s` and every other point to its colour.

`V k` is `H₁(PConf_T(S¹ × I); k)` in winding-number coordinates: `w t` is the winding number of
the point `t` around the core, `l t u` the winding number of `t` and `u` around each other.
The identification of the topological homology groups with these coordinates is NOT formalised here.

Main results (k any commutative ring):
* `seq_shortExact`   `0 → M̃((2)) → V → M̃(1) → 0` is exact in FI₂-modules (M̃ = pull-back along `forget`)
* `not_split`        it has no splitting when `k` is nonzero
* `hom_eq_zero`      there is no nonzero map `M̃(1) → V` at all
* `not_pullback`     `V` is not the pull-back of any FI-module
* `split_one_end`    restricted to either single end (an FI-module) the sequence does split
* `M1_projective`, `M2_projective`   M(1) is projective; M((2)) is projective when 2 is a unit in `k`
-/

open CategoryTheory

namespace Cyl17

/-- finite sets, as objects of FI₂ -/
structure FI2 where
  T : Type
  [fin : Finite T]

/-- finite sets, as objects of FI -/
structure FI where
  T : Type
  [fin : Finite T]

instance : Category FI2 where
  Hom S T := {g : T.T → S.T ⊕ Bool // ∀ s, ∃! t, g t = Sum.inl s}
  id S := ⟨Sum.inl, fun s => ⟨s, rfl, fun _ h => Sum.inl.inj h⟩⟩
  comp {S T U} f g := ⟨fun u => Sum.elim f.1 Sum.inr (g.1 u), fun s => by
    obtain ⟨t, ht, ht'⟩ := f.2 s
    obtain ⟨u, hu, hu'⟩ := g.2 t
    refine ⟨u, by simp [hu, ht], fun v hv => ?_⟩
    rcases h : g.1 v with a | b
    · simp only [h, Sum.elim_inl] at hv
      exact hu' v (h.trans (congrArg Sum.inl (ht' a hv)))
    · simp [h] at hv⟩
  id_comp f := by
    apply Subtype.ext; funext u
    change Sum.elim Sum.inl Sum.inr (f.1 u) = f.1 u
    rcases f.1 u with a | b <;> rfl
  comp_id f := rfl
  assoc f g h := by
    apply Subtype.ext; funext u
    change Sum.elim _ Sum.inr (h.1 u) = Sum.elim f.1 Sum.inr (Sum.elim g.1 Sum.inr (h.1 u))
    rcases h.1 u with a | b <;> rfl

instance : Category FI where
  Hom S T := {g : T.T → Option S.T // ∀ s, ∃! t, g t = some s}
  id S := ⟨some, fun s => ⟨s, rfl, fun _ h => Option.some.inj h⟩⟩
  comp {S T U} f g := ⟨fun u => (g.1 u).bind f.1, fun s => by
    obtain ⟨t, ht, ht'⟩ := f.2 s
    obtain ⟨u, hu, hu'⟩ := g.2 t
    refine ⟨u, by simp [hu, ht], fun v hv => ?_⟩
    rcases h : g.1 v with _ | a
    · simp [h] at hv
    · simp only [h, Option.bind_some] at hv
      exact hu' v (h.trans (congrArg some (ht' a hv)))⟩
  id_comp f := by
    apply Subtype.ext; funext u
    change (f.1 u).bind some = f.1 u
    rcases f.1 u with _ | a <;> rfl
  comp_id f := rfl
  assoc f g h := by
    apply Subtype.ext; funext u
    change (h.1 u).bind _ = ((h.1 u).bind g.1).bind f.1
    rcases h.1 u with _ | a <;> rfl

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

/-- use only one end of the cylinder: every new point gets the colour `b` -/
def oneEnd (b : Bool) : FI ⥤ FI2 where
  obj S := @FI2.mk S.T S.fin
  map {S T} g := ⟨fun t => (g.1 t).elim (Sum.inr b) Sum.inl, fun s => by
    obtain ⟨t, ht, ht'⟩ := g.2 s
    refine ⟨t, by simp [ht], fun v hv => ht' v ?_⟩
    rcases h : g.1 v with _ | a
    · simp [h] at hv
    · simp only [h, Option.elim_some, Sum.inl.injEq] at hv; exact h.trans (congrArg some hv)⟩
  map_id S := rfl
  map_comp {S T U} f g := by
    apply Subtype.ext; funext u
    change ((g.1 u).bind f.1).elim (Sum.inr b) Sum.inl =
      Sum.elim (fun t => (f.1 t).elim (Sum.inr b) Sum.inl) Sum.inr ((g.1 u).elim (Sum.inr b) Sum.inl)
    rcases g.1 u with _ | a <;> rfl

variable (k : Type) [CommRing k]

/-- symmetric functions with zero diagonal: free on the unordered pairs of `T` -/
def Pairs (T : Type) : Submodule k (T → T → k) where
  carrier := {l | (∀ t u, l t u = l u t) ∧ ∀ t, l t t = 0}
  add_mem' ha hb := ⟨fun t u => by simp [ha.1 t u, hb.1 t u], fun t => by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
  smul_mem' c _ ha := ⟨fun t u => by simp [ha.1 t u], fun t => by simp [ha.2]⟩

/-- extension of `w` by zero to the new points -/
def w1 {S : Type} (w : S → k) : Option S → k := fun x => x.elim 0 w
/-- extension of `l` by zero to the new points -/
def l1 {S : Type} (l : S → S → k) : Option S → Option S → k :=
  fun x y => x.elim 0 (fun s => y.elim 0 (l s))

variable {k} in
theorem l1_symm {S : Type} (l : Pairs k S) (x y : Option S) : l1 k l.1 x y = l1 k l.1 y x := by
  cases x <;> cases y <;> first | rfl | exact l.2.1 _ _

variable {k} in
theorem l1_diag {S : Type} (l : Pairs k S) (x : Option S) : l1 k l.1 x x = 0 := by
  cases x <;> simp [l1, l.2.2]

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

/-- winding around the core after stabilisation: new points do not move -/
def wv {S : Type} (w : S → k) : S ⊕ Bool → k := Sum.elim w (fun _ => 0)
/-- mutual winding after stabilisation: an old point `s` winds `w s` times around a new point near
the inner end, and does not wind around a new point near the outer end -/
def lv {S : Type} (w : S → k) (l : S → S → k) : S ⊕ Bool → S ⊕ Bool → k
  | .inl s, .inl s' => l s s'
  | .inl s, .inr b => if b then w s else 0
  | .inr b, .inl s => if b then w s else 0
  | .inr _, .inr _ => 0

variable {k} in
theorem lv_symm {S : Type} (w : S → k) (l : Pairs k S) (x y : S ⊕ Bool) :
    lv k w l.1 x y = lv k w l.1 y x := by
  rcases x with a | a <;> rcases y with b | b <;> first | rfl | exact l.2.1 _ _

variable {k} in
theorem lv_diag {S : Type} (w : S → k) (l : Pairs k S) (x : S ⊕ Bool) : lv k w l.1 x x = 0 := by
  rcases x with a | a <;> first | rfl | exact l.2.2 _

variable {k} in
theorem vext {S : Type} {a b : (S → k) × Pairs k S} (h : a.1 = b.1) (h' : a.2.1 = b.2.1) :
    a = b := Prod.ext h (Subtype.ext h')

/-- `H₁(PConf(S¹ × I); k)` as an FI₂-module, in winding-number coordinates -/
def V : FI2 ⥤ ModuleCat k where
  obj T := ModuleCat.of k ((T.T → k) × Pairs k T.T)
  map g := ModuleCat.ofHom
    { toFun := fun x => (fun t => wv k x.1 (g.1 t),
        ⟨fun t u => lv k x.1 x.2.1 (g.1 t) (g.1 u),
         fun _ _ => lv_symm x.1 x.2 _ _, fun _ => lv_diag x.1 x.2 _⟩)
      map_add' := fun x y => by
        refine vext ?_ ?_
        · funext t; change wv k (x.1 + y.1) _ = wv k x.1 _ + wv k y.1 _
          rcases g.1 t with a | a <;> simp [wv]
        · funext t u
          change lv k (x.1 + y.1) (x.2.1 + y.2.1) _ _ = lv k x.1 x.2.1 _ _ + lv k y.1 y.2.1 _ _
          rcases g.1 t with a | a <;> rcases g.1 u with b | b <;> simp [lv] <;> split_ifs <;> simp
      map_smul' := fun c x => by
        refine vext ?_ ?_
        · funext t; change wv k (c • x.1) _ = c * wv k x.1 _
          rcases g.1 t with a | a <;> simp [wv]
        · funext t u
          change lv k (c • x.1) (c • x.2.1) _ _ = c * lv k x.1 x.2.1 _ _
          rcases g.1 t with a | a <;> rcases g.1 u with b | b <;> simp [lv] }
  map_id S := rfl
  map_comp f g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    refine vext ?_ ?_
    · funext u
      change wv k x.1 (Sum.elim f.1 Sum.inr (g.1 u)) = wv k (fun t => wv k x.1 (f.1 t)) (g.1 u)
      rcases g.1 u with a | a <;> rfl
    · funext u v
      change lv k x.1 x.2.1 (Sum.elim f.1 Sum.inr (g.1 u)) (Sum.elim f.1 Sum.inr (g.1 v)) =
        lv k (fun t => wv k x.1 (f.1 t)) (fun t t' => lv k x.1 x.2.1 (f.1 t) (f.1 t')) (g.1 u) (g.1 v)
      rcases g.1 u with a | a <;> rcases g.1 v with b | b <;> simp only [lv, Sum.elim_inl, Sum.elim_inr]
      · rcases f.1 a with c | c <;> simp [wv]
      · rcases f.1 b with c | c <;> simp [wv]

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

/-- the winding numbers around the core -/
def proj : V k ⟶ forget ⋙ M1 k where
  app T := ModuleCat.ofHom (X := (T.T → k) × Pairs k T.T) (Y := T.T → k)
    (LinearMap.fst k (T.T → k) (Pairs k T.T))
  naturality S T g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun t => ?_)
    change wv k x.1 (g.1 t) = w1 k x.1 ((g.1 t).elim some fun _ => none)
    rcases g.1 t with a | a <;> rfl

/-- `0 → M̃((2)) → V → M̃(1) → 0` -/
def seq : ShortComplex (FI2 ⥤ ModuleCat k) :=
  ShortComplex.mk (incl k) (proj k) (NatTrans.ext (funext fun _ => rfl))

theorem seq_shortExact : (seq k).ShortExact := by
  have hm : ∀ T, Function.Injective ((incl k).app T) := fun T a b hab => congrArg Prod.snd hab
  have : Mono (seq k).f := by
    rw [NatTrans.mono_iff_mono_app]
    exact fun T => (ModuleCat.mono_iff_injective _).2 (hm T)
  have : Epi (seq k).g := by
    rw [NatTrans.epi_iff_epi_app]
    exact fun T => (ModuleCat.epi_iff_surjective _).2 fun w => ⟨(w, 0), rfl⟩
  refine ShortComplex.ShortExact.mk (ShortComplex.exact_of_f_is_kernel _ ?_)
  refine Limits.KernelFork.IsLimit.ofι' (seq k).f (seq k).zero fun {A} a ha => ?_
  have ha' : ∀ T x, (a.app T x).1 = 0 := fun T x =>
    congrArg (fun f => f x) (congrArg ModuleCat.Hom.hom (congrArg (fun f => f.app T) ha))
  have hf : ∀ T x, (incl k).app T (a.app T x).2 = a.app T x := fun T x =>
    vext (ha' T x).symm rfl
  exact ⟨{ app := fun T => ModuleCat.ofHom (X := A.obj T) (Y := Pairs k T.T)
              ((LinearMap.snd k (T.T → k) (Pairs k T.T)).comp (a.app T).hom)
           naturality := fun S T g => by
              refine ModuleCat.hom_ext (LinearMap.ext fun x => hm T ?_)
              have n1 := congrArg (fun f => f x) (congrArg ModuleCat.Hom.hom (a.naturality g))
              have n2 := congrArg (fun f => f (a.app S x).2)
                (congrArg ModuleCat.Hom.hom ((incl k).naturality g))
              refine (hf T _).trans (Eq.trans n1 ?_)
              exact (congrArg ((V k).map g).hom (hf S x)).symm.trans n2.symm },
    NatTrans.ext (funext fun T => ModuleCat.hom_ext (LinearMap.ext fun x => hf T x))⟩

/-- the one-point set, the two-point set, and the inclusion with the new point of colour `b` -/
abbrev one : FI2 := ⟨Unit⟩
abbrev two : FI2 := ⟨Bool⟩
def add (b : Bool) : one ⟶ two :=
  ⟨fun t => if t then Sum.inl () else Sum.inr b, fun s => ⟨true, rfl, fun v hv => by
    cases v
    · simp at hv
    · rfl⟩⟩

theorem forget_add (b : Bool) : forget.map (add b) = forget.map (add true) := by
  apply Subtype.ext; funext t; cases t <;> rfl

/-- a class of `V` in degree one that both ends treat alike is zero -/
theorem eq_zero_of_ends (x : (V k).obj one)
    (h : (V k).map (add true) x = (V k).map (add false) x) : x = 0 := by
  have h1 : x.1 () = 0 := by
    have := congrArg (fun y : (Bool → k) × Pairs k Bool => y.2.1 true false) h
    exact this
  refine vext ?_ ?_
  · funext u; exact h1
  · funext u v; exact x.2.2.2 u

open Classical in
/-- the inclusion of one point at `t`, all other points coming in at the inner end -/
noncomputable def pt (T : FI2) (t : T.T) : one ⟶ T :=
  ⟨fun u => if u = t then Sum.inl () else Sum.inr true,
    fun _ => ⟨t, by simp, fun v hv => by by_contra h; simp [h] at hv⟩⟩

/-- there is no nonzero map of FI₂-modules from `M̃(1)` to `V` -/
theorem hom_eq_zero (φ : forget ⋙ M1 k ⟶ V k) : φ = 0 := by
  have key : ∀ x : (forget ⋙ M1 k).obj one, φ.app one x = 0 := fun x => by
    apply eq_zero_of_ends
    have n1 := congrArg (fun f => f x) (congrArg ModuleCat.Hom.hom (φ.naturality (add true)))
    have n2 := congrArg (fun f => f x) (congrArg ModuleCat.Hom.hom (φ.naturality (add false)))
    have e : (forget ⋙ M1 k).map (add false) = (forget ⋙ M1 k).map (add true) := by
      simp only [Functor.comp_map, forget_add false]
    rw [e] at n2
    exact n1.symm.trans n2
  refine NatTrans.ext (funext fun T => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  have := T.fin
  have := Fintype.ofFinite T.T
  classical
  let L : (T.T → k) →ₗ[k] (T.T → k) × Pairs k T.T := (φ.app T).hom
  change L x = 0
  have h : ∀ t : T.T, L (Pi.single t 1) = 0 := fun t => by
    have n := congrArg (fun f => f (fun _ => (1 : k)))
      (congrArg ModuleCat.Hom.hom (φ.naturality (pt T t)))
    have e : (forget ⋙ M1 k).map (pt T t) (fun _ => (1 : k)) = (Pi.single t 1 : T.T → k) := by
      funext u
      change w1 k _ ((if u = t then Sum.inl () else Sum.inr true : Unit ⊕ Bool).elim some
        fun _ => none) = _
      by_cases h : u = t
      · subst h; rw [if_pos rfl]; exact (Pi.single_eq_same (M := fun _ => k) u 1).symm
      · rw [if_neg h]; exact (Pi.single_eq_of_ne (M := fun _ => k) h 1).symm
    refine (congrArg L e.symm).trans (Eq.trans n ?_)
    exact (congrArg ((V k).map (pt T t)).hom (key _)).trans (map_zero _)
  rw [← Finset.univ_sum_single (show T.T → k from x), map_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  have e : ∀ c : k, (Pi.single t c : T.T → k) = c • Pi.single t 1 := fun c => by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [e, map_smul, h, smul_zero]

/-- **The extension does not split**, over any nonzero commutative ring. -/
theorem not_split [Nontrivial k] : IsEmpty (seq k).Splitting := by
  refine ⟨fun s => ?_⟩
  have h0 : s.s = 0 := hom_eq_zero k s.s
  have h1 := s.s_g
  rw [h0, Limits.zero_comp] at h1
  have h2 := congrArg (fun f => (f.app one).hom (fun _ => (1 : k)) ()) h1
  exact zero_ne_one h2

/-- `V` is not pulled back from any FI-module. -/
theorem not_pullback [Nontrivial k] (F : FI ⥤ ModuleCat k) : IsEmpty (V k ≅ forget ⋙ F) := by
  refine ⟨fun e => ?_⟩
  have h : (V k).map (add true) = (V k).map (add false) := by
    rw [← cancel_mono (e.hom.app two), e.hom.naturality, e.hom.naturality, Functor.comp_map,
      Functor.comp_map, forget_add false]
  have h1 := eq_zero_of_ends k (fun _ => 1, 0) (congrArg (fun f => f.hom (fun _ => 1, 0)) h)
  exact one_ne_zero (congrFun (congrArg Prod.fst h1) ())

/-- one end followed by forgetting the colour is the identity of FI -/
theorem oneEnd_forget (b : Bool) : oneEnd b ⋙ forget = 𝟭 FI := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun S T g => ?_
  apply Subtype.ext; funext t
  change ((g.1 t).elim (Sum.inr b) Sum.inl : S.T ⊕ Bool).elim some (fun _ => none) =
    (g.1 t).bind some
  rcases g.1 t with _ | a <;> rfl

open Classical in
/-- `w ↦ (t, u ↦ w t + w u)` off the diagonal -/
noncomputable def sumPair (T : Type) : (T → k) →ₗ[k] Pairs k T where
  toFun w := ⟨fun t u => if t = u then 0 else w t + w u,
    fun t u => by simp [eq_comm, add_comm], fun t => by simp⟩
  map_add' a b := Subtype.ext (funext fun t => funext fun u => by
    by_cases h : t = u
    · simp [h]
    · simp [h]; ring)
  map_smul' c a := Subtype.ext (funext fun t => funext fun u => by
    by_cases h : t = u
    · simp [h]
    · simp [h, mul_add])

/-- Seen from one end only (either one), the extension does split. -/
theorem split_one_end (b : Bool) :
    Nonempty ((seq k).map ((Functor.whiskeringLeft FI FI2 (ModuleCat k)).obj (oneEnd b))).Splitting := by
  classical
  let c : k := if b then 1 else 0
  let σ : ∀ T : Type, (T → k) →ₗ[k] Pairs k T := fun T => c • sumPair k T
  have key : ∀ {S T : FI} (g : S ⟶ T) (w : S.T → k) (t u : T.T),
      (σ T.T (fun t => w1 k w (g.1 t))).1 t u =
        lv k w (σ S.T w).1 ((g.1 t).elim (Sum.inr b) Sum.inl) ((g.1 u).elim (Sum.inr b) Sum.inl) := by
    intro S T g w t u
    change c * (if t = u then 0 else w1 k w (g.1 t) + w1 k w (g.1 u)) = _
    by_cases h : t = u
    · subst h
      rw [if_pos rfl, mul_zero]
      exact (lv_diag w (σ S.T w) _).symm
    · rw [if_neg h]
      rcases ht : g.1 t with _ | a <;> rcases hu : g.1 u with _ | a'
      · simp [w1, lv]
      · cases b <;> simp [w1, lv, c]
      · cases b <;> simp [w1, lv, c]
      · have : a ≠ a' := fun e => h ((g.2 a).unique ht (e ▸ hu))
        change c * (w a + w a') = c * (if a = a' then 0 else w a + w a')
        rw [if_neg this]
  refine ⟨
    { r := { app := fun T => ModuleCat.ofHom (X := (T.T → k) × Pairs k T.T) (Y := Pairs k T.T)
                (LinearMap.snd k _ _ - (σ T.T).comp (LinearMap.fst k _ _))
             naturality := fun S T g => ?_ }
      s := { app := fun T => ModuleCat.ofHom (X := T.T → k) (Y := (T.T → k) × Pairs k T.T)
                (LinearMap.prod LinearMap.id (σ T.T))
             naturality := fun S T g => ?_ }
      f_r := ?_, s_g := ?_, id := ?_ }⟩
  · refine ModuleCat.hom_ext (LinearMap.ext fun (x : (S.T → k) × Pairs k S.T) =>
      Subtype.ext (funext fun (t : T.T) => funext fun (u : T.T) => ?_))
    have hw : (fun t => wv k x.1 ((g.1 t).elim (Sum.inr b) Sum.inl)) = fun t => w1 k x.1 (g.1 t) := by
      funext t; rcases g.1 t with _ | a <;> rfl
    change lv k x.1 x.2.1 ((g.1 t).elim (Sum.inr b) Sum.inl) ((g.1 u).elim (Sum.inr b) Sum.inl) -
        (σ T.T (fun t => wv k x.1 ((g.1 t).elim (Sum.inr b) Sum.inl))).1 t u =
      l1 k (x.2.1 - (σ S.T x.1).1) (((g.1 t).elim (Sum.inr b) Sum.inl).elim some fun _ => none)
        (((g.1 u).elim (Sum.inr b) Sum.inl).elim some fun _ => none)
    rw [hw, key]
    rcases g.1 t with _ | a <;> rcases g.1 u with _ | a' <;> simp [lv, l1]
  · refine ModuleCat.hom_ext (LinearMap.ext fun (w : S.T → k) => ?_)
    have hw : (fun t => w1 k w (((g.1 t).elim (Sum.inr b) Sum.inl).elim some fun _ => none)) =
        fun t => w1 k w (g.1 t) := by
      funext t; rcases g.1 t with _ | a <;> rfl
    refine vext ?_ ?_
    · funext t
      change w1 k w (((g.1 t).elim (Sum.inr b) Sum.inl).elim some fun _ => none) =
        wv k w ((g.1 t).elim (Sum.inr b) Sum.inl)
      rcases g.1 t with _ | a <;> rfl
    · funext t u
      change (σ T.T (fun t => w1 k w (((g.1 t).elim (Sum.inr b) Sum.inl).elim some
        fun _ => none))).1 t u = _
      rw [hw]; exact key g w t u
  · refine NatTrans.ext (funext fun T => ModuleCat.hom_ext (LinearMap.ext fun (l : Pairs k T.T) => ?_))
    change l - σ T.T 0 = l
    rw [map_zero, sub_zero]
  · rfl
  · refine NatTrans.ext (funext fun T => ModuleCat.hom_ext (LinearMap.ext fun (x : (T.T → k) × Pairs k T.T) => ?_))
    change ((0 : T.T → k), x.2 - σ T.T x.1) + (x.1, σ T.T x.1) = x
    refine Prod.ext (zero_add _) (sub_add_cancel _ _)

/-! ### M(1) is projective, and M((2)) is projective when 2 is invertible -/

open Classical in
/-- the inclusion of one point at `t`, in FI -/
noncomputable def ptFI (T : FI) (t : T.T) : (⟨Unit⟩ : FI) ⟶ T :=
  ⟨fun u => if u = t then some () else none,
    fun _ => ⟨t, by simp, fun v hv => by by_contra h; simp [h] at hv⟩⟩

theorem ptFI_comp {S T : FI} (g : S ⟶ T) (s : S.T) (t : T.T) (h : g.1 t = some s) :
    ptFI S s ≫ g = ptFI T t := by
  apply Subtype.ext; funext u
  classical
  change (g.1 u).bind (fun v => if v = s then some () else none) = if u = t then some () else none
  by_cases hu : u = t
  · subst hu; simp [h]
  · rw [if_neg hu]
    rcases h' : g.1 u with _ | a
    · rfl
    · have : a ≠ s := fun e => hu ((g.2 s).unique (e ▸ h') h)
      simp [this]

/-- sums over `T` of a function that vanishes off the image of `S` -/
theorem sum_image {S T : FI} [Fintype S.T] [Fintype T.T] (g : S ⟶ T) {A : Type} [AddCommMonoid A]
    (a : T.T → A) (b : S.T → A) (h0 : ∀ t, g.1 t = none → a t = 0)
    (h1 : ∀ t s, g.1 t = some s → a t = b s) : ∑ t, a t = ∑ s, b s := by
  choose i hi hi' using g.2
  refine (Fintype.sum_of_injective i (fun s s' e => ?_) b a (fun t ht => h0 t ?_)
    (fun s => (h1 _ _ (hi s)).symm)).symm
  · exact Option.some.inj ((hi s).symm.trans ((congrArg g.1 e).trans (hi s')))
  · rcases h : g.1 t with _ | s
    · rfl
    · exact absurd ⟨s, (hi' s t h).symm⟩ ht

theorem M1_projective : Projective (M1 k) := by
  classical
  refine ⟨fun {E X} f e he => ?_⟩
  have he' := (ModuleCat.epi_iff_surjective _).1 ((NatTrans.epi_iff_epi_app e).1 he ⟨Unit⟩)
  obtain ⟨y, hy⟩ := he' (f.app ⟨Unit⟩ (fun _ : Unit => (1 : k)))
  let _ : ∀ T : FI, Fintype T.T := fun T => have := T.fin; Fintype.ofFinite _
  let G : ∀ T : FI, (T.T → k) →ₗ[k] E.obj T := fun T =>
    ∑ t, (LinearMap.proj t : (T.T → k) →ₗ[k] k).smulRight ((E.map (ptFI T t)).hom y)
  have hG : ∀ T w, G T w = ∑ t, w t • (E.map (ptFI T t)).hom y := fun T w => by
    simp [G, LinearMap.sum_apply]
  refine ⟨{ app := fun T => ModuleCat.ofHom (X := T.T → k) (G T), naturality := fun S T g => ?_ }, ?_⟩
  · refine ModuleCat.hom_ext (LinearMap.ext fun (w : S.T → k) => ?_)
    change G T (fun t => w1 k w (g.1 t)) = (E.map g).hom (G S w)
    refine (hG T _).trans (Eq.trans ?_ (congrArg (E.map g).hom (hG S w)).symm)
    rw [map_sum]
    refine sum_image g _ _ (fun t h => ?_) (fun t s h => ?_)
    · simp [h, w1]
    · rw [map_smul, ← ptFI_comp g s t h, E.map_comp, h]; rfl
  · refine NatTrans.ext (funext fun T => ModuleCat.hom_ext (LinearMap.ext fun (w : T.T → k) => ?_))
    change (e.app T).hom (G T w) = (f.app T).hom w
    let L : (T.T → k) →ₗ[k] X.obj T := (f.app T).hom
    have h : ∀ t, (e.app T).hom ((E.map (ptFI T t)).hom y) = L (Pi.single t 1) := fun t => by
      have n1 := congrArg (fun f => f y) (congrArg ModuleCat.Hom.hom (e.naturality (ptFI T t)))
      have n2 := congrArg (fun f => f (fun _ : Unit => (1 : k)))
        (congrArg ModuleCat.Hom.hom (f.naturality (ptFI T t)))
      refine Eq.trans n1 ((congrArg (X.map (ptFI T t)).hom hy).trans (n2.symm.trans ?_))
      refine congrArg L (funext fun u => ?_)
      change w1 k (fun _ : Unit => (1 : k)) (if u = t then some () else none) = _
      by_cases h : u = t
      · subst h; simp [w1]
      · simp [w1, h]
    change _ = L w
    rw [hG, map_sum, ← Finset.univ_sum_single w, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul, h, Finset.univ_sum_single, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

open Classical in
/-- the inclusion of an ordered pair of points, in FI -/
noncomputable def prFI (T : FI) (t u : T.T) (htu : t ≠ u) : (⟨Bool⟩ : FI) ⟶ T :=
  ⟨fun v => if v = t then some true else if v = u then some false else none, fun b => by
    cases b
    · refine ⟨u, by simp [htu.symm], fun v hv => ?_⟩
      by_contra h
      by_cases h' : v = t <;> simp [h, h'] at hv
    · refine ⟨t, by simp, fun v hv => ?_⟩
      by_contra h
      by_cases h' : v = u <;> simp [h, h', htu.symm] at hv⟩

theorem prFI_comp {S T : FI} (g : S ⟶ T) (s s' : S.T) (hs : s ≠ s') (t u : T.T) (htu : t ≠ u)
    (h : g.1 t = some s) (h' : g.1 u = some s') : prFI S s s' hs ≫ g = prFI T t u htu := by
  classical
  apply Subtype.ext; funext v
  change (g.1 v).bind (fun v => if v = s then some true else if v = s' then some false else none) =
    if v = t then some true else if v = u then some false else none
  by_cases hv : v = t
  · subst hv; simp [h]
  · by_cases hv' : v = u
    · subst hv'; simp [h', hs.symm, hv]
    · rw [if_neg hv, if_neg hv']
      rcases h'' : g.1 v with _ | a
      · rfl
      · have h1 : a ≠ s := fun e => hv ((g.2 s).unique (e ▸ h'') h)
        have h2 : a ≠ s' := fun e => hv' ((g.2 s').unique (e ▸ h'') h')
        simp [h1, h2]

/-- the class of the pair of the two points of `Bool` -/
def bb : Pairs k Bool :=
  ⟨fun a b => if a = b then 0 else 1, fun a b => by simp [eq_comm], fun a => by simp⟩

open Classical in
theorem bb_push {T : Type} {t u : T} (h : t ≠ u) (a b : T) :
    l1 k (bb k).1 (if a = t then some true else if a = u then some false else none)
      (if b = t then some true else if b = u then some false else none) =
    if a = b then 0 else (if a = t then if b = u then 1 else 0 else 0) +
      (if b = t then if a = u then 1 else 0 else 0) := by
  by_cases h1 : a = t
  · subst h1
    by_cases h3 : b = a
    · subst h3; simp [l1, bb]
    · by_cases h4 : b = u
      · subst h4; simp [l1, bb, h, h3]
      · simp [l1, h3, h4]
  · by_cases h2 : a = u
    · subst h2
      by_cases h3 : b = t
      · subst h3; simp [l1, bb, h.symm]
      · by_cases h4 : b = a
        · subst h4; simp [l1, bb, h1]
        · simp [l1, h1, h3, h4]
    · simp [l1, h1, h2]

theorem M2_projective (h2 : IsUnit (2 : k)) : Projective (M2 k) := by
  classical
  obtain ⟨c, hc⟩ := h2.exists_right_inv
  refine ⟨fun {E X} f e he => ?_⟩
  have he' := (ModuleCat.epi_iff_surjective _).1 ((NatTrans.epi_iff_epi_app e).1 he ⟨Bool⟩)
  obtain ⟨y, hy⟩ := he' (f.app ⟨Bool⟩ (bb k))
  let _ : ∀ T : FI, Fintype T.T := fun T => have := T.fin; Fintype.ofFinite _
  let A : ∀ (T : FI) (_ _ : T.T), E.obj T := fun T t u =>
    if h : t ≠ u then (E.map (prFI T t u h)).hom y else 0
  let ev : ∀ (T : Type) (_ _ : T), Pairs k T →ₗ[k] k := fun T t u =>
    (LinearMap.proj u).comp ((LinearMap.proj t).comp (Pairs k T).subtype)
  let G : ∀ T : FI, Pairs k T.T →ₗ[k] E.obj T := fun T =>
    ∑ t, ∑ u, (c • ev T.T t u).smulRight (A T t u)
  have hG : ∀ T (l : Pairs k T.T), G T l = ∑ t, ∑ u, (c * l.1 t u) • A T t u := fun T l => by
    simp [G, ev, LinearMap.sum_apply]
  have hA : ∀ {S T : FI} (g : S ⟶ T) (t u : T.T) (s s' : S.T), g.1 t = some s → g.1 u = some s' →
      A T t u = (E.map g).hom (A S s s') := by
    intro S T g t u s s' h h'
    by_cases hs : s = s'
    · subst hs
      have : t = u := (g.2 s).unique h h'
      subst this
      simp [A]
    · have htu : t ≠ u := fun e => hs (Option.some.inj (h.symm.trans ((congrArg g.1 e).trans h')))
      simp only [A, dif_pos htu, dif_pos (show s ≠ s' from hs)]
      rw [← prFI_comp g s s' hs t u htu h h', E.map_comp]; rfl
  refine ⟨{ app := fun T => ModuleCat.ofHom (X := Pairs k T.T) (G T),
            naturality := fun S T g => ?_ }, ?_⟩
  · refine ModuleCat.hom_ext (LinearMap.ext fun (l : Pairs k S.T) => ?_)
    refine (hG T _).trans (Eq.trans ?_ (congrArg (E.map g).hom (hG S l)).symm)
    change ∑ t, ∑ u, (c * l1 k l.1 (g.1 t) (g.1 u)) • A T t u = _
    rw [map_sum]
    refine sum_image g _ _ (fun t h => ?_) (fun t s h => ?_)
    · simp [h, l1]
    · rw [map_sum]
      refine sum_image g _ _ (fun u h' => ?_) (fun u s' h' => ?_)
      · simp [h, h', l1]
      · rw [map_smul, hA g t u s s' h h', h, h']; rfl
  · refine NatTrans.ext (funext fun T => ModuleCat.hom_ext (LinearMap.ext fun (l : Pairs k T.T) => ?_))
    change (e.app T).hom (G T l) = (f.app T).hom l
    let L : Pairs k T.T →ₗ[k] X.obj T := (f.app T).hom
    let δ : T.T → T.T → Pairs k T.T := fun t u =>
      if h : t ≠ u then ((M2 k).map (prFI T t u h)).hom (bb k) else 0
    have δp : ∀ t u (h : t ≠ u), δ t u = ((M2 k).map (prFI T t u h)).hom (bb k) :=
      fun t u h => dif_pos h
    have δn : ∀ t, δ t t = 0 := fun t => dif_neg (fun h => h rfl)
    have h : ∀ t u, (e.app T).hom (A T t u) = L (δ t u) := fun t u => by
      by_cases htu : t ≠ u
      · rw [δp t u htu]; simp only [A, dif_pos htu]
        have n1 := congrArg (fun f => f y)
          (congrArg ModuleCat.Hom.hom (e.naturality (prFI T t u htu)))
        have n2 := congrArg (fun f => f (bb k))
          (congrArg ModuleCat.Hom.hom (f.naturality (prFI T t u htu)))
        exact Eq.trans n1 ((congrArg (X.map (prFI T t u htu)).hom hy).trans n2.symm)
      · have : t = u := not_not.1 htu
        subst this
        rw [δn, map_zero]; simp only [A, dif_neg htu, map_zero]
    have hδ : ∀ t u a b, (δ t u).1 a b =
        if a = b then 0 else (if a = t then if b = u then 1 else 0 else 0) +
          (if b = t then if a = u then 1 else 0 else 0) := fun t u a b => by
      by_cases htu : t ≠ u
      · rw [δp t u htu]
        exact bb_push k htu a b
      · have : t = u := not_not.1 htu
        subst this
        rw [δn]
        change (0 : k) = _
        by_cases h0 : a = b
        · rw [if_pos h0]
        · by_cases h1 : a = t
          · subst h1; simp [h0, Ne.symm h0]
          · simp [h1]
    have hl : l = ∑ t, ∑ u, (c * l.1 t u) • δ t u := by
      apply Subtype.ext; funext a b
      have e1 : (∑ t, ∑ u, (c * l.1 t u) • δ t u).1 a b =
          ∑ t, ∑ u, (c * l.1 t u) * (δ t u).1 a b := by
        change ev T.T a b _ = _
        simp only [map_sum, map_smul, smul_eq_mul]; rfl
      rw [e1]
      by_cases hab : a = b
      · subst hab; simp [hδ, l.2.2]
      · simp only [hδ, if_neg hab, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_ite_irrel,
          Finset.sum_const_zero]
        rw [l.2.1 b a, ← two_mul, ← mul_assoc, hc, one_mul]
    change _ = L l
    rw [hG]
    conv_rhs => rw [hl]
    simp only [map_sum, map_smul, h]

end Cyl17
