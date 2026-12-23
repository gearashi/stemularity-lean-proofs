# kourovka-21-92

**Problem.** Kourovka Notebook 21.92 ([arXiv:1401.0300v51](https://arxiv.org/abs/1401.0300v51)).

**In short.** Is the number of irreducible p-Brauer characters bounded by the largest class number of a subgroup of order prime to p?

**Answer.** No (PSL₃(4).6 with p = 5).

**Earlier and related work.** H. P. Tong-Viet (letter of 2026, cited in the Notebook).

## Main theorem

`BrauerBound.not_bounded` in [`BrauerBound/Main.lean`](BrauerBound/Main.lean)

```lean
theorem not_bounded : ¬ Conjecture2192
```

## Definitions used in the statement

From [`BrauerBound/Main.lean`](BrauerBound/Main.lean), line 225:

```lean
/-- The conjecture: for every prime `p` and every finite group `G` some subgroup `H` of order prime
to `p` has at least as many conjugacy classes as `G` has irreducible `p`-Brauer characters. -/
def Conjecture2192 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G],
    ∃ H : Subgroup G, ¬ p ∣ Nat.card H ∧ (IBr p G).encard ≤ (Nat.card (ConjClasses H) : ℕ∞)
```

From [`BrauerBound/Main.lean`](BrauerBound/Main.lean), line 219:

```lean
/-- The set of irreducible `p`-Brauer characters of `G`.  The representations are over an algebraic
closure `k` of the field with `p` elements; the eigenvalues are lifted to characteristic 0 by the
Teichmüller map from `k` to the ring of Witt vectors of `k`. -/
noncomputable def IBr (p : ℕ) [Fact p.Prime] (G : Type) [Group G] :
    Set ({g : G // (orderOf g).Coprime p} → WittVector p (AlgebraicClosure (ZMod p))) :=
  IBrLift G p (WittVector.teichmuller p : AlgebraicClosure (ZMod p) →* _)
```

From [`BrauerBound/Brauer.lean`](BrauerBound/Brauer.lean), line 510:

```lean
/-- The set of irreducible `p`-Brauer characters, for a lift `τ : k → R` of the eigenvalues. -/
def IBrLift (p : ℕ) {R : Type*} [CommRing R] (τ : k → R) :
    Set ({g : G // (orderOf g).Coprime p} → R) :=
  {φ | ∃ (n : ℕ) (ρ : Representation k G (Fin n → k)), ρ.IsIrreducible ∧ φ = brauerChar p τ ρ}
```

From [`BrauerBound/Brauer.lean`](BrauerBound/Brauer.lean), line 503:

```lean
/-- The `p`-Brauer character of a representation over a field `k` of characteristic `p`: its value at
a `p`-regular element is the sum of the lifts (by `τ`) of the eigenvalues, with multiplicity. -/
noncomputable def brauerChar (p : ℕ) {R : Type*} [CommRing R] (τ : k → R) {W : Type*}
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G W) : {g : G // (orderOf g).Coprime p} → R :=
  fun g => ((ρ g.1).charpoly.roots.map τ).sum
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build BrauerBound
python3 scripts/check.py BrauerBound
```
