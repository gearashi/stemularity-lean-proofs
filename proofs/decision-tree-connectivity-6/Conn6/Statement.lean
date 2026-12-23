module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

/-!
# Decision trees for graph connectivity: definitions

An algorithm learns an unknown simple graph on labelled vertices by asking, one pair at a
time, whether the pair is an edge.  It must decide whether the graph is connected.
Its size is the number of leaves of its decision tree.
-/

namespace Conn6

/-- A deterministic decision tree whose queries are pairs of distinct vertices.
`query a b _ t₀ t₁` asks whether `ab` is an edge and continues with `t₀` if it is
absent and with `t₁` if it is present. -/
inductive DTree (V : Type) where
  | leaf (answer : Bool)
  | query (a b : V) (hab : a ≠ b) (absent present : DTree V)

namespace DTree

variable {V : Type}

/-- The number of leaves. -/
def leaves : DTree V → ℕ
  | leaf _ => 1
  | query _ _ _ t₀ t₁ => t₀.leaves + t₁.leaves

open Classical in
/-- The answer of the tree on the graph `G`. -/
noncomputable def output : DTree V → SimpleGraph V → Bool
  | leaf b, _ => b
  | query a b _ t₀ t₁, G => if G.Adj a b then t₁.output G else t₀.output G

/-- The tree answers correctly on every graph. -/
def DecidesConnectivity (t : DTree V) : Prop :=
  ∀ G : SimpleGraph V, t.output G = true ↔ G.Connected

/-- No path of the tree asks about a pair in `P` or `A` or asks about a pair twice. -/
def Fresh : DTree V → SimpleGraph V → SimpleGraph V → Prop
  | leaf _, _, _ => True
  | query a b _ t₀ t₁, P, A => ¬ P.Adj a b ∧ ¬ A.Adj a b ∧
      t₀.Fresh P (A ⊔ SimpleGraph.edge a b) ∧ t₁.Fresh (P ⊔ SimpleGraph.edge a b) A

/-- No path of the tree asks about the same pair twice. -/
def ReadOnce (t : DTree V) : Prop := t.Fresh ⊥ ⊥

end DTree

end Conn6
