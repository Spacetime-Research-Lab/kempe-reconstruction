module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

/-! A separate statement of Hexagon 2612.11655v1, Theorem 1.1.
This file imports only mathlib. It defines no algorithm and assumes
no data on the edges of either state graph. -/
open SimpleGraph
open scoped Classical
noncomputable section
namespace HexagonSpec
universe u v

/-- Exchange a and b on precisely the vertices of a single component
of the subgraph induced by these two colours. -/
def Exchange {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (p q : G.Coloring (Fin k)) : Prop :=
  ∃ a b : Fin k, a ≠ b ∧
    ∃ C : (G.induce {x | p x = a ∨ p x = b}).ConnectedComponent,
      ∀ x, q x = if ∃ hx : p x = a ∨ p x = b, (⟨x,hx⟩ : {y | p y = a ∨ p y = b}) ∈ C.supp
        then (if p x = a then b else a) else p x

/-- Both graph vertex types contain all labelled proper colourings.
The only data compared is ordinary graph adjacency. -/
def Statement : Prop :=
  ∀ {V : Type u} {W : Type v} [Finite V] [Finite W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k l : ℕ)
    (R : SimpleGraph (G.Coloring (Fin k))) (S : SimpleGraph (H.Coloring (Fin l))),
    G.chromaticNumber < k → H.chromaticNumber < l →
    (∀ p q, R.Adj p q ↔ Exchange p q) → (∀ p q, S.Adj p q ↔ Exchange p q) →
    Nonempty (R ≃g S) → k = l ∧ Nonempty (G ≃g H)

#print axioms HexagonSpec.Statement
end HexagonSpec
