module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Graph reconstruction from Kempe swaps

An exchange swaps two colours on one connected component of the subgraph
induced by those colours. We keep all proper colourings, with no labels on
the edges of the state graph. A spare means that some colouring omits a colour.

This module describes the two targets for Comparator. Only the two target
theorems have placeholders here. The separate Solution module supplies their
proofs, without importing this module.
-/

@[expose] public section

section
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
end HexagonSpec
end
end

section
open SimpleGraph
noncomputable section
namespace HexagonSpec
universe u v

/-- There is a bijection of all proper colourings preserving exchanges in both directions. -/
def SameSwaps {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) : Prop :=
  ∃ f : G.Coloring (Fin k) ≃ H.Coloring (Fin k),
    ∀ p q, Exchange p q ↔ Exchange (f p) (f q)

/-- Existence of a competitor without a spare, its attainable orders, and the lower bound from its full-chromatic components. -/
def MixedStatement : Prop :=
  ∀ {V : Type u} [Finite V] [Nonempty V] (G : SimpleGraph V) (k : ℕ),
    2 ≤ k → G.chromaticNumber < k →
    ((∃ (W : Type u) (H : SimpleGraph W), Finite W ∧ Nonempty W ∧
      H.chromaticNumber = k ∧ SameSwaps G H k) ↔ ∃ s, G.IsNClique (k-1) s) ∧
    (∀ n : ℕ, (∃ (W : Type u) (H : SimpleGraph W), Finite W ∧ Nonempty W ∧
      Nat.card W = n ∧ H.chromaticNumber = k ∧ SameSwaps G H k) ↔
        (∃ s, G.IsNClique (k-1) s) ∧ Nat.card V < n) ∧
    (∀ {W : Type v} [Finite W] [Nonempty W] (H : SimpleGraph W),
      H.chromaticNumber = k → SameSwaps G H k →
        (∃ s, G.IsNClique (k-1) s) ∧
        Nat.card {C : H.ConnectedComponent // C.toSimpleGraph.chromaticNumber = k}
          ≤ Nat.card W - Nat.card V ∧ Nat.card V < Nat.card W)
end HexagonSpec
end
end

namespace KempePalomar
universe u v

/-- Theorem 1.1 of Hexagon 2612.11655v1. With a spare on each side, the state graph determines both the palette size and the original graph. -/
theorem reconstruction : HexagonSpec.Statement.{u,v} :=
  by sorry

/-- Subsequent extension of Section 7. A competitor using the full palette in every colouring exists exactly when the source has a clique of size k − 1. The statement also specifies all possible orders and a component bound. -/
theorem cliqueCriterion : HexagonSpec.MixedStatement.{u,v} :=
  by sorry

end KempePalomar
