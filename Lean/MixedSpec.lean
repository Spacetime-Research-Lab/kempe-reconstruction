module

public import FinishSpec

@[expose] public section

/-! The proposed extension stated solely with the mathlib-only exchange
rule from FinishSpec, an ordinary equivalence of colourings and a finite
clique. No component matching, pair labels or proof-side predicates occur. -/
open SimpleGraph
noncomputable section
namespace HexagonSpec
universe u v

def SameSwaps {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) : Prop :=
  ∃ f : G.Coloring (Fin k) ≃ H.Coloring (Fin k),
    ∀ p q, Exchange p q ↔ Exchange (f p) (f q)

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

#print axioms HexagonSpec.SameSwaps
#print axioms HexagonSpec.MixedStatement
end HexagonSpec
