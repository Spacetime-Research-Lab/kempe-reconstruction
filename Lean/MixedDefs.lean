module

public import KempePilot

@[expose] public section

/-! A clique in the original graph, indexed by a finite set. Adjacency of
all distinct indices forces injectivity by looplessness. -/
open SimpleGraph
noncomputable section
namespace KempeMixed
variable {V : Type*} {G : SimpleGraph V} {n : ℕ}

def HasClique (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ s : Fin n → V, ∀ i j, i ≠ j → G.Adj (s i) (s j)

lemma clique_inj {s : Fin n → V} (hs : ∀ i j, i ≠ j → G.Adj (s i) (s j)) :
    Function.Injective s := by
  intro i j h
  by_contra hn
  exact (hs i j hn).ne h

#print axioms KempeMixed.clique_inj
end KempeMixed
