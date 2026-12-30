module

public import PairOrbit
public import PairRows

@[expose] public section

/-! Proposition 4.2 of Hexagon 2612.11655v1. -/
open Equiv SimpleGraph KempePilot KempeModel KempePalette KempeMatching KempePair
open scoped Classical
noncomputable section
namespace Hexagon

theorem regular_card {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (A : (graph G k).ConnectedComponent) (h : Regular A) :
    Nat.card A.supp = Nat.factorial k := by
  let p := rootState A
  let e : Perm (Fin k) ≃ A.supp := Equiv.ofBijective (fun g => permute A g p) (h p)
  rw [Nat.card_congr e.symm,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]

/-- An unlabelled isomorphism of individual state components suffices.
We establish the dichotomy and both implications for this very isomorphism. -/
theorem proposition_4_2 {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hG : G.Connected) (hH : H.Connected)
    (k : ℕ) (hk : 3 ≤ k) (A : (graph G k).ConnectedComponent)
    (D : (graph H k).ConnectedComponent)
    (Φ : (graph G k).induce A.supp ≃g (graph H k).induce D.supp) :
    ((∀ v, Row A D Φ v) ∨ (∀ v, Col A D Φ v)) ∧
    ((∀ v, Row A D Φ v) → ∃ π, (∀ v, ∃ s, RowAt A D Φ v π s) ∧ SendsPairs A D Φ π) ∧
    ((∀ v, Col A D Φ v) → Regular A ∧ Regular D) := by
  refine ⟨uniform A D Φ hk hG hH,rows A D Φ hk hG hH,?_⟩
  exact column_orbits A D Φ hk hG hH

#print axioms Hexagon.regular_card
#print axioms Hexagon.proposition_4_2
end Hexagon
