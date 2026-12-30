module

public import PaletteThreshold

@[expose] public section

/-!
Proposition 2.2 of Hexagon 2612.11655v1 in terms of the adjacency of the
induced, unlabelled component graph alone. Thresholds are real numbers.
-/
open SimpleGraph KempePilot Finset
open scoped Classical
noncomputable section
namespace Hexagon

/-- Each pair of distinct vertices has a distinguishing nonzero eigenfunction
of the counting Laplacian whose eigenvalue is at most t. -/
def jointlySeparates {X : Type*} [Fintype X] (H : SimpleGraph X) (t : ℝ) : Prop :=
  ∀ p q : X, p ≠ q → ∃ μ : ℝ, ∃ f : X → ℝ, μ ≤ t ∧ f ≠ 0 ∧
    (∀ x, (∑ y ∈ univ.filter (H.Adj x), (f x - f y)) = μ * f x) ∧ f p ≠ f q

theorem proposition_2_2 {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k) (A : (graph G k).ConnectedComponent) :
    IsLeast {t : ℝ | jointlySeparates ((graph G k).induce A.supp) t} (k : ℝ) ∧
    (∀ t : ℝ, jointlySeparates ((graph G k).induce A.supp) t ↔ (k : ℝ) ≤ t) := by
  exact ⟨KempePalette.proposition_2_2 A hk, KempePalette.separates_iff A hk⟩

theorem palette_of_component_iso {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W)
    (k l : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l)
    (A : (graph G k).ConnectedComponent) (D : (graph H l).ConnectedComponent)
    (e : (graph G k).induce A.supp ≃g (graph H l).induce D.supp) : k = l := by
  exact KempePalette.palette_eq A D hk hl e

#print axioms Hexagon.proposition_2_2
#print axioms Hexagon.palette_of_component_iso
end Hexagon
