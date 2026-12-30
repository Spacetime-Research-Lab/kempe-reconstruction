module

public import FinishComparison

@[expose] public section

/-! Theorem 1.1 of Hexagon 2612.11655v1 and the original pilot target. -/
open SimpleGraph KempePilot KempeFinish
open scoped Classical
noncomputable section
namespace Hexagon

/-- Reconstruction from the full unlabelled Kempe graph with one spare
colour on each side. The palettes are allowed to differ at the outset. -/
theorem theorem_1_1 {V W : Type*} [Finite V] [Finite W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k l : ℕ)
    (hG : G.chromaticNumber < k) (hH : H.chromaticNumber < l)
    (iso : Nonempty (graph G k ≃g graph H l)) :
    k = l ∧ Nonempty (G ≃g H) := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  obtain ⟨e⟩ := iso
  have he := full_palette hG hH e
  subst l
  refine ⟨rfl,?_⟩
  have hk := spare_two hG
  by_cases h : k = 2
  · subst k
    exact two_colours G H (by simpa using hG) (by simpa using hH) ⟨e⟩
  · exact two_roots (by omega) hG hH e

/-- Direct inhabitation of the unchanged goal declared in KempePilot. -/
theorem reconstruction : KempePilot.Reconstruction := by
  intro X Y _ _ _ _ F H m n hF hH e
  exact theorem_1_1 F H m n hF hH e

#print axioms Hexagon.theorem_1_1
#print axioms Hexagon.reconstruction
end Hexagon
