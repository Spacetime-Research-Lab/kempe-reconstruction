module

public import PaletteStatement

@[expose] public section

/-! Restrict an unlabelled isomorphism to the component of a specified
root. The two palettes can have different sizes at this stage. -/
open SimpleGraph KempePilot KempeModel
open scoped Classical
noncomputable section
namespace KempeFinish
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k l : ℕ}

def atRoot (e : G ≃g H) (x : V) :
    G.induce (G.connectedComponentMk x).supp ≃g
      H.induce (H.connectedComponentMk (e x)).supp where
  toEquiv := {
    toFun := fun y => ⟨e y.val,ConnectedComponent.sound
      ((ConnectedComponent.exact (G := G) (v := y.val) (w := x) y.property).map e.toHom)⟩
    invFun := fun z => ⟨e.symm z.val,by
      have r := (ConnectedComponent.exact (G := H) (v := z.val) (w := e x) z.property).map
        e.symm.toHom
      change G.Reachable (e.symm z.val) (e.symm (e x)) at r
      rw [RelIso.symm_apply_apply] at r
      exact ConnectedComponent.sound r⟩
    left_inv := fun _ => Subtype.ext (e.symm_apply_apply _)
    right_inv := fun _ => Subtype.ext (e.apply_symm_apply _) }
  map_rel_iff' := by
    intro y z
    exact e.map_adj_iff

lemma spare_two [Nonempty V] (h : G.chromaticNumber < k) : 2 ≤ k := by
  obtain ⟨p,d,hp⟩ := (spare_iff G k).mp h
  obtain ⟨v⟩ := ‹Nonempty V›
  have hn : (p v).val ≠ d.val := fun he => hp v (Fin.ext he)
  omega

theorem full_palette [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (hG : G.chromaticNumber < k) (hH : H.chromaticNumber < l)
    (e : graph G k ≃g graph H l) : k = l := by
  obtain ⟨p,_,_⟩ := (spare_iff G k).mp hG
  exact Hexagon.palette_of_component_iso G H k l (spare_two hG) (spare_two hH)
    ((graph G k).connectedComponentMk p) ((graph H l).connectedComponentMk (e p)) (atRoot e p)

#print axioms KempeFinish.spare_two
#print axioms KempeFinish.full_palette
end KempeFinish
