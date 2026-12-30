module

public import FinishRoot
public import FinishConnected
public import MatchingStatement

@[expose] public section

/-! Project one chosen spare root to every matched factor. No choice of
root on the other side, or compatibility with a reverse matching, is used. -/
open SimpleGraph KempePilot KempeModel
open scoped Classical
noncomputable section
namespace KempeFinish
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
open KempeMatching

theorem component_compare [Fintype V] [Fintype W] (hk : 3 ≤ k)
    (A : (graph G k).ConnectedComponent) (D : (graph H k).ConnectedComponent)
    (Φ : (graph G k).induce A.supp ≃g (graph H k).induce D.supp)
    (p : State G k A) (d : Fin k) (hd : ∀ v, p.val v ≠ d) : Comparison G H := by
  obtain ⟨_,_,_,σ,i,_⟩ := Hexagon.proposition_3_3 G H k hk A D Φ
  apply assemble σ
  intro C
  exact connected_compare (factorComponent A C) (factorComponent D (σ C))
    (i C) (coord A C p) d (fun x => hd x.val)
    C.connected_toSimpleGraph (σ C).connected_toSimpleGraph hk

theorem one_root [Fintype V] [Fintype W] (hk : 3 ≤ k)
    (h : G.chromaticNumber < k) (e : graph G k ≃g graph H k) : Comparison G H := by
  obtain ⟨p,d,hd⟩ := (spare_iff G k).mp h
  exact component_compare hk ((graph G k).connectedComponentMk p)
    ((graph H k).connectedComponentMk (e p)) (atRoot e p) ⟨p,rfl⟩ d hd

theorem two_roots [Fintype V] [Fintype W] (hk : 3 ≤ k)
    (h : G.chromaticNumber < k) (g : H.chromaticNumber < k)
    (e : graph G k ≃g graph H k) : Nonempty (G ≃g H) :=
  conclude (one_root hk h e) (one_root hk g e.symm)

#print axioms KempeFinish.component_compare
#print axioms KempeFinish.one_root
#print axioms KempeFinish.two_roots
end KempeFinish
