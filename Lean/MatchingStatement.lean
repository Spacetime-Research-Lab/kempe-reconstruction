module

public import MatchingBijection
public import MatchingProduct

@[expose] public section

/-!
Descend the isomorphism to actual Kempe state components of the induced
graphs. The two dependencies give inverse maps. Lifting an edge and then
projecting its image proves preservation of adjacency in both directions.
-/
open SimpleGraph Equiv KempePilot KempeModel
open scoped Classical
noncomputable section
namespace KempeMatching
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
variable (A : (graph G k).ConnectedComponent) (D : (graph H k).ConnectedComponent)
variable (Φ : (graph G k).induce A.supp ≃g (graph H k).induce D.supp)
variable (C : G.ConnectedComponent) (J : H.ConnectedComponent)

def descend (z : Coordinate A C) : Coordinate D J :=
  coord D J (Φ ((coord_surjective A C z).choose))

variable (h : Controls A D Φ C J) (e : Controls D A Φ.symm J C)
include h in
lemma descend_coord (p : State G k A) :
    descend A D Φ C J (coord A C p) = coord D J (Φ p) := by
  unfold descend
  apply (coord_eq D J _ _).mpr
  apply h
  exact (coord_eq A C _ _).mp (coord_surjective A C (coord A C p)).choose_spec

include h e in
lemma descend_left (x : Coordinate A C) :
    descend D A Φ.symm J C (descend A D Φ C J x) = x := by
  obtain ⟨p,rfl⟩ := coord_surjective A C x
  rw [descend_coord A D Φ C J h, descend_coord D A Φ.symm J C e, RelIso.symm_apply_apply]

include h e in
lemma descend_adj {x y : Coordinate A C} (hxy : (factorGraph A C).Adj x y) :
    (factorGraph D J).Adj (descend A D Φ C J x) (descend A D Φ C J y) := by
  obtain ⟨p,rfl⟩ := coord_surjective A C x
  obtain ⟨q,hq,rfl⟩ := lift_edge A C p hxy
  have hmap : (graph H k).Adj (Φ p).val (Φ q).val := Φ.map_adj_iff.mpr hq
  rcases project_edge D J (p := Φ p) (q := Φ q) hmap with he | he
  · have hinj := Function.LeftInverse.injective (descend_left A D Φ C J h e)
    apply False.elim
    apply hxy.ne
    apply hinj
    rwa [descend_coord A D Φ C J h, descend_coord A D Φ C J h]
  · rwa [descend_coord A D Φ C J h, descend_coord A D Φ C J h]

def factorIso (fwd : Controls A D Φ C J) (rev : Controls D A Φ.symm J C) :
    factorGraph A C ≃g factorGraph D J where
  toEquiv := ⟨descend A D Φ C J, descend D A Φ.symm J C,
    descend_left A D Φ C J fwd rev, descend_left D A Φ.symm J C rev fwd⟩
  map_rel_iff' := by
    intro x y
    change (factorGraph D J).Adj (descend A D Φ C J x) (descend A D Φ C J y) ↔
      (factorGraph A C).Adj x y
    refine ⟨fun hxy => ?_, descend_adj A D Φ C J fwd rev⟩
    have he := descend_adj D A Φ.symm J C rev fwd hxy
    rwa [descend_left A D Φ C J fwd rev, descend_left A D Φ C J fwd rev] at he

end KempeMatching

namespace Hexagon
open KempeMatching

/-- Proposition 3.3. Both projections are full Cartesian decompositions.
For the specified isomorphism, a single matching and a family of graph
isomorphisms realise the coordinate formula simultaneously at all states. -/
theorem proposition_3_3 {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) (hk : 3 ≤ k)
    (A : (graph G k).ConnectedComponent) (D : (graph H k).ConnectedComponent)
    (Φ : (graph G k).induce A.supp ≃g (graph H k).induce D.supp) :
    IsProduct A ∧ IsProduct D ∧
    Nat.card G.ConnectedComponent = Nat.card H.ConnectedComponent ∧
    ∃ σ : G.ConnectedComponent ≃ H.ConnectedComponent,
    ∃ F : (C : G.ConnectedComponent) → (factorGraph A C ≃g factorGraph D (σ C)),
      ∀ (p : A.supp) (C : G.ConnectedComponent), F C (coord A C p) = coord D (σ C) (Φ p) := by
  obtain ⟨σ,hσ⟩ := matching A D Φ hk
  refine ⟨is_product A, is_product D, Nat.card_congr σ, σ,
    fun C => factorIso A D Φ C (σ C) (hσ C).1 (hσ C).2, ?_⟩
  intro p C
  exact descend_coord A D Φ C (σ C) (hσ C).1 p

#print axioms KempeMatching.descend_left
#print axioms KempeMatching.descend_adj
#print axioms KempeMatching.factorIso
#print axioms Hexagon.proposition_3_3
end Hexagon
