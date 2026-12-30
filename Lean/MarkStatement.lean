module

public import MarkEdges

@[expose] public section

/-! Lemma 5.1 of Hexagon 2612.11655v1. -/
open SimpleGraph KempePilot KempeModel KempeMark
open scoped Classical
noncomputable section
namespace Hexagon

/-- All classes and the common-neighbour test are computed inside the
given state component. The root may use every colour in the first two claims. -/
theorem lemma_5_1 {V : Type*} [Finite V] (G : SimpleGraph V) (k : ℕ)
    (A : (graph G k).ConnectedComponent) (p : State G k A) (d : Fin k) :
    Nat.card (Classes A p d) ≤ Nat.card V ∧
    (Nat.card (Classes A p d) = Nat.card V →
      ∃ e : V ≃ Classes A p d, ∀ u v, G.Adj u v → (F A p d).Adj (e u) (e v)) ∧
    ((∀ u, p.val u ≠ d) →
      Nat.card (Classes A p d) = Nat.card V ∧ Nonempty (F A p d ≃g G)) := by
  refine ⟨bound A p d,?_,?_⟩
  · intro he
    have hb := (Nat.bijective_iff_injective_and_card (label A p d)).mpr ⟨label_inj A p d,he⟩
    let e := Equiv.ofBijective (label A p d) hb
    refine ⟨e.symm,fun u v h => edge_of_original A p d ?_⟩
    change G.Adj (e (e.symm u)) (e (e.symm v))
    rwa [e.apply_symm_apply,e.apply_symm_apply]
  · intro hp
    have hb := spare_bijective A p d hp
    refine ⟨Nat.card_eq_of_bijective _ hb,⟨{
      toEquiv := Equiv.ofBijective _ hb
      map_rel_iff' := ?_ }⟩⟩
    intro C D
    exact ⟨edge_of_original A p d,edge_to_original A p d hp⟩

#print axioms Hexagon.lemma_5_1
end Hexagon
