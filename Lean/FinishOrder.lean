module

public import FinishGlue

@[expose] public section

/-! Order comparison with the equality case retained. Each use of this
argument has its own matching of the original connected components. -/
open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace KempeFinish
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- If the vertex counts tie, G contains a spanning copy of H. -/
def Comparison (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  Nat.card V ≤ Nat.card W ∧ (Nat.card V = Nat.card W → Spans H G)

lemma total [Finite V] (G : SimpleGraph V) [Fintype G.ConnectedComponent] :
    (∑ C : G.ConnectedComponent, Nat.card C.supp) = Nat.card V := by
  simp only [Nat.card_coe_set_eq]
  exact G.sum_connectedComponent_ncard_supp

theorem assemble [Finite V] [Finite W] (σ : G.ConnectedComponent ≃ H.ConnectedComponent)
    (h : ∀ C : G.ConnectedComponent, Comparison (G.induce C.supp) (H.induce (σ C).supp)) :
    Comparison G H := by
  let _ := Fintype.ofFinite G.ConnectedComponent
  let _ := Fintype.ofFinite H.ConnectedComponent
  let a (C : G.ConnectedComponent) := Nat.card C.supp
  let b (C : G.ConnectedComponent) := Nat.card (σ C).supp
  have ha : ∑ C, a C = Nat.card V := total G
  have hb : ∑ C, b C = Nat.card W :=
    (Equiv.sum_comp σ (fun D => Nat.card D.supp)).trans (total H)
  have le : ∀ C ∈ univ, a C ≤ b C := fun C _ => (h C).1
  constructor
  · rw [← ha,← hb]
    exact sum_le_sum le
  · intro eq
    have each := (sum_eq_sum_iff_of_le le).mp (ha.trans (eq.trans hb.symm))
    exact glue σ (fun C => (h C).2 (each C (mem_univ C)))

theorem conclude [Finite V] (h : Comparison G H) (g : Comparison H G) : Nonempty (G ≃g H) := by
  have he := le_antisymm h.1 g.1
  exact iso_of_spans (g.2 he.symm) (h.2 he)

#print axioms KempeFinish.assemble
#print axioms KempeFinish.conclude
end KempeFinish
