module

public import KempePilot

@[expose] public section

/-! Assemble spanning copies on matched components. On finite graphs,
two such copies in opposite directions force an isomorphism. -/
open SimpleGraph
open scoped Classical
noncomputable section
namespace KempeFinish

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- H contains a spanning copy of G. -/
def Spans (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ e : V ≃ W, ∀ u v, G.Adj u v → H.Adj (e u) (e v)

theorem glue (σ : G.ConnectedComponent ≃ H.ConnectedComponent)
    (h : ∀ C : G.ConnectedComponent, Spans (H.induce (σ C).supp) (G.induce C.supp)) :
    Spans H G := by
  unfold Spans at h
  choose e he using h
  let a := G.verticesEquivSigmaConnectedComponent
  let b := H.verticesEquivSigmaConnectedComponent
  let t := Equiv.sigmaCongr (β₁ := fun C : G.ConnectedComponent => ↥C.supp)
    (β₂ := fun D : H.ConnectedComponent => ↥D.supp) σ (fun C => (e C).symm)
  let f := (a.trans t).trans b.symm
  have at_vertex (C : G.ConnectedComponent) (u : (σ C).supp) :
      f.symm u.val = (e C u).val := by
    apply f.injective
    rw [f.apply_symm_apply]
    change u.val = b.symm (t (a (a.symm ⟨C,e C u⟩)))
    rw [a.apply_symm_apply]
    change u.val = ((e C).symm (e C u)).val
    rw [Equiv.symm_apply_apply]
  refine ⟨f.symm,fun u v huv => ?_⟩
  let C := σ.symm (H.connectedComponentMk u)
  have hu : u ∈ (σ C).supp := (σ.apply_symm_apply _).symm
  have hv : v ∈ (σ C).supp := (σ C).mem_supp_of_adj_mem_supp hu huv
  have hu' := at_vertex C ⟨u,hu⟩
  have hv' := at_vertex C ⟨v,hv⟩
  change f.symm u = _ at hu'
  change f.symm v = _ at hv'
  rw [hu',hv']
  exact he C ⟨u,hu⟩ ⟨v,hv⟩ huv

/-- The composite permutes ordered adjacent pairs, even when the
two component matchings were obtained from different roots. -/
theorem iso_of_spans [Finite V] (h : Spans G H) (g : Spans H G) :
    Nonempty (G ≃g H) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := g
  let t := e.trans f
  let E := {p : V × V // G.Adj p.1 p.2}
  let step : E → E := fun p =>
    ⟨(t p.val.1,t p.val.2),hf _ _ (he _ _ p.property)⟩
  have inj : Function.Injective step := by
    intro p q h
    refine Subtype.ext (Prod.ext (t.injective ?_) (t.injective ?_))
    · exact congrArg (fun z : E => z.val.1) h
    · exact congrArg (fun z : E => z.val.2) h
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro u v
  refine ⟨fun huv => ?_,he u v⟩
  obtain ⟨p,hp⟩ := Finite.surjective_of_injective inj ⟨(t u,t v),hf _ _ huv⟩
  have hu : p.val.1 = u := t.injective (congrArg (fun z : E => z.val.1) hp)
  have hv : p.val.2 = v := t.injective (congrArg (fun z : E => z.val.2) hp)
  rw [← hu,← hv]
  exact p.property

#print axioms KempeFinish.glue
#print axioms KempeFinish.iso_of_spans
end KempeFinish
