module

public import MarkGraph
public import MarkOwners

@[expose] public section

/-! Choose one distinct indexing vertex per class. The choice never
enters the graph definition. No palette size or connectivity bound. -/
open SimpleGraph KempePilot KempePair KempeModel
open scoped Classical
noncomputable section
namespace KempeMark
variable {V : Type*} {G : SimpleGraph V} {k : ℕ}
variable (A : (graph G k).ConnectedComponent) (p : State G k A) (d : Fin k)

abbrev flag (x y : State G k A) : Prop := Mark d x.val y.val
abbrev Neighbour := Node (flag A d) p
abbrev link := near ((graph G k).induce A.supp) (flag A d) p
abbrev Classes := (link A p d).ConnectedComponent
abbrev F := recover ((graph G k).induce A.supp) (flag A d) p
abbrev cls (q : Neighbour A p d) := (link A p d).connectedComponentMk q

lemma class_index (C : Classes A p d) :
    ∃ u, ∀ q : Neighbour A p d, cls A p d q = C → Index d p.val q.val.val u := by
  induction C using ConnectedComponent.ind with
  | h x =>
    obtain ⟨u,hu⟩ := has_index x.property
    refine ⟨u,fun q hq => ?_⟩
    have path {y z : Neighbour A p d} (w : (link A p d).Walk y z) :
        Index d p.val y.val.val u → Index d p.val z.val.val u := by
      induction w with
      | nil => exact id
      | @cons a b _ e _ ih => exact fun hy => ih (index_step a.property b.property e hy)
    exact path (ConnectedComponent.exact hq.symm).some hu

def label (C : Classes A p d) : V := (class_index A p d C).choose

lemma label_spec (C : Classes A p d) (q : Neighbour A p d) (he : cls A p d q = C) :
    Index d p.val q.val.val (label A p d C) :=
  (class_index A p d C).choose_spec q he

lemma representative (C : Classes A p d) : ∃ q : Neighbour A p d, cls A p d q = C := by
  obtain ⟨x,hx⟩ := C.nonempty_supp
  exact ⟨x,(C.mem_supp_iff x).mp hx⟩

theorem label_inj : Function.Injective (label A p d) := by
  intro C D he
  obtain ⟨q,hq⟩ := representative A p d C
  obtain ⟨r,hr⟩ := representative A p d D
  have hu := label_spec A p d C q hq
  have hv := label_spec A p d D r hr
  rw [he] at hu
  by_cases hn : q.val.val = r.val.val
  · have e : q = r := Subtype.ext (Subtype.ext hn)
    exact hq.symm.trans ((congrArg (cls A p d) e).trans hr)
  have adj : (link A p d).Adj q r := index_clique q.property r.property hu hv hn
  exact hq.symm.trans ((ConnectedComponent.sound adj.reachable).trans hr)

theorem bound [Finite V] : Nat.card (Classes A p d) ≤ Nat.card V :=
  Nat.card_le_card_of_injective _ (label_inj A p d)

theorem spare_bijective (hp : ∀ u, p.val u ≠ d) : Function.Bijective (label A p d) := by
  refine ⟨label_inj A p d,fun u => ?_⟩
  obtain ⟨q,hq,hs,_⟩ := isolated_move (hp u).symm (fun x _ => hp x)
  have hm : Mark d p.val q := ⟨_,hq⟩
  let x : Neighbour A p d := ⟨⟨q,A.mem_supp_of_adj_mem_supp p.property hm.move⟩,hm⟩
  refine ⟨cls A p d x,?_⟩
  by_contra hn
  exact (label_spec A p d _ x rfl).1 (hs.2 _ hn)

#print axioms KempeMark.class_index
#print axioms KempeMark.label_inj
#print axioms KempeMark.bound
#print axioms KempeMark.spare_bijective
end KempeMark
