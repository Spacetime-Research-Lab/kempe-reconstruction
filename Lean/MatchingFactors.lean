module

public import MatchingMoves

@[expose] public section

/-!
The coordinate of a global state is a state of the Kempe graph on the
induced original component. Projection is onto a whole connected component
and every factor edge lifts from every representative of its endpoint.
-/
open SimpleGraph Equiv KempePilot KempeModel
open scoped Classical
noncomputable section
namespace KempeMatching
variable {V : Type*} {G : SimpleGraph V} {k : ℕ}
variable (A : (graph G k).ConnectedComponent) (C : G.ConnectedComponent)

def rootState : State G k A := ⟨A.nonempty_supp.choose,A.nonempty_supp.choose_spec⟩

abbrev localKempe (C : G.ConnectedComponent) (k : ℕ) := graph (G.induce C.supp) k

def factorComponent : (localKempe C k).ConnectedComponent :=
  (localKempe C k).connectedComponentMk (restrictColor C (rootState A).val)

abbrev Coordinate := ↥(factorComponent A C).supp
abbrev factorGraph := (localKempe C k).induce (factorComponent A C).supp

lemma project_walk {p q : G.Coloring (Fin k)} (w : (graph G k).Walk p q) :
    (localKempe C k).Reachable (restrictColor C p) (restrictColor C q) := by
  induction w with
  | nil => exact .rfl
  | cons e _ ih =>
    rcases project_move C e with he | he
    · rw [he]; exact ih
    · have h : (localKempe C k).Adj _ _ := he
      exact h.reachable.trans ih

def coord (p : State G k A) : Coordinate A C :=
  ⟨restrictColor C p.val, ConnectedComponent.sound
    (project_walk C (A.reachable_of_mem_supp p.property (rootState A).property).some)⟩

lemma coord_eq (p q : State G k A) :
    coord A C p = coord A C q ↔ ∀ x ∈ C.supp, p.val x = q.val x := by
  constructor
  · intro h x hx
    exact congrArg (fun z : Coordinate A C => z.val ⟨x,hx⟩) h
  · exact fun he => Subtype.ext (DFunLike.ext _ _ fun x => he x.val x.property)

lemma project_edge {p q : State G k A} (h : (graph G k).Adj p.val q.val) :
    coord A C p = coord A C q ∨ (factorGraph A C).Adj (coord A C p) (coord A C q) :=
  (project_move C h).imp (fun e => Subtype.ext e) (fun e => e)

lemma lift_edge (p : State G k A) {y : Coordinate A C}
    (h : (factorGraph A C).Adj (coord A C p) y) :
    ∃ q : State G k A, (graph G k).Adj p.val q.val ∧ coord A C q = y := by
  obtain ⟨q,hq,eq⟩ := lift_move C p.val (s := y.val) h
  exact ⟨⟨q,A.mem_supp_of_adj_mem_supp p.property hq⟩, hq, Subtype.ext eq⟩

theorem coord_surjective : Function.Surjective (coord A C) := by
  have lift {x y : (G.induce C.supp).Coloring (Fin k)} (w : (localKempe C k).Walk x y)
      (p : State G k A) (hx : restrictColor C p.val = x) :
      ∃ q : State G k A, restrictColor C q.val = y := by
    induction w generalizing p with
    | nil => exact ⟨p,hx⟩
    | cons e _ ih =>
      rw [← hx] at e
      obtain ⟨q,hq,eq⟩ := lift_move C p.val e
      exact ih ⟨q,A.mem_supp_of_adj_mem_supp p.property hq⟩ eq
  intro y
  have w := (factorComponent A C).reachable_of_mem_supp
    (coord A C (rootState A)).property y.property
  obtain ⟨q,hq⟩ := lift w.some (rootState A) rfl
  exact ⟨q,Subtype.ext hq⟩

#print axioms KempeMatching.coord_surjective
#print axioms KempeMatching.lift_edge
end KempeMatching
