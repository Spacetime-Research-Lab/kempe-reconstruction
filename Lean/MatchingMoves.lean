module

public import Dichotomy

@[expose] public section

/-!
A Kempe move projects to an edge or equality on an original component.
Conversely, every edge there lifts from any colouring over its first endpoint.
-/
open SimpleGraph Equiv KempePilot KempeModel
open scoped Classical
noncomputable section
namespace KempeMatching
variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

def restrictColor (C : G.ConnectedComponent) (p : G.Coloring (Fin k)) :
    (G.induce C.supp).Coloring (Fin k) :=
  Coloring.mk (fun x : C.supp => p x.val) (fun e => p.valid e)

private lemma spread {T S : Set V} (hs : Block G T S) (P : V → Prop)
    (step : ∀ {x y}, P x → y ∈ T → G.Adj x y → P y)
    {x : V} (hx : x ∈ S) (hp : P x) : ∀ y ∈ S, P y := by
  have along {i j : T} (e : (G.induce T).Adj i j) (hi : P i.val) : P j.val :=
    step hi j.property e
  have path {i j : T} (w : (G.induce T).Walk i j) (hi : P i.val) : P j.val := by
    induction w with
    | nil => exact hi
    | cons e _ ih => exact ih (along e hi)
  obtain ⟨D,rfl⟩ := hs
  obtain ⟨i,hi,rfl⟩ := hx
  rintro _ ⟨j,hj,rfl⟩
  exact path (D.reachable_of_mem_supp hi hj).some hp

/-- The global and restricted two-colour blocks through the same vertex agree. -/
lemma block_agree (C : G.ConnectedComponent) {p : G.Coloring (Fin k)} {a b : Fin k}
    {S : Set V} {R : Set C.supp} (hs : Block G (pairSet p a b) S)
    (hr : Block (G.induce C.supp) (pairSet (restrictColor C p) a b) R)
    {x : C.supp} (hx : x.val ∈ S) (hy : x ∈ R) (v : C.supp) :
    v.val ∈ S ↔ v ∈ R := by
  constructor
  · intro hv
    have step {i j : V} (hi : ∃ h : i ∈ C.supp, (⟨i,h⟩ : C.supp) ∈ R)
        (hj : j ∈ pairSet p a b) (e : G.Adj i j) :
        ∃ h : j ∈ C.supp, (⟨j,h⟩ : C.supp) ∈ R := by
      obtain ⟨h,hi⟩ := hi
      exact ⟨C.mem_supp_of_adj_mem_supp h e, hr.closed hi hj e⟩
    obtain ⟨_,h⟩ := spread hs (fun i => ∃ h : i ∈ C.supp, (⟨i,h⟩ : C.supp) ∈ R)
      step hx ⟨x.property,hy⟩ v.val hv
    exact h
  · exact spread hr (fun i => i.val ∈ S) (fun hi hj e => hs.closed hi hj e) hy hx v

private lemma flip_agree (C : G.ConnectedComponent) (p : G.Coloring (Fin k)) (a b : Fin k)
    {S : Set V} {R : Set C.supp} (v : C.supp) (hv : v.val ∈ S ↔ v ∈ R) :
    KempePilot.flip p a b S v.val = KempePilot.flip (restrictColor C p) a b R v := by
  change (if v.val ∈ S then swap a b (p v.val) else p v.val) =
    (if v ∈ R then swap a b (p v.val) else p v.val)
  simp only [hv]

lemma project_move (C : G.ConnectedComponent) {p q : G.Coloring (Fin k)} (h : Move p q) :
    restrictColor C p = restrictColor C q ∨ Move (restrictColor C p) (restrictColor C q) := by
  obtain ⟨a,b,hab,S,hs,hq⟩ := h
  by_cases hmeet : ∃ x : C.supp, x.val ∈ S
  · obtain ⟨x,hx⟩ := hmeet
    have hx' : x ∈ pairSet (restrictColor C p) a b := hs.subset hx
    obtain ⟨R,hr,hy⟩ := exists_block hx' (G.induce C.supp)
    exact Or.inr ⟨a,b,hab,R,hr,fun v =>
      (hq v.val).trans (flip_agree C p a b v (block_agree C hs hr hx hy v))⟩
  · left
    refine DFunLike.ext _ _ fun v => ?_
    have hv : v.val ∉ S := fun h => hmeet ⟨v,h⟩
    change p v.val = q v.val
    simp only [hq, KempePilot.flip, ite_eq_right hv]

lemma lift_move (C : G.ConnectedComponent) (p : G.Coloring (Fin k))
    {s : (G.induce C.supp).Coloring (Fin k)} (h : Move (restrictColor C p) s) :
    ∃ q, Move p q ∧ restrictColor C q = s := by
  obtain ⟨a,b,hab,R,hr,hs⟩ := h
  obtain ⟨x,hy⟩ := hr.inhabited
  have hx' : x.val ∈ pairSet p a b := hr.subset hy
  obtain ⟨S,hS,hx⟩ := exists_block hx' G
  let q : G.Coloring (Fin k) := Coloring.mk (KempePilot.flip p a b S) (flip_proper hS)
  refine ⟨q,⟨a,b,hab,S,hS,fun _ => rfl⟩,DFunLike.ext _ _ fun v => ?_⟩
  exact (flip_agree C p a b v (block_agree C hS hr hx hy v)).trans (hs v).symm

#print axioms KempeMatching.project_move
#print axioms KempeMatching.lift_move
end KempeMatching
