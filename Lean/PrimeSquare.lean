module

public import PrimeBox
public import PrimeCopies

@[expose] public section

/-!
The square of the chosen state component occurs as an entire state
component over the disjoint union, even for disconnected state graphs.
-/
open SimpleGraph Equiv KempePilot KempeModel KempeMatching
open scoped Classical
noncomputable section
namespace KempePrime
variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

def combine (p q : Paint G k) : Paint (twice G) k :=
  Coloring.mk (fun z => if z.1 then q z.2 else p z.2) (by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨h,e⟩
    change i = j at h
    subst j
    cases i
    · exact p.valid e
    · exact q.valid e)

lemma side₀ (p q : Paint G k) : side (combine p q) false = p :=
  DFunLike.ext _ _ fun _ => rfl

lemma side₁ (p q : Paint G k) : side (combine p q) true = q :=
  DFunLike.ext _ _ fun _ => rfl

lemma combine_sides (p : Paint (twice G) k) :
    combine (side p false) (side p true) = p := by
  refine DFunLike.ext _ _ ?_
  rintro ⟨i,x⟩
  cases i <;> rfl

lemma combine_adj (p q r s : Paint G k) :
    Move (combine p q) (combine r s) ↔ (Move p r ∧ q = s) ∨ (Move q s ∧ p = r) := by
  rw [move_iff,side₀,side₀,side₁,side₁]

lemma combine_reach {p q r s : Paint G k} (h : (graph G k).Reachable p r)
    (h' : (graph G k).Reachable q s) :
    (graph (twice G) k).Reachable (combine p q) (combine r s) := by
  let left : graph G k →g graph (twice G) k :=
    ⟨fun t => combine t q, fun {x y} e => (combine_adj x q y q).mpr (Or.inl ⟨e,rfl⟩)⟩
  let right : graph G k →g graph (twice G) k :=
    ⟨combine r, fun {x y} e => (combine_adj r x r y).mpr (Or.inr ⟨e,rfl⟩)⟩
  exact (h.map left).trans (h'.map right)

lemma project_reach {p q : Paint (twice G) k} (w : (graph (twice G) k).Walk p q) (i : Bool) :
    (graph G k).Reachable (side p i) (side q i) := by
  induction w with
  | nil => exact .rfl
  | @cons x y _ e _ ih =>
    have he : side x i = side y i ∨ (graph G k).Adj (side x i) (side y i) := by
      rcases (move_iff x y).mp e with ⟨h,t⟩ | ⟨h,t⟩ <;> cases i
      · exact Or.inr h
      · exact Or.inl t
      · exact Or.inl t
      · exact Or.inr h
    rcases he with he | he
    · rw [he]; exact ih
    · exact he.reachable.trans ih

variable (A : (graph G k).ConnectedComponent)

def square : (graph (twice G) k).ConnectedComponent :=
  (graph (twice G) k).connectedComponentMk (combine (rootState A).val (rootState A).val)

abbrev piece := (graph G k).induce A.supp
abbrev PairState := State G k A × State G k A

def pack (p : PairState A) : State (twice G) k (square A) :=
  ⟨combine p.1.val p.2.val, ConnectedComponent.sound (combine_reach
    (A.reachable_of_mem_supp p.1.property (rootState A).property)
    (A.reachable_of_mem_supp p.2.property (rootState A).property))⟩

lemma side_mem (p : State (twice G) k (square A)) (i : Bool) : side p.val i ∈ A.supp := by
  have hr : (graph (twice G) k).Reachable p.val
      (combine (rootState A).val (rootState A).val) := ConnectedComponent.exact p.property
  have he := ConnectedComponent.sound (project_reach hr.some i)
  cases i
  · rw [side₀] at he
    exact he.trans (rootState A).property
  · rw [side₁] at he
    exact he.trans (rootState A).property

def unpack (p : State (twice G) k (square A)) : PairState A :=
  (⟨_,side_mem A p false⟩,⟨_,side_mem A p true⟩)

def squareIso : box (piece A) (piece A) ≃g piece (square A) where
  toEquiv := ⟨pack A,unpack A,
    fun _ => Prod.ext (Subtype.ext (side₀ _ _)) (Subtype.ext (side₁ _ _)),
    fun p => Subtype.ext (combine_sides p.val)⟩
  map_rel_iff' := by
    intro p q
    change Move (combine p.1.val p.2.val) (combine q.1.val q.2.val) ↔
      (Move p.1.val q.1.val ∧ p.2 = q.2) ∨ (Move p.2.val q.2.val ∧ p.1 = q.1)
    rw [combine_adj, Subtype.val_inj, Subtype.val_inj]

#print axioms KempePrime.combine_reach
#print axioms KempePrime.squareIso
end KempePrime
