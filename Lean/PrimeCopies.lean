module

public import MatchingStatement

@[expose] public section

/-!
Two disjoint copies, with the Boolean tag identifying the copy.
A two-colour block on one side is exactly the tagged original block.
-/
open SimpleGraph Equiv KempePilot KempeModel KempeMatching
open scoped Classical
noncomputable section
namespace KempePrime
variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

def twice (G : SimpleGraph V) : SimpleGraph (Bool × V) where
  Adj x y := x.1 = y.1 ∧ G.Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

abbrev Paint (G : SimpleGraph V) (k : ℕ) := G.Coloring (Fin k)

def side (p : Paint (twice G) k) (i : Bool) : Paint G k :=
  Coloring.mk (fun x => p (i,x)) (fun e => p.valid ⟨rfl,e⟩)

lemma side_apply (p : Paint (twice G) k) (i : Bool) (x : V) :
    side p i x = p (i,x) := rfl

lemma tagged_block (p : Paint (twice G) k) (i : Bool) {a b : Fin k} {S : Set V}
    (hs : Block G (pairSet (side p i) a b) S) :
    Block (twice G) (pairSet p a b) (Prod.mk i '' S) := by
  obtain ⟨x,hx⟩ := hs.inhabited
  have hx' : (i,x) ∈ pairSet p a b := hs.subset hx
  obtain ⟨R,hr,hR⟩ := exists_block hx' (twice G)
  have h₁ : Prod.mk i '' S ⊆ R := by
    have along {u v : pairSet (side p i) a b}
        (w : (G.induce (pairSet (side p i) a b)).Walk u v)
        (hu : (i,u.val) ∈ R) : (i,v.val) ∈ R := by
      induction w with
      | nil => exact hu
      | @cons u y v e _ ih => exact ih (hr.closed hu y.property ⟨rfl,e⟩)
    obtain ⟨C,rfl⟩ := hs
    obtain ⟨u,hu,rfl⟩ := hx
    rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact along (C.reachable_of_mem_supp hu hv).some hR
  have h₂ : R ⊆ Prod.mk i '' S := by
    have step {u v : pairSet p a b} (hu : u.val ∈ Prod.mk i '' S)
        (e : ((twice G).induce (pairSet p a b)).Adj u v) : v.val ∈ Prod.mk i '' S := by
      obtain ⟨⟨j,z⟩,h⟩ := u
      obtain ⟨⟨l,y⟩,h'⟩ := v
      change j = l ∧ G.Adj z y at e
      obtain ⟨rfl,exy⟩ := e
      change (j,z) ∈ Prod.mk i '' S at hu
      obtain ⟨t,ht,htz⟩ := hu
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj htz
      exact ⟨y,hs.closed ht h' exy,rfl⟩
    have along {u v : pairSet p a b} (w : ((twice G).induce (pairSet p a b)).Walk u v)
        (hu : u.val ∈ Prod.mk i '' S) : v.val ∈ Prod.mk i '' S := by
      induction w with
      | nil => exact hu
      | cons e _ ih => exact ih (step hu e)
    obtain ⟨C,rfl⟩ := hr
    obtain ⟨u,hu,he⟩ := hR
    rintro _ ⟨v,hv,rfl⟩
    exact along (C.reachable_of_mem_supp hu hv).some ⟨x,hx,he.symm⟩
  rw [Set.Subset.antisymm h₁ h₂]
  exact hr

lemma project_twice {p q : Paint (twice G) k} (h : Move p q) :
    ∃ i, Move (side p i) (side q i) ∧ side p (!i) = side q (!i) := by
  obtain ⟨a,b,hab,R,hr,hq⟩ := h
  obtain ⟨⟨i,x⟩,hx⟩ := hr.inhabited
  have hx' : x ∈ pairSet (side p i) a b := hr.subset hx
  obtain ⟨S,hs,hxs⟩ := exists_block hx' G
  have he := hr.unique (tagged_block p i hs) hx ⟨x,hxs,rfl⟩
  subst R
  refine ⟨i,⟨a,b,hab,S,hs,?_⟩,DFunLike.ext _ _ fun v => ?_⟩
  · intro v
    simp [side_apply,hq,KempePilot.flip]
  · simp [side_apply,hq,KempePilot.flip]

lemma lift_twice {p q : Paint (twice G) k} (i : Bool) (h : Move (side p i) (side q i))
    (ho : side p (!i) = side q (!i)) : Move p q := by
  obtain ⟨a,b,hab,S,hs,hq⟩ := h
  refine ⟨a,b,hab,_,tagged_block p i hs,?_⟩
  rintro ⟨j,x⟩
  by_cases he : j = i
  · subst j
    simpa [KempePilot.flip,side_apply] using hq x
  · have hj : j = !i := by cases i <;> cases j <;> first | rfl | exact (he rfl).elim
    subst j
    simpa [KempePilot.flip,side_apply] using (DFunLike.congr_fun ho x).symm

theorem move_iff (p q : Paint (twice G) k) :
    Move p q ↔ (Move (side p false) (side q false) ∧ side p true = side q true) ∨
      (Move (side p true) (side q true) ∧ side p false = side q false) := by
  constructor
  · intro h
    obtain ⟨i,h₁,h₂⟩ := project_twice h
    cases i
    · exact Or.inl ⟨h₁,h₂⟩
    · exact Or.inr ⟨h₁,h₂⟩
  · rintro (⟨h,e⟩ | ⟨h,e⟩)
    · exact lift_twice false h e
    · exact lift_twice true h e

#print axioms KempePrime.tagged_block
#print axioms KempePrime.move_iff
end KempePrime
