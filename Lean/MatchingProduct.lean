module

public import MatchingFactors

@[expose] public section

/-!
The component of states is the full Cartesian product of its factors.
The proof uses the patched walk of Lemma 3.2 to realise all tuples.
-/
open SimpleGraph Equiv KempePilot KempeModel
open scoped Classical
noncomputable section
namespace KempeMatching
variable {V : Type*} {G : SimpleGraph V} {k : ℕ}
variable (A : (graph G k).ConnectedComponent)

abbrev Family := (C : G.ConnectedComponent) → Coordinate A C
def coords (p : State G k A) : Family A := fun C => coord A C p

theorem coords_injective : Function.Injective (coords A) := by
  intro p q h
  refine Subtype.ext (DFunLike.ext _ _ fun x => ?_)
  let C := G.connectedComponentMk x
  exact (coord_eq A C p q).mp (congrFun h C) x rfl

lemma distinct {C B : G.ConnectedComponent} (hne : B ≠ C) {x : V} (hx : x ∈ B.supp) :
    x ∉ C.supp := fun hc => hne (((B.mem_supp_iff x).mp hx).symm.trans
      ((C.mem_supp_iff x).mp hc))

lemma replace_one (C : G.ConnectedComponent) (p q : State G k A) :
    ∃ r : State G k A, coord A C r = coord A C q ∧
      ∀ B, B ≠ C → coord A B r = coord A B p := by
  let U := Region.component C
  have h : KempeComparison.OutsideConstant A U (fun _ => 0) := fun _ _ _ _ => rfl
  have init : KempeDichotomy.Patch U q.val q.val q.val := fun _ => by simp
  obtain ⟨r,hr,_⟩ := KempeDichotomy.patch_walk A U _ h q.val
    (A.reachable_of_mem_supp q.property p.property).some q init
  refine ⟨r,(coord_eq A C r q).mpr ?_, fun B hn => (coord_eq A B r p).mpr ?_⟩
  · intro x hx
    exact (hr x).trans (ite_eq_left (show x ∈ U.carrier from hx))
  · intro x hx
    exact (hr x).trans (ite_eq_right (show x ∉ U.carrier from distinct hn hx))

theorem coords_surjective [Finite V] : Function.Surjective (coords A) := by
  let := Fintype.ofFinite G.ConnectedComponent
  intro z
  have fill (s : Finset G.ConnectedComponent) :
      ∃ p : State G k A, ∀ C ∈ s, coord A C p = z C := by
    induction s using Finset.induction_on with
    | empty => exact ⟨rootState A, by simp⟩
    | @insert C s _ ih =>
      obtain ⟨p,hp⟩ := ih
      obtain ⟨q,hq⟩ := coord_surjective A C (z C)
      obtain ⟨r,hr,ho⟩ := replace_one A C p q
      refine ⟨r,fun B hb => ?_⟩
      by_cases he : B = C
      · subst B; exact hr.trans hq
      · exact (ho B he).trans (hp B ((Finset.mem_insert.mp hb).resolve_left he))
  obtain ⟨p,hp⟩ := fill Finset.univ
  exact ⟨p,funext fun C => hp C (Finset.mem_univ C)⟩

def CartesianEdge (p q : Family A) : Prop :=
  ∃ C, (factorGraph A C).Adj (p C) (q C) ∧ ∀ B, B ≠ C → p B = q B

lemma one_coordinate {p q : State G k A} (h : (graph G k).Adj p.val q.val) :
    CartesianEdge A (coords A p) (coords A q) := by
  obtain ⟨a,b,_,S,hs,hq⟩ := (show Move p.val q.val from h)
  obtain ⟨x,hx⟩ := hs.inhabited
  let C := G.connectedComponentMk x
  have hsub : S ⊆ C.supp := (Region.component C).contains hs hx rfl
  have ho (B : G.ConnectedComponent) (hn : B ≠ C) : coord A B p = coord A B q := by
    apply (coord_eq A B p q).mpr
    intro v hv
    have hout : v ∉ S := fun e => distinct hn hv (hsub e)
    rw [hq, KempePilot.flip, ite_eq_right hout]
  refine ⟨C,?_,ho⟩
  rcases project_edge A C (p := p) (q := q) h with he | he
  · have eq : p = q := coords_injective A (funext fun B => by
      by_cases hb : B = C
      · subst B; exact he
      · exact ho B hb)
    exact False.elim ((show Move p.val q.val from h).ne (congrArg Subtype.val eq))
  · exact he

theorem cartesian_iff (p q : State G k A) :
    (graph G k).Adj p.val q.val ↔ CartesianEdge A (coords A p) (coords A q) := by
  refine ⟨one_coordinate A, ?_⟩
  rintro ⟨C,hc,ho⟩
  obtain ⟨r,hr,he⟩ := lift_edge A C p (y := coord A C q) hc
  obtain ⟨B,_,hout⟩ := one_coordinate A (p := p) (q := r) hr
  have hbc : B = C := by
    by_contra hn
    exact hc.ne ((hout C (Ne.symm hn)).trans he)
  subst B
  have eq : q = r := coords_injective A (funext fun B => by
    by_cases hb : B = C
    · subst B; exact he.symm
    · exact (ho B hb).symm.trans (hout B hb))
  rwa [eq]

def IsProduct : Prop :=
  Function.Bijective (coords A) ∧
    ∀ p q : State G k A, (graph G k).Adj p.val q.val ↔ CartesianEdge A (coords A p) (coords A q)

theorem is_product [Finite V] : IsProduct A :=
  ⟨⟨coords_injective A,coords_surjective A⟩,cartesian_iff A⟩

#print axioms KempeMatching.coords_surjective
#print axioms KempeMatching.cartesian_iff
#print axioms KempeMatching.is_product
end KempeMatching
