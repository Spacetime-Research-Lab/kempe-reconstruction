module

public import KempePilot

@[expose] public section

/-! Every triangle of Kempe moves changes a single common vertex.
The third edge of the triangle need not be marked. -/
open SimpleGraph KempePilot
open scoped Classical
noncomputable section
namespace KempeMark
variable {V : Type*} {G : SimpleGraph V} {k : ℕ}
variable {p q r : G.Coloring (Fin k)} {u : V}

def Single (p q : G.Coloring (Fin k)) (u : V) : Prop :=
  q u ≠ p u ∧ ∀ x, x ≠ u → q x = p x

lemma block_single {T S : Set V} (h : Block G T S) (hu : u ∈ S)
    (iso : ∀ v, G.Adj u v → v ∈ S → False) : ∀ v, v ∈ S → v = u := by
  obtain ⟨C,rfl⟩ := h
  obtain ⟨x,hx,rfl⟩ := hu
  rintro _ ⟨y,hy,rfl⟩
  have w := (C.reachable_of_mem_supp hx hy).some
  cases w with
  | nil => rfl
  | cons e _ => exact (iso _ e ⟨_,C.mem_supp_of_adj_mem_supp hx e,rfl⟩).elim

lemma triangle_colours (h : Move p q) (g : Move p r) (e : Move q r)
    (hu : q u ≠ p u) : r u ≠ p u ∧ r u ≠ q u := by
  constructor
  · intro he
    exact g.ne ((unique_neighbor q u (p u) hu.symm).unique ⟨h.symm,rfl⟩ ⟨e,he⟩)
  · intro he
    exact e.ne ((unique_neighbor p u (q u) hu).unique ⟨h,rfl⟩ ⟨g,he⟩)

theorem triangle (h : Move p q) (g : Move p r) (e : Move q r) (hu : q u ≠ p u) :
    Single p q u ∧ Single p r u := by
  obtain ⟨hr,hrq⟩ := triangle_colours h g e hu
  obtain ⟨S,hS,hus,hq⟩ := normalize_move h u (q u) hu rfl
  obtain ⟨T,hT,_,ht⟩ := normalize_move g u (r u) hr rfl
  have iso (v : V) (a : G.Adj u v) (hv : v ∈ S) : False := by
    have hc : p v = q u := (show p v = p u ∨ p v = q u from hS.subset hv).resolve_left
      (p.valid a).symm
    have hvq : q v ≠ p v := by
      rw [hq v]
      simp [KempePilot.flip,hv,hc,hu.symm]
    have hvr := (triangle_colours h g e hvq).1
    have hvt : v ∈ T := by
      by_contra hn
      exact hvr (by rw [ht v]; simp [KempePilot.flip,hn])
    have hc' : p v = r u := (show p v = p u ∨ p v = r u from hT.subset hvt).resolve_left
      (p.valid a).symm
    exact hrq (hc'.symm.trans hc)
  have fix (x : V) (hx : x ≠ u) : q x = p x := by
    have hn : x ∉ S := fun hs => hx (block_single hS hus iso x hs)
    rw [hq x]
    simp [KempePilot.flip,hn]
  refine ⟨⟨hu,fix⟩,hr,?_⟩
  intro x hx
  by_contra hne
  exact (triangle_colours g h e.symm hne).1 (fix x hx)

#print axioms KempeMark.block_single
#print axioms KempeMark.triangle
end KempeMark
