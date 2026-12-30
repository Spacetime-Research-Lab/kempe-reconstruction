module

public import KempePilot
public import KempeEdges
public import KempeModel

@[expose] public section

/-!
Hexagon 2612.11655v1, Proposition 2.2, upper bound.
Reuse the full-graph indicator identity from the pilot on a single component.
-/

open SimpleGraph Finset KempePilot KempeModel KempeEdges
open scoped Classical Matrix
noncomputable section
namespace KempePalette

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}
variable (A : (graph G k).ConnectedComponent)

/-- Every full-graph neighbour is in the same component. Thus restricting
a function to the component and subtracting a constant preserves its
Laplacian there. -/
theorem component_lap [Fintype V] (w : G.Coloring (Fin k) → ℝ) (r : ℝ) (p : State G k A) :
    lap (fun x y : State G k A => Move x.val y.val) (fun x => w x.val - r) p =
      ((graph G k).lapMatrix ℝ *ᵥ w) p.val := by
  rw [SimpleGraph.lapMatrix_mulVec_apply']
  unfold lap
  refine sum_bij (fun q _ => q.val) ?_ ?_ ?_ ?_
  · intro q h
    exact (mem_neighborFinset _ _ _).mpr (mem_filter.mp h).2
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro q h
    have ha := (mem_neighborFinset _ _ _).mp h
    have hq := A.mem_supp_of_adj_mem_supp p.property ha
    exact ⟨⟨q,hq⟩, mem_filter.mpr ⟨mem_univ _,ha⟩, rfl⟩
  · intro q _
    exact sub_sub_sub_cancel_right _ _ _

def centered (v : V) (c : Fin k) (p : State G k A) : ℝ :=
  (if p.val v = c then 1 else 0) - 1 / (k : ℝ)

theorem centered_eigen [Fintype V] (v : V) (c : Fin k) (p : State G k A) :
    lap (fun x y : State G k A => Move x.val y.val) (centered A v c) p =
      (k : ℝ) * centered A v c p := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_le c.val |>.trans_lt c.isLt))
  have h := component_lap A (fun q => if q v = c then 1 else 0) (1 / (k : ℝ)) p
  have hi := indicator_laplacian p.val v c
  rw [SimpleGraph.lapMatrix_mulVec_apply'] at hi h
  have he := h.trans hi
  unfold centered
  rw [mul_sub, mul_div_cancel₀ _ hk]
  exact he

theorem distinguishes (p q : State G k A) (hne : p ≠ q) :
    ∃ v c, centered A v c p ≠ centered A v c q := by
  have hd : ∃ v, p.val v ≠ q.val v := by
    by_contra! he
    exact hne (Subtype.ext (DFunLike.ext _ _ he))
  obtain ⟨v,hv⟩ := hd
  exact ⟨v,p.val v,by simp [centered,Ne.symm hv]⟩

#print axioms KempePalette.component_lap
#print axioms KempePalette.centered_eigen
#print axioms KempePalette.distinguishes
end KempePalette
