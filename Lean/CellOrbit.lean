module

public import CellStatement
public import MatchingStatement

@[expose] public section

/-!
Application at the start of Section 4. The graph hypotheses themselves
give the linear representation and the mean for every orbit indicator.
-/
open Equiv SimpleGraph KempePilot KempeModel KempeMatching KempeTransport
open scoped Classical
noncomputable section
namespace KempeCell
variable {V W : Type*} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
variable (A : (graph G k).ConnectedComponent) (D : (graph H k).ConnectedComponent)
variable (Φ : (graph G k).induce A.supp ≃g (graph H k).induce D.supp)
variable (hk : 3 ≤ k) (hH : H.Connected) (C : G.ConnectedComponent)
include hk hH

lemma responsive (v : W) : Responsive A D Φ C v := by
  intro c hv
  have hfix (w : W) (d : Fin k) :
      KempeDichotomy.Invariant A (Region.component C) (indicator A D Φ w d) := by
    by_contra hn
    have hw := all_colours A D Φ C hk (v := w) (c := d) hn
    exact along_walk A D Φ C hk (hH w v).some hw c hv
  let p := rootState A
  obtain ⟨g,x,_,hx⟩ := changes A hk C p
  let q := palette A (Region.component C) g p
  have he : Φ q = Φ p := by
    refine Subtype.ext (DFunLike.ext _ _ fun w => ?_)
    have h := hfix w ((Φ p).val w) p g
    change (if (Φ q).val w = (Φ p).val w then (1 : ℝ) else 0) =
      (if (Φ p).val w = (Φ p).val w then 1 else 0) at h
    by_contra hn
    simp [hn] at h
  exact hx (congrArg (fun t : State G k A => t.val x) (Φ.injective he).symm)

theorem orbit_data (v : W) (c : Fin k) (p : State G k A) :
    let F := KempeSlice.pull (palette A (Region.component C)) (indicator A D Φ v c) p
    KempeSlice.InCells F ∧ KempeSlice.avg F = 1 / (k : ℝ) := by
  refine ⟨?_, ((Hexagon.lemma_3_2 G H k hk A D Φ C v c).2.1.mpr
    (responsive A D Φ hk hH C v c)).1 p⟩
  have hspan {n : ℕ} (hn : 2 ≤ n) (f : KempeSlice.Sn n → ℝ)
      (h : KempeSlice.InCells (KempeSlice.center f)) : KempeSlice.InCells f := by
    obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
    exact (KempeSlice.center_cells f).mp h
  apply hspan (by omega)
  obtain ⟨u,hu⟩ := (kernels A (Region.component C) (indicator A D Φ v c)
    (by omega) _ (indicator_eq A D Φ v c)).2.2 p
  refine ⟨u, fun g => ?_⟩
  rw [KempeSlice.center_pull]
  exact hu g

end KempeCell

namespace Hexagon

/-- At any base state of a connected pair, the event that the target
vertex has colour c is described by one and only one permutation cell. -/
theorem orbit_cell {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hG : G.Connected) (hH : H.Connected)
    (k : ℕ) (hk : 3 ≤ k) (A : (graph G k).ConnectedComponent)
    (D : (graph H k).ConnectedComponent)
    (Φ : (graph G k).induce A.supp ≃g (graph H k).induce D.supp)
    (v : W) (c : Fin k) (p : A.supp) :
    ∃! a : Fin k × Fin k, ∀ g : Perm (Fin k),
      (Φ (palette A (Region.whole G) g p)).val v = c ↔ g a.1 = a.2 := by
  obtain ⟨x⟩ := hG.nonempty
  let C := G.connectedComponentMk x
  have hU : Region.component C = Region.whole G := by
    have he : C.supp = Set.univ := Set.eq_univ_of_forall fun y => ConnectedComponent.sound (hG y x)
    unfold Region.component Region.whole
    congr 1
  rw [← hU]
  let F := KempeSlice.pull (palette A (Region.component C)) (indicator A D Φ v c) p
  have hb (g) : F g = 0 ∨ F g = 1 := by
    unfold F KempeSlice.pull indicator
    split <;> simp
  obtain ⟨hc,hm⟩ := KempeCell.orbit_data A D Φ hk hH C v c p
  obtain ⟨a,ha,unique⟩ := lemma_4_1 k hk F hb hc hm
  refine ⟨a,fun g => ?_,fun b h => unique b (fun g => ?_)⟩
  · have he := ha g
    unfold F KempeSlice.pull indicator at he
    by_cases hy : g a.1 = a.2 <;> simp [hy] at he ⊢ <;> exact he
  · unfold F KempeSlice.pull indicator
    simp only [h g]

#print axioms KempeCell.orbit_data
#print axioms Hexagon.orbit_cell
end Hexagon
