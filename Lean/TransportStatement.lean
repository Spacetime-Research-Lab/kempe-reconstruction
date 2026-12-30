module

public import TransportBridge

@[expose] public section

/-!
Hexagon 2612.11655v1, Lemma 3.1. The isomorphism is between two individual
unlabelled state components. A colour pair and its connected support are
witnesses to the source move, not data provided by the isomorphism.
-/
open Equiv Finset KempePilot KempeModel KempeComparison
open scoped Classical
noncomputable section
namespace KempeTransport

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
variable {k : ℕ} (A : (graph G k).ConnectedComponent) (U : Region G)
variable (D : (graph H k).ConnectedComponent)
variable (Φ : (graph G k).induce A.supp ≃g (graph H k).induce D.supp)
variable (v : W) (c : Fin k)

omit [Fintype V] [Fintype W] in
lemma indicator_integral (p : State G k A) :
    ∃ z : ℤ, indicator A D Φ v c p = (z : ℝ) := by
  unfold indicator
  split
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

/-- An integer-valued function has integral orbit-mean differences on
every edge if its residual satisfies the three kernels of Lemma 2.1. -/
theorem all_edges (hk : 3 ≤ k) (f : State G k A → ℝ)
    (hi : ∀ p, ∃ z : ℤ, f p = (z : ℝ))
    (ho : OutsideConstant A U (residual A U f))
    (hc : OnCubes A U (residual A U f)) (hl : OnOrbits A U (residual A U f))
    (p q : State G k A) (he : Edge A p q) :
    ∃ z : ℤ, P A U f p - P A U f q = (z : ℝ) := by
  have diff (x y : State G k A) : ∃ z : ℤ, f x - f y = (z : ℝ) := by
    obtain ⟨m,hm⟩ := hi x
    obtain ⟨n,hn⟩ := hi y
    exact ⟨m-n, by rw [Int.cast_sub,hm,hn]⟩
  by_cases h : Inside A U p q
  · obtain ⟨a,b,hab,S,hs,hq⟩ := inside_exists A U h
    have heq (x : V) : q.val x = KempePilot.flip p.val a b S x := by
      rw [← hq]
      exact dir_apply A U a b S p hs x
    obtain ⟨t,ht⟩ := bridge A U f hc hl hab.ne hs heq
    apply integral hk hab.ne _ t
    intro g
    rw [← ht g]
    exact diff _ _
  · have e := ho p q he h
    unfold residual at e
    obtain ⟨z,hz⟩ := diff p q
    exact ⟨z, by linarith only [e,hz]⟩

end KempeTransport

namespace Hexagon
open KempeTransport

/-- Both conclusions of Lemma 3.1 for the component C of G. No spare
colour and no global isomorphism are needed. -/
theorem lemma_3_1 {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) (hk : 3 ≤ k)
    (A : (graph G k).ConnectedComponent) (D : (graph H k).ConnectedComponent)
    (Φ : (graph G k).induce A.supp ≃g (graph H k).induce D.supp)
    (C : G.ConnectedComponent) (v : W) (c : Fin k) :
    let ρ := palette A (Region.component C)
    let f := fun p : A.supp => if (Φ p).val v = c then (1 : ℝ) else 0
    let m := fun p : A.supp =>
      (∑ g : Perm (Fin k), f (ρ g p)) / (Fintype.card (Perm (Fin k)) : ℝ)
    (∀ (p q : A.supp) (a b : Fin k), a ≠ b →
      (∀ S : Set V, Block G (pairSet p.val a b) S → S ⊆ C.supp →
        (∀ x, q.val x = KempePilot.flip p.val a b S x) →
          ∃ t : Fin k → ℝ, ∀ g : Perm (Fin k),
            f (ρ g p) - f (ρ g q) = m p - m q + t (g a) - t (g b))) ∧
    (∀ p q : A.supp, Move p.val q.val → ∃ z : ℤ, m p - m q = (z : ℝ)) := by
  let U := Region.component C
  let F := indicator A D Φ v c
  obtain ⟨ho,hc,hl⟩ := kernels A U F (by omega : 2 ≤ k) _ (indicator_eq A D Φ v c)
  refine ⟨?_, all_edges A U hk F (indicator_integral A D Φ v c) ho hc hl⟩
  intro p q a b hab S hs hu hq
  exact bridge A U F hc hl hab (S := S) (p := p) (q := q) ⟨hs,hu⟩ hq

#print axioms KempeTransport.all_edges
#print axioms Hexagon.lemma_3_1
end Hexagon
