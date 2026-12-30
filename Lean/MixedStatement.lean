module

public import MixedNecessary
public import ExtendStatement

@[expose] public section

/-! Proposed Theorem 7.1. The target has no spare. All edges are
unlabelled. Neither the originals nor their state graphs need be connected. -/
open SimpleGraph KempePilot KempeMixed
open scoped Classical
noncomputable section
namespace Hexagon
universe u
variable {V : Type u} [Finite V] [Nonempty V]

/-- Exact criterion for a presentation without a spare colour. -/
theorem theorem_7_1 (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k)
    (hg : G.chromaticNumber < k) :
    (∃ (W : Type u) (H : SimpleGraph W), Finite W ∧ Nonempty W ∧
      H.chromaticNumber = k ∧ Nonempty (graph G k ≃g graph H k)) ↔
      ∃ t, G.IsNClique (k-1) t := by
  rw [← clique_iff]
  constructor
  · rintro ⟨W,H,hf,hn,hh,⟨e⟩⟩
    exact (necessity hk hg hh e).1
  · intro hc
    obtain ⟨H,hh,he⟩ := KempeMixed.extend G k 1 hk hc hg (by decide)
    exact ⟨_,H,inferInstance,inferInstance,hh,he⟩

/-- Invariant form of the criterion using mathlib's clique number. -/
theorem theorem_7_1_numeric (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k)
    (hg : G.chromaticNumber < k) :
    (∃ (W : Type u) (H : SimpleGraph W), Finite W ∧ Nonempty W ∧
      H.chromaticNumber = k ∧ Nonempty (graph G k ≃g graph H k)) ↔
      G.cliqueNum = k-1 ∧ G.chromaticNumber = ↑(k-1 : ℕ) :=
  (theorem_7_1 G k hk hg).trans (clique_iff.symm.trans (numeric_iff hk hg))

/-- Exact attainable orders, with the target order quantified independently. -/
theorem theorem_7_1_orders (G : SimpleGraph V) (k n : ℕ) (hk : 2 ≤ k)
    (hg : G.chromaticNumber < k) :
    (∃ (W : Type u) (H : SimpleGraph W), Finite W ∧ Nonempty W ∧ Nat.card W = n ∧
      H.chromaticNumber = k ∧ Nonempty (graph G k ≃g graph H k)) ↔
      (∃ t, G.IsNClique (k-1) t) ∧ Nat.card V < n := by
  rw [← clique_iff]
  constructor
  · rintro ⟨W,H,hf,hn,rfl,hh,⟨e⟩⟩
    obtain ⟨hc,_,hlt⟩ := necessity hk hg hh e
    exact ⟨hc,hlt⟩
  · rintro ⟨hc,hlt⟩
    obtain ⟨H,hh,he⟩ := KempeMixed.extend G k (n - Nat.card V) hk hc hg (by omega)
    refine ⟨_,H,inferInstance,inferInstance,?_,hh,he⟩
    rw [Nat.card_sum,Nat.card_fin]
    omega

/-- Every target component of full chromatic number costs at least one
extra vertex. This implication is universe-polymorphic in both originals. -/
theorem theorem_7_1_bound {W : Type*} [Finite W] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) (hk : 2 ≤ k)
    (hg : G.chromaticNumber < k) (hh : H.chromaticNumber = k)
    (iso : Nonempty (graph G k ≃g graph H k)) :
    (∃ t, G.IsNClique (k-1) t) ∧
    Nat.card V + Nat.card {C : H.ConnectedComponent //
      (H.induce C.supp).chromaticNumber = k} ≤ Nat.card W ∧ Nat.card V < Nat.card W := by
  obtain ⟨e⟩ := iso
  obtain ⟨hc,hb⟩ := necessity hk hg hh e
  exact ⟨clique_iff.mp hc,hb⟩

#print axioms Hexagon.theorem_7_1
#print axioms Hexagon.theorem_7_1_numeric
#print axioms Hexagon.theorem_7_1_orders
#print axioms Hexagon.theorem_7_1_bound
end Hexagon
