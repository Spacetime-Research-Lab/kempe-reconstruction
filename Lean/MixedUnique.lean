module

public import MixedStatement
public import FinishStatement

@[expose] public section

/-! The one-spare boundary against competitors whose palette size and
chromatic number are both unknown. -/
open SimpleGraph KempePilot KempeFinish
open scoped Classical
noncomputable section
namespace Hexagon
universe u
variable {V : Type u} [Finite V] [Nonempty V]

/-- A spare is needed only on the source to identify the target palette.
The image of an actual move already rules out zero or one target colour. -/
theorem palette_one_side {W : Type*} [Finite W] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k l : ℕ)
    (hg : G.chromaticNumber < k) (e : graph G k ≃g graph H l) : k = l := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨p,d,hd⟩ := (spare_iff G k).mp hg
  obtain ⟨q,⟨hpq,_⟩,_⟩ := unique_neighbor p x d (hd x).symm
  obtain ⟨a,b,hab,_⟩ := (show Move (e p) (e q) from e.map_adj_iff.mpr hpq)
  have hl : 2 ≤ l := by omega
  exact palette_of_component_iso G H k l (spare_two hg) hl
    ((graph G k).connectedComponentMk p) ((graph H l).connectedComponentMk (e p)) (atRoot e p)

/-- The unrestricted comparison, allowing independent vertex universes. -/
theorem unique_of_no_clique {W : Type*} [Finite W] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k l : ℕ)
    (hg : G.chromaticNumber < k) (hc : G.CliqueFree (k-1))
    (e : graph G k ≃g graph H l) : k = l ∧ Nonempty (G ≃g H) := by
  have he := palette_one_side G H k l hg e
  subst l
  obtain ⟨p,_,_⟩ := (spare_iff G k).mp hg
  have hle : H.chromaticNumber ≤ k := chromaticNumber_le_iff_colorable.mpr ⟨e p⟩
  rcases hle.eq_or_lt with hh | hh
  · obtain ⟨⟨s,hs⟩,_⟩ := theorem_7_1_bound G H k (spare_two hg) hg hh ⟨e⟩
    exact False.elim (hc s hs)
  · exact theorem_1_1 G H k k hg hh ⟨e⟩

/-- With exactly one spare, uniqueness against all competitors holds
exactly when the clique number is smaller than the chromatic number. -/
theorem one_spare_unique (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k)
    (hg : G.chromaticNumber = ↑(k-1 : ℕ)) :
    (∀ (W : Type u) [Finite W] [Nonempty W] (H : SimpleGraph W) (l : ℕ),
      Nonempty (graph G k ≃g graph H l) → k = l ∧ Nonempty (G ≃g H)) ↔
    ↑G.cliqueNum < G.chromaticNumber := by
  have h : G.chromaticNumber < k := by rw [hg,Nat.cast_lt]; omega
  constructor
  · intro hu
    have le : (G.cliqueNum : ℕ∞) ≤ G.chromaticNumber := cliqueNum_le_chromaticNumber
    refine lt_of_le_of_ne le fun he => ?_
    have he' : G.cliqueNum = k-1 := Nat.cast_injective (R := ℕ∞) (he.trans hg)
    obtain ⟨W,H,hf,hn,hh,iso⟩ := (theorem_7_1_numeric G k hk h).mpr ⟨he',hg⟩
    obtain ⟨f⟩ := (hu W H k iso).2
    exact (theorem_7_1_bound G H k hk h hh iso).2.2.ne (Nat.card_congr f.toEquiv)
  · rintro hl W _ _ H l ⟨e⟩
    apply unique_of_no_clique G H k l h _ e
    intro s hs
    have hc := hs.isClique.card_le_cliqueNum
    rw [hs.card_eq] at hc
    rw [hg,Nat.cast_lt] at hl
    exact hl.not_ge hc

#print axioms Hexagon.palette_one_side
#print axioms Hexagon.unique_of_no_clique
#print axioms Hexagon.one_spare_unique
end Hexagon
