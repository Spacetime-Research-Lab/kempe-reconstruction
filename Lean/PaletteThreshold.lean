module

public import PaletteLower
public import PaletteIndicators

@[expose] public section

/-!
The separating threshold and its invariance under an isomorphism of two
unlabelled state components. No additional colouring or connectivity assumptions.
-/
open SimpleGraph KempePilot KempeModel KempeComparison
open scoped Classical
noncomputable section
namespace KempePalette
variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
variable {k l : ℕ} (A : (graph G k).ConnectedComponent) (D : (graph H l).ConnectedComponent)

theorem threshold_upper {t : ℝ} (ht : (k : ℝ) ≤ t) : Separates (Edge A) t := by
  intro p q hpq
  obtain ⟨v,c,hd⟩ := distinguishes A p q hpq
  refine ⟨k,centered A v c, ht, ?_, centered_eigen A v c, hd⟩
  intro hz
  apply hd
  rw [hz]; rfl

/-- Exact set of separating thresholds, including the endpoint. -/
theorem separates_iff [Nonempty V] (hk : 2 ≤ k) (t : ℝ) :
    Separates (Edge A) t ↔ (k : ℝ) ≤ t :=
  ⟨threshold_lower A hk, threshold_upper A⟩

theorem proposition_2_2 [Nonempty V] (hk : 2 ≤ k) :
    IsLeast {t : ℝ | Separates (Edge A) t} (k : ℝ) := by
  exact ⟨threshold_upper A le_rfl, fun _ ht => threshold_lower A hk ht⟩

/-- A component isomorphism transports separating families in both directions. -/
theorem iso_threshold (e : (graph G k).induce A.supp ≃g (graph H l).induce D.supp)
    (t : ℝ) : Separates (Edge A) t ↔ Separates (Edge D) t :=
  ⟨separates_pullback _ _ e.symm.toEquiv (fun _ _ => e.symm.map_adj_iff.symm),
   separates_pullback _ _ e.toEquiv (fun _ _ => e.map_adj_iff.symm)⟩

theorem palette_eq [Nonempty V] [Nonempty W] (hk : 2 ≤ k) (hl : 2 ≤ l)
    (e : (graph G k).induce A.supp ≃g (graph H l).induce D.supp) : k = l := by
  have hkl := threshold_lower A hk ((iso_threshold A D e _).mpr (threshold_upper D le_rfl))
  have hlk := threshold_lower D hl ((iso_threshold A D e _).mp (threshold_upper A le_rfl))
  exact Nat.cast_injective (R := ℝ) (le_antisymm hkl hlk)

#print axioms KempePalette.separates_iff
#print axioms KempePalette.proposition_2_2
#print axioms KempePalette.iso_threshold
#print axioms KempePalette.palette_eq
end KempePalette
