module

public import CellStatement

@[expose] public section

/-!
Two prescribed images, transport of a cell label, and the two ways to
partition a symmetric group into single cells.
-/
open Equiv
noncomputable section
namespace KempePair
variable {k : ℕ}

lemma prescribe {s t i j : Fin k} (h : s ≠ t) (e : i ≠ j) :
    ∃ g : Perm (Fin k), g s = i ∧ g t = j := by
  let f : Perm (Fin k) := swap s i
  have hs : f s = i := swap_apply_left _ _
  have hn : i ≠ f t := fun he => h (f.injective (hs.trans he))
  refine ⟨swap (f t) j * f, ?_, ?_⟩
  · rw [Perm.mul_apply, hs, swap_apply_of_ne_of_ne hn e]
  · rw [Perm.mul_apply, swap_apply_left]

/-- The union of a cell with its right translate determines its image label. -/
theorem carry_cell (hk : 3 ≤ k) (τ : Perm (Fin k)) {s j t l : Fin k}
    (h : ∀ g : Perm (Fin k), (g s = j ∨ g (τ s) = j) ↔ (g t = l ∨ g (τ t) = l)) :
    j = l := by
  by_contra hn
  obtain ⟨x,hsx,htx⟩ := KempeCell.third hk s (τ s)
  obtain ⟨y,hsy,hxy⟩ := KempeCell.third hk s x
  obtain ⟨g,hg,hy⟩ := prescribe hsy hn
  obtain ⟨f,hf,hy'⟩ := prescribe hxy hn
  have right : f t = l ∨ f (τ t) = l := by
    rcases (h g).mp (Or.inl hg) with he | he
    · exact Or.inl ((congrArg f (g.injective (he.trans hy.symm))).trans hy')
    · exact Or.inr ((congrArg f (g.injective (he.trans hy.symm))).trans hy')
  rcases (h f).mpr right with he | he
  · exact hsx (f.injective (he.trans hf.symm))
  · exact htx (f.injective (he.trans hf.symm))

theorem cell_forms (z : Perm (Fin k) → Fin k) (S J : Fin k → Fin k)
    (h : ∀ c g, z g = c ↔ g (S c) = J c) :
    (Function.Injective J ∧ ∃ s, ∀ c, S c = s) ∨
      ((∃ j, ∀ c, J c = j) ∧ Function.Injective S) := by
  have same (c d) (hs : S c = S d) (hj : J c = J d) : c = d := by
    let g : Perm (Fin k) := swap (S c) (J c)
    have he : g (S c) = J c := swap_apply_left _ _
    exact ((h c g).mpr he).symm.trans ((h d g).mpr (by rw [← hs, ← hj]; exact he))
  have align (c d) (hs : S c ≠ S d) : J c = J d := by
    by_contra hj
    obtain ⟨g,hc,hd⟩ := prescribe hs hj
    exact hs (congrArg S (((h c g).mpr hc).symm.trans ((h d g).mpr hd)))
  let a := z 1
  by_cases hall : ∀ c, S c = S a
  · exact Or.inl ⟨fun c d hj => same c d ((hall c).trans (hall d).symm) hj, S a, hall⟩
  push Not at hall
  obtain ⟨b,hb⟩ := hall
  have fixed (c) : J c = J a := by
    by_cases hc : S c = S a
    · exact (align c b (fun e => hb (e.symm.trans hc))).trans (align b a hb)
    · exact align c a hc
  exact Or.inr ⟨⟨J a,fixed⟩,fun c d hs => same c d hs ((fixed c).trans (fixed d).symm)⟩

lemma separate {s t : Fin k} (h : s ≠ t) (π ρ : Perm (Fin k))
    (hp : ∀ g : Perm (Fin k), π (g s) ≠ ρ (g t)) : π = ρ := by
  refine Equiv.ext fun i => ?_
  by_contra hn
  have hi : i ≠ ρ.symm (π i) := by
    intro e
    exact hn ((ρ.apply_symm_apply (π i)).symm.trans (congrArg ρ e.symm))
  obtain ⟨g,hg,ht⟩ := prescribe h hi
  exact hp g (by rw [hg,ht,ρ.apply_symm_apply])

#print axioms KempePair.prescribe
#print axioms KempePair.carry_cell
#print axioms KempePair.cell_forms
#print axioms KempePair.separate
end KempePair
