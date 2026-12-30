module

public import CellPivot
public import CellWeights

@[expose] public section

/-!
Hexagon 2612.11655v1, Lemma 4.1. At least three symbols are in scope
in Section 4. In this range the ordered pair of labels is also unique.
-/
open Equiv Finset KempeSlice
noncomputable section
namespace KempeCell
variable {k : ℕ}

/-- A Boolean array of total weight one has a single occupied entry. -/
lemma unit_entry {I : Type*} [Fintype I] (w : I → ℝ)
    (hb : ∀ i, w i = 0 ∨ w i = 1) (hs : ∑ i, w i = 1) :
    ∃ a, w a = 1 ∧ ∀ b, b ≠ a → w b = 0 := by
  classical
  have he : ∃ i, w i = 1 := by
    by_contra! hn
    have hz (i) := (hb i).resolve_right (hn i)
    simp [hz] at hs
  obtain ⟨a,ha⟩ := he
  have hz : ∑ i ∈ univ.erase a, w i = 0 := by
    have h := sum_erase_add univ w (mem_univ a)
    rw [hs, ha] at h
    linarith only [h]
  have hp (i) (_ : i ∈ univ.erase a) : 0 ≤ w i := by
    rcases hb i with h | h <;> simp [h]
  exact ⟨a,ha,fun b h => (sum_eq_zero_iff_of_nonneg hp).mp hz b
    (mem_erase.mpr ⟨h,mem_univ b⟩)⟩

theorem single (F : Sn k → ℝ) (hk : 3 ≤ k)
    (hb : ∀ g, F g = 0 ∨ F g = 1) (hc : InCells F) (hm : avg F = 1 / (k : ℝ)) :
    ∃ a : Fin k × Fin k, F = cell a := by
  obtain ⟨g,hg,r,hr⟩ := pivot F hk hb hc hm
  obtain ⟨u,hu⟩ := hc
  let w := weight u g r
  have hw : ∀ h : Sn k, F h = ∑ i, w i (h i) := preserve F u hu g hg r
  have hsum : ∑ a : Fin k × Fin k, w a.1 a.2 = 1 := by
    rw [Fintype.sum_prod_type]
    exact total F w hw (by omega) hm
  obtain ⟨a,ha,ho⟩ := unit_entry (fun x : Fin k × Fin k => w x.1 x.2)
    (fun x => boolean_weights F u hu hb g r hr x.1 x.2) hsum
  refine ⟨a,funext fun h => ?_⟩
  rw [hw, sum_eq_single a.1]
  · by_cases he : h a.1 = a.2
    · rw [he, ha]; simp [cell, he]
    · have hn : (a.1,h a.1) ≠ a := fun e => he (congrArg Prod.snd e)
      exact (ho _ hn).trans (by simp [cell,he])
  · exact fun b _ hn => ho (b,h b) (fun e => hn (congrArg Prod.fst e))
  · simp

lemma third (hk : 3 ≤ k) (a b : Fin k) : ∃ c, a ≠ c ∧ b ≠ c := by
  by_contra! h
  have sub : (univ : Finset (Fin k)) ⊆ {a,b} := by
    intro c _
    by_cases he : a = c
    · exact mem_insert.mpr (Or.inl he.symm)
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (h c he).symm))
  have hcard := card_le_card sub
  rw [card_univ, Fintype.card_fin] at hcard
  have hle := card_insert_le a ({b} : Finset (Fin k))
  rw [card_singleton] at hle
  omega

theorem cell_injective (hk : 3 ≤ k) :
    Function.Injective (cell (k := k)) := by
  rintro ⟨i,j⟩ ⟨s,t⟩ he
  have agrees (g : Sn k) (h : g i = j) : g s = t := by
    by_contra hn
    have hval := congrFun he g
    simp [cell,h,hn] at hval
  let g : Sn k := swap i j
  have hg : g i = j := swap_apply_left _ _
  have hst := agrees g hg
  have his : i = s := by
    by_contra hn
    obtain ⟨b,hib,hsb⟩ := third hk i s
    have h := agrees (g * swap s b) (by rw [Perm.mul_apply,swap_apply_of_ne_of_ne hn hib,hg])
    rw [Perm.mul_apply,swap_apply_left] at h
    exact hsb (g.injective (hst.trans h.symm))
  subst s
  exact Prod.ext rfl (hg.symm.trans hst)

end KempeCell

namespace Hexagon

/-- A Boolean linear assignment statistic of mean 1/k is one cell.
The same pair works for every permutation. -/
theorem lemma_4_1 (k : ℕ) (hk : 3 ≤ k) (F : Perm (Fin k) → ℝ)
    (hb : ∀ g, F g = 0 ∨ F g = 1)
    (hc : ∃ u : Fin k → Fin k → ℝ, ∀ g, F g = ∑ s, u s (g s))
    (hm : (∑ g, F g) / (Fintype.card (Perm (Fin k)) : ℝ) = 1 / (k : ℝ)) :
    ∃! a : Fin k × Fin k, ∀ g, F g = if g a.1 = a.2 then 1 else 0 := by
  obtain ⟨a,ha⟩ := KempeCell.single F hk hb hc hm
  refine ⟨a,congrFun ha,fun b h => ?_⟩
  exact KempeCell.cell_injective hk ((funext h).symm.trans ha)

#print axioms KempeCell.single
#print axioms KempeCell.cell_injective
#print axioms Hexagon.lemma_4_1
end Hexagon
