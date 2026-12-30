module

public import KempeGap

@[expose] public section

/-!
If a zero assignment stays zero after swapping a fixed pivot with
any other row, elementary row and column shifts give Boolean coefficients.
This avoids selecting shortest paths for signed edge weights.
-/
open Equiv Finset KempeSlice
noncomputable section
namespace KempeCell
variable {k : ℕ}

def weight (u : Fin k → Fin k → ℝ) (g : Sn k) (r i j : Fin k) : ℝ :=
  (u i j - u r j) - (u i (g i) - u r (g i))

variable (F : Sn k → ℝ) (u : Fin k → Fin k → ℝ)
variable (hu : ∀ g, F g = ∑ i, u i (g i))
include hu

theorem preserve (g : Sn k) (hg : F g = 0) (r : Fin k) (h : Sn k) :
    F h = ∑ i, weight u g r i (h i) := by
  rw [hu] at hg
  simp only [weight, sum_sub_distrib, Equiv.sum_comp h, Equiv.sum_comp g, hg, hu h]
  ring

/-- For each entry outside the pivot row and the zero assignment,
move its column to the pivot, then exchange that row with the pivot. -/
theorem boolean_weights (hb : ∀ h, F h = 0 ∨ F h = 1)
    (g : Sn k) (r : Fin k) (hr : ∀ t, F (g * swap r t) = 0) (i j : Fin k) :
    weight u g r i j = 0 ∨ weight u g r i j = 1 := by
  by_cases hir : i = r
  · subst i; left; simp [weight]
  by_cases hij : g i = j
  · subst j; left; simp [weight]
  let h := g * swap r (g.symm j)
  have hi : h i = g i := by
    have hn : i ≠ g.symm j := fun e => hij (by rw [e, g.apply_symm_apply])
    exact congrArg g (swap_apply_of_ne_of_ne hir hn)
  have hrow : h r = j := by simp [h]
  have hz : F h = 0 := hr _
  have he := transposition_diff u h i r
  rw [← hu h, ← hu (h * swap i r), hz, hi, hrow] at he
  have ew : weight u g r i j = F (h * swap i r) := by
    unfold weight
    linarith only [he]
  rw [ew]
  exact hb _

/-- The sum of all entries in any representation is k times the mean.
Use the already checked Laplacian identity on the cell span. -/
theorem total (hk : 2 ≤ k) (hm : avg F = 1 / (k : ℝ)) :
    ∑ i, ∑ j, u i j = 1 := by
  obtain ⟨n,rfl⟩ : ∃ n, k = n+2 := ⟨k-2,by omega⟩
  have hi : InCells F := ⟨u,hu⟩
  have h := (transposition_kernel F).mpr hi 1
  have hc : ((n+2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : lap F 1 = ((n+2 : ℕ) : ℝ) * F 1 - ∑ i, ∑ j, u i j := by
    simp only [lap, hu, transposition_diff]
    rw [symmetrize_sum (fun a b => u a ((1 : Sn (n+2)) a) - u a ((1 : Sn (n+2)) b))]
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Perm.one_apply, mul_sum]
  rw [hsum,center,Pi.sub_apply,hm,mul_sub,mul_one_div_cancel hc] at h
  linarith only [h]

#print axioms KempeCell.preserve
#print axioms KempeCell.boolean_weights
#print axioms KempeCell.total
end KempeCell
