module

public import KempeGap

@[expose] public section

/-!
At a zero of the Boolean function, the transposition equation of Lemma 2.1
gives total weight two over ordered pairs of positions. With at least three
positions, some entire row of swaps therefore keeps the function zero.
-/
open Equiv Finset KempeSlice
noncomputable section
namespace KempeCell
variable {k : ℕ} (F : Sn k → ℝ)

theorem pivot (hk : 3 ≤ k) (hb : ∀ g, F g = 0 ∨ F g = 1)
    (hc : InCells F) (hm : avg F = 1 / (k : ℝ)) :
    ∃ g : Sn k, F g = 0 ∧ ∃ r : Fin k, ∀ i : Fin k, F (g * swap r i) = 0 := by
  have hk' : (2 : ℝ) < k := by exact_mod_cast (show 2 < k by omega)
  have hpos : (0 : ℝ) < k := by linarith
  have hz : ∃ g, F g = 0 := by
    by_contra! hn
    have ho (g : Sn k) : F g = 1 := (hb g).resolve_left (hn g)
    have he : avg F = 1 := by
      simp only [avg, ho, sum_const, card_univ, nsmul_eq_mul, mul_one, div_self (card_ne k)]
    have hlt : 1 / (k : ℝ) < 1 := (div_lt_one hpos).mpr (by linarith)
    exact hlt.ne (hm.symm.trans he)
  obtain ⟨g,hg⟩ := hz
  refine ⟨g,hg,?_⟩
  have heq : ∀ u, lap F u = (k : ℝ) * center F u := by
    obtain ⟨n,rfl⟩ : ∃ n, k = n+2 := ⟨k-2, by omega⟩
    exact (transposition_kernel F).mpr hc
  have htotal : (∑ r, ∑ i, F (g * swap r i)) = 2 := by
    have ht := heq g
    simp only [center, Pi.sub_apply, hg, hm, zero_sub, mul_neg, mul_div_cancel₀ _ hpos.ne'] at ht
    simp only [lap, hg, zero_sub, div_eq_mul_inv, ← sum_mul, sum_neg_distrib] at ht
    linarith only [ht]
  by_contra! hn
  have hrow (r : Fin k) : 1 ≤ ∑ i, F (g * swap r i) := by
    obtain ⟨i,hi⟩ := hn r
    have h₁ := (hb _).resolve_left hi
    have h₀ (j : Fin k) (_ : j ∈ univ) : 0 ≤ F (g * swap r j) := by
      rcases hb (g * swap r j) with h | h <;> simp [h]
    exact h₁.symm.le.trans (single_le_sum h₀ (mem_univ i))
  have h := sum_le_sum (s := univ) (fun r _ => hrow r)
  rw [htotal, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  exact hk'.not_ge h

#print axioms KempeCell.pivot
end KempeCell
