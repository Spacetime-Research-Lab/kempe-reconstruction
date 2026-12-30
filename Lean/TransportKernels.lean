module

public import TransportAction
public import PaletteIndicators

@[expose] public section

/-!
The simultaneous kernel conditions at the start of Section 3.
We average eigen-equations for translate differences over the palette.
-/
open Equiv Finset KempePilot KempeModel KempeComparison KempeEdges
open scoped Classical
noncomputable section
namespace KempeTransport
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
variable (A : (graph G k).ConnectedComponent) (U : Region G)
variable (f : State G k A → ℝ)

def residual (p : State G k A) := f p - P A U f p

lemma mean_fixed (g : Perm (Fin k)) (p : State G k A) :
    P A U f (palette A U g p) = P A U f p := by
  have h := KempeSlice.center_pull (palette A U) f p g
  exact (sub_right_inj.mp (show f (palette A U g p) - P A U f (palette A U g p) =
    f (palette A U g p) - P A U f p from h.symm))

lemma residual_mean (p : State G k A) : P A U (residual A U f) p = 0 := by
  change (∑ g : Perm (Fin k), residual A U f (palette A U g p)) /
    (Fintype.card (Perm (Fin k)) : ℝ) = 0
  simp only [residual, mean_fixed]
  have hz := KempeSlice.sum_center (KempeSlice.pull (palette A U) f p)
  exact (congrArg (fun x : ℝ => x / (Fintype.card (Perm (Fin k)) : ℝ)) hz).trans (zero_div _)

lemma residual_sum (p : State G k A) :
    residual A U f p = (∑ g : Perm (Fin k), (f p - f (palette A U g p))) /
      (Fintype.card (Perm (Fin k)) : ℝ) := by
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sub_div]
  have hh : (Fintype.card (Perm (Fin k)) : ℝ) * f p /
      (Fintype.card (Perm (Fin k)) : ℝ) = f p := by
    rw [mul_div_assoc, mul_div_cancel₀ _ (KempeSlice.card_ne k)]
  rw [hh]
  rfl

lemma difference_eigen (c : ℝ) (hf : ∀ p, L A f p = (k : ℝ) * (f p - c))
    (g : Perm (Fin k)) (p : State G k A) :
    L A (f - f ∘ palette A U g) p = (k : ℝ) * (f p - f (palette A U g p)) := by
  unfold L
  rw [KempePalette.lap_difference, KempePalette.lap_pullback _ _ _ (local_iff A U g)]
  change L A f p - L A f (palette A U g p) = _
  rw [hf,hf]
  ring

lemma residual_eigen (c : ℝ) (hf : ∀ p, L A f p = (k : ℝ) * (f p - c))
    (p : State G k A) :
    L A (residual A U f) p = (k : ℝ) * residual A U f p := by
  let N := (Fintype.card (Perm (Fin k)) : ℝ)
  calc
    _ = (∑ g : Perm (Fin k), L A (f - f ∘ palette A U g) p) / N := by
      simp only [L, lap, residual_sum, ← sub_div, ← sum_sub_distrib, Pi.sub_apply,
        Function.comp_apply, N]
      simp only [div_eq_mul_inv, ← sum_mul]
      rw [sum_comm]
    _ = _ := by
      simp only [difference_eigen A U f c hf, ← mul_sum]
      rw [residual_sum, ← mul_div_assoc]

/-- These three conclusions concern the same function. -/
theorem kernels (hk : 2 ≤ k) (c : ℝ) (hf : ∀ p, L A f p = (k : ℝ) * (f p - c)) :
    OutsideConstant A U (residual A U f) ∧ OnCubes A U (residual A U f) ∧
      OnOrbits A U (residual A U f) := by
  let h := residual A U f
  have he : L A h = K A U h := by
    funext p
    change L A (residual A U f) p = (k : ℝ) * (residual A U f p - P A U (residual A U f) p)
    rw [residual_eigen A U f c hf, residual_mean, sub_zero]
  obtain ⟨h₁,h₂,h₃,_,_,_,e₁,e₂,e₃⟩ := lemma_2_1 A U h hk
  have hlk : form h (L A h) ≤ form h (K A U h) := le_of_eq (congrArg (form h) he)
  exact ⟨e₁.mp (le_antisymm (hlk.trans (h₃.trans h₂)) h₁),
    e₂.mp (le_antisymm (h₁.trans (hlk.trans h₃)) h₂),
    e₃.mp (le_antisymm (h₂.trans (h₁.trans hlk)) h₃)⟩

variable {W : Type*} [Fintype W] {H : SimpleGraph W}
variable (D : (graph H k).ConnectedComponent)
variable (Φ : (graph G k).induce A.supp ≃g (graph H k).induce D.supp)
variable (v : W) (c : Fin k)

def indicator (p : State G k A) : ℝ := if (Φ p).val v = c then 1 else 0

lemma indicator_eq (p : State G k A) :
    L A (indicator A D Φ v c) p =
      (k : ℝ) * (indicator A D Φ v c p - 1 / (k : ℝ)) := by
  have he := KempePalette.lap_pullback (Edge A) (Edge D) Φ.toEquiv
    (fun _ _ => Φ.map_adj_iff.symm) (KempePalette.centered D v c) p
  have hh := he.trans (KempePalette.centered_eigen D v c (Φ p))
  change lap (Edge A) (fun q => indicator A D Φ v c q - 1 / (k : ℝ)) p = _ at hh
  simp only [lap, sub_sub_sub_cancel_right] at hh
  exact hh

#print axioms KempeTransport.kernels
#print axioms KempeTransport.indicator_eq
end KempeTransport
