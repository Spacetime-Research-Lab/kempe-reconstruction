module

public import KempeGap

@[expose] public section

/-!
A separate surface statement for the third comparison. Its text uses the
finite sums directly. Only the proof mentions the implementation namespace.
-/

open Equiv Finset
noncomputable section
namespace KempeSpec

theorem comparison {k : ℕ} (hk : 2 ≤ k) {X : Type*} [Fintype X]
    (σ : Perm (Fin k) →* Perm X) (h : X → ℝ) :
    let B := fun p => ∑ a : Fin k, ∑ b : Fin k, (h p - h (σ (swap a b) p)) / 2
    let P := fun p => (∑ g : Perm (Fin k), h (σ g p)) / (Fintype.card (Perm (Fin k)) : ℝ)
    let linear := ∀ p, ∃ u : Fin k → Fin k → ℝ, ∀ g : Perm (Fin k), h (σ g p) = ∑ s, u s (g s)
    ((k : ℝ) * (∑ p, (h p - P p)^2) ≤ ∑ p, h p * B p) ∧
    ((∑ p, h p * B p) = (k : ℝ) * (∑ p, (h p - P p)^2) ↔ linear) ∧
    ((∀ p, B p = (k : ℝ) * (h p - P p)) ↔ linear) := by
  obtain ⟨n,rfl⟩ : ∃ n, k = n+2 := ⟨k-2, by omega⟩
  exact ⟨KempeSlice.action_gap σ h, KempeSlice.action_equality σ h, KempeSlice.action_kernel σ h⟩

#print axioms KempeSpec.comparison
end KempeSpec
