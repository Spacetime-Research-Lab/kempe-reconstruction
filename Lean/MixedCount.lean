module

public import FinishOrder

@[expose] public section

/-! Aggregate component-wise inequalities with strictness retained. -/
open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace KempeMixed

/-- Each target component with chromatic number k contributes at least
one extra vertex whenever its comparison is strict. -/
theorem add_bound {W : Type*} [Finite W] (H : SimpleGraph W)
    [Fintype H.ConnectedComponent] (k : ℕ) (a : H.ConnectedComponent → ℕ)
    (ha : ∀ C, a C ≤ Nat.card C.supp)
    (hs : ∀ C, (H.induce C.supp).chromaticNumber = k → a C < Nat.card C.supp) :
    (∑ C, a C) + Nat.card {C : H.ConnectedComponent //
      (H.induce C.supp).chromaticNumber = k} ≤ Nat.card W := by
  let P := fun C : H.ConnectedComponent => (H.induce C.supp).chromaticNumber = k
  have count : Nat.card {C // P C} = ∑ C, if P C then 1 else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, sum_boole, Nat.cast_id]
  rw [count, ← sum_add_distrib, ← KempeFinish.total H]
  apply sum_le_sum
  intro C _
  by_cases h : P C
  · rw [ite_eq_left h]
    exact hs C h
  · rw [ite_eq_right h, add_zero]
    exact ha C

#print axioms KempeMixed.add_bound
end KempeMixed
