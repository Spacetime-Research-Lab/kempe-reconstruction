module

public import KempeSlice

@[expose] public section

/-!
Comparison for a finite symmetric relation and any symmetric subrelation.
There are no connectedness or looplessness assumptions.
-/

open Finset
open scoped Classical
noncomputable section
namespace KempeEdges

variable {X : Type*} [Fintype X]

def lap (R : X → X → Prop) (f : X → ℝ) (p : X) : ℝ :=
  ∑ q ∈ univ.filter (R p), (f p - f q)

def form (f g : X → ℝ) : ℝ := ∑ p, f p * g p

lemma squares (R : X → X → Prop) (hr : ∀ p q, R p q → R q p) (f : X → ℝ) :
    2 * form f (lap R f) = ∑ p, ∑ q, if R p q then (f p - f q)^2 else 0 := by
  let d := fun p q => if R p q then f p * (f p - f q) else 0
  have hf : form f (lap R f) = ∑ p, ∑ q, d p q := by
    simp only [form, lap, d, mul_sum, sum_filter, mul_ite, mul_zero]
  have ht : (∑ p, ∑ q, d q p) = ∑ p, ∑ q, d p q := sum_comm
  rw [hf, two_mul, ← ht]
  conv_lhs => rhs; rw [ht]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases h : R p q
  · simp only [d, ite_eq_left h, ite_eq_left (hr p q h)]
    ring
  · have h' : ¬ R q p := fun hq => h (hr q p hq)
    simp [d, h, h']

theorem comparison (R S : X → X → Prop)
    (hr : ∀ p q, R p q → R q p) (hs : ∀ p q, S p q → S q p)
    (hsub : ∀ p q, S p q → R p q) (f : X → ℝ) :
    form f (lap S f) ≤ form f (lap R f) ∧
    (form f (lap R f) = form f (lap S f) ↔ ∀ p q, R p q → ¬ S p q → f p = f q) ∧
    ((∀ p, lap R f p = lap S f p) ↔ ∀ p q, R p q → ¬ S p q → f p = f q) := by
  let w := fun p q => if R p q ∧ ¬ S p q then (f p - f q)^2 else 0
  have hw (p q : X) : 0 ≤ w p q := by
    unfold w
    split
    · exact sq_nonneg _
    · exact le_rfl
  have hrow (p : X) : 0 ≤ ∑ q, w p q := sum_nonneg fun q _ => hw p q
  have hd : 2 * (form f (lap R f) - form f (lap S f)) = ∑ p, ∑ q, w p q := by
    rw [mul_sub, squares R hr, squares S hs]
    simp only [← sum_sub_distrib]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    by_cases h : S p q
    · simp [w, h, hsub p q h]
    · simp [w, h]
  have zero (h : form f (lap R f) = form f (lap S f)) :
      ∀ p q, R p q → ¬ S p q → f p = f q := by
    rw [h, sub_self, mul_zero] at hd
    intro p q hp hq
    have hr0 := (sum_eq_zero_iff_of_nonneg (fun i _ => hrow i)).mp hd.symm p (mem_univ p)
    have h0 := (sum_eq_zero_iff_of_nonneg (fun j _ => hw p j)).mp hr0 q (mem_univ q)
    rw [show w p q = (f p - f q)^2 from ite_eq_left ⟨hp,hq⟩] at h0
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have constancy (h : ∀ p q, R p q → ¬ S p q → f p = f q) :
      ∀ p, lap R f p = lap S f p := by
    intro p
    simp only [lap, sum_filter]
    refine sum_congr rfl fun q _ => ?_
    by_cases hq : S p q
    · simp [hq, hsub p q hq]
    · by_cases hp : R p q
      · simp [hp, hq, h p q hp hq]
      · simp [hp, hq]
  refine ⟨?_, ⟨zero, fun h => by rw [funext (constancy h)]⟩,
    ⟨fun h => zero (by rw [funext h]), constancy⟩⟩
  have hn : 0 ≤ ∑ p, ∑ q, w p q := sum_nonneg fun p _ => hrow p
  linarith only [hd,hn]

#print axioms KempeEdges.comparison
end KempeEdges
