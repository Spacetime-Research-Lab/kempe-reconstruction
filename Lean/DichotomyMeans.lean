module

public import TransportStatement

@[expose] public section

/-!
A nonconstant Boolean palette orbit has interior mean. Integer differences
on edges propagate that mean across the entire state component. Its value
then follows by summing the indicator equation.
-/
open Equiv Finset SimpleGraph KempePilot KempeModel KempeComparison KempeEdges KempeTransport
open scoped Classical
noncomputable section
namespace KempeDichotomy

lemma rigid_mean {x y : ℝ} (hx : 0 < x ∧ x < 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (hd : ∃ z : ℤ, x - y = (z : ℝ)) : x = y := by
  obtain ⟨z,hz⟩ := hd
  have h₁ : (-1 : ℤ) < z := by
    exact_mod_cast (show (-1 : ℝ) < z by linarith [hx.1,hy.2])
  have h₂ : z < (1 : ℤ) := by
    exact_mod_cast (show (z : ℝ) < 1 by linarith [hx.2,hy.1])
  have he : z = 0 := by omega
  simpa [he, sub_eq_zero] using hz

section Average
variable {I : Type*} [Fintype I] [Nonempty I] (a : I → ℝ)
variable (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)

include ha in
lemma mean_bounds :
    0 ≤ (∑ i, a i) / (Fintype.card I : ℝ) ∧
    (∑ i, a i) / (Fintype.card I : ℝ) ≤ 1 := by
  have hc : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨div_nonneg (sum_nonneg fun i _ => (ha i).1) hc.le, (div_le_one hc).mpr ?_⟩
  simpa using sum_le_sum (s := univ) (fun i _ => (ha i).2)

include ha in
lemma interior (i j : I) (hij : a i ≠ a j) :
    0 < (∑ u, a u) / (Fintype.card I : ℝ) ∧
    (∑ u, a u) / (Fintype.card I : ℝ) < 1 := by
  have hc : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_lt_one hc]
  refine ⟨div_pos (sum_pos' (fun u _ => (ha u).1) ?_) hc, ?_⟩
  · by_contra! hn
    exact hij (by linarith [hn i (mem_univ i), hn j (mem_univ j), (ha i).1, (ha j).1])
  · have he : 0 < ∑ u, (1 - a u) := by
      refine sum_pos' (fun u _ => sub_nonneg.mpr (ha u).2) ?_
      by_contra! hn
      exact hij (by linarith [hn i (mem_univ i), hn j (mem_univ j), (ha i).2, (ha j).2])
    simpa [sum_sub_distrib, sub_pos] using he

end Average

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}
variable (A : (graph G k).ConnectedComponent) (U : Region G)

lemma propagate (M : State G k A → ℝ) (hb : ∀ p, 0 ≤ M p ∧ M p ≤ 1)
    (hd : ∀ p q, Edge A p q → ∃ z : ℤ, M p - M q = (z : ℝ))
    (p : State G k A) (hp : 0 < M p ∧ M p < 1) (q : State G k A) : M q = M p := by
  have walk {x y : G.Coloring (Fin k)} (w : (graph G k).Walk x y)
      (hx : x ∈ A.supp) (hy : y ∈ A.supp) (he : M ⟨x,hx⟩ = M p) : M ⟨y,hy⟩ = M p := by
    induction w with
    | nil => exact he
    | cons e _ ih =>
      have hs := A.mem_supp_of_adj_mem_supp hx e
      have hint : 0 < M ⟨_,hx⟩ ∧ M ⟨_,hx⟩ < 1 := by rw [he]; exact hp
      exact ih hs hy ((rigid_mean hint (hb ⟨_,hs⟩) (hd _ _ e)).symm.trans he)
  exact walk (A.reachable_of_mem_supp p.property q.property).some p.property q.property rfl

variable [Fintype V] (f : State G k A → ℝ)

def Invariant : Prop := ∀ (p : State G k A) (g : Perm (Fin k)), f (palette A U g p) = f p

theorem constant_of_change (hb : ∀ p, 0 ≤ f p ∧ f p ≤ 1)
    (hd : ∀ p q, Edge A p q → ∃ z : ℤ, P A U f p - P A U f q = (z : ℝ))
    (hn : ¬ Invariant A U f) : ∃ r : ℝ, ∀ q, P A U f q = r := by
  unfold Invariant at hn
  push Not at hn
  obtain ⟨p,g,hg⟩ := hn
  have he : f (palette A U g p) ≠ f (palette A U 1 p) := by
    simpa only [map_one, Perm.one_apply] using hg
  have hi : 0 < P A U f p ∧ P A U f p < 1 :=
    interior (fun u => f (palette A U u p)) (fun u => hb _) g 1 he
  have bounds (q) : 0 ≤ P A U f q ∧ P A U f q ≤ 1 :=
    mean_bounds (fun u => f (palette A U u q)) (fun u => hb _)
  exact ⟨P A U f p,propagate A _ bounds hd p hi⟩

lemma sum_average : (∑ p, P A U f p) = ∑ p, f p := by
  simp only [P, KempeSlice.orbitMean, KempeSlice.avg, KempeSlice.pull,
    div_eq_mul_inv, ← sum_mul]
  rw [KempeSlice.sum_pulls (palette A U) f, ← div_eq_mul_inv, mul_div_assoc,
    mul_div_cancel₀ _ (KempeSlice.card_ne k)]

lemma lap_sum_zero : (∑ p, L A f p) = 0 := by
  let d := fun p q => if Edge A p q then f p - f q else 0
  have skew (p q) : d p q = - d q p := by
    by_cases he : Edge A p q
    · have hr : Edge A q p := Move.symm he
      simp [d,he,hr]
    · have hr : ¬ Edge A q p := fun h => he (Move.symm h)
      simp [d,he,hr]
  have h : (∑ p, ∑ q, d p q) = -(∑ p, ∑ q, d p q) := by
    calc
      _ = ∑ p, ∑ q, -d q p := sum_congr rfl fun p _ => sum_congr rfl fun q _ => skew p q
      _ = _ := by simp only [sum_neg_distrib]; rw [sum_comm]
  simp only [L,lap,sum_filter]
  change (∑ p, ∑ q, d p q) = 0
  linarith only [h]

/-- The value of a constant orbit mean follows from the eigen-equation
after summing over the unlabelled graph. -/
lemma mean_value (hk : 0 < k) (c r : ℝ) (hf : ∀ p, L A f p = (k : ℝ) * (f p - c))
    (hr : ∀ p, P A U f p = r) : r = c := by
  have h := lap_sum_zero A f
  simp only [hf, ← mul_sum, sum_sub_distrib] at h
  rw [← sum_average A U f] at h
  simp only [hr, sum_const, card_univ, nsmul_eq_mul] at h
  have : Nonempty (State G k A) := ⟨⟨A.nonempty_supp.choose,A.nonempty_supp.choose_spec⟩⟩
  have hcard : (Fintype.card (State G k A) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  exact mul_left_cancel₀ hcard (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hk'))

#print axioms KempeDichotomy.constant_of_change
#print axioms KempeDichotomy.mean_value
end KempeDichotomy
