module

public import DichotomyFibres
public import DichotomyMeans

@[expose] public section

/-!
Hexagon 2612.11655v1, Lemma 3.2. The alternative is exclusive for the
pulled-back indicators. In the balanced case the function factors through
restriction to the chosen component, including when the palette has no
spare colour.
-/
open SimpleGraph Equiv Finset KempePilot KempeModel KempeComparison KempeTransport
open scoped Classical
noncomputable section
namespace KempeDichotomy
variable {V : Type*} {G : SimpleGraph V} {k : ℕ}
variable (A : (graph G k).ConnectedComponent) (U : Region G)
variable (f : State G k A → ℝ)

/-- Extend by zero on unrealised restrictions. -/
lemma factor (hd : DependsOnly A U f) :
    ∃ F : (U.carrier → Fin k) → ℝ, ∀ p : State G k A,
      f p = F (fun x => p.val x.val) := by
  let r := fun (p : State G k A) (x : U.carrier) => p.val x.val
  let F := fun y : U.carrier → Fin k =>
    if h : ∃ p, r p = y then f h.choose else 0
  refine ⟨F, fun p => ?_⟩
  have h : ∃ q, r q = r p := ⟨p,rfl⟩
  change f p = F (r p)
  unfold F
  rw [dite_eq_left h]
  apply hd
  intro x hx
  exact (congrFun h.choose_spec (⟨x,hx⟩ : U.carrier)).symm

variable [Fintype V]

def Balanced : Prop := (∀ p, P A U f p = 1 / (k : ℝ)) ∧ DependsOnly A U f

lemma incompatible (hk : 3 ≤ k) (hb : ∀ p, f p = 0 ∨ f p = 1)
    (hi : Invariant A U f) (hm : ∀ p, P A U f p = 1 / (k : ℝ)) : False := by
  let p : State G k A := ⟨A.nonempty_supp.choose,A.nonempty_supp.choose_spec⟩
  have hr := residual_sum A U f p
  have he (g : Perm (Fin k)) := hi p g
  simp only [he, sub_self, sum_const_zero, zero_div, KempeTransport.residual, hm] at hr
  have hk' : 1 < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hp : 0 < 1 / (k : ℝ) := div_pos one_pos (by linarith)
  have hl : 1 / (k : ℝ) < 1 := (div_lt_one (by linarith : (0 : ℝ) < k)).mpr hk'
  rcases hb p with hz | hz <;> linarith only [hr, hp, hl, hz]

/-- A Boolean indicator obeying the pulled-back equation is balanced
precisely when it is not invariant. -/
theorem balanced_iff (hk : 3 ≤ k) (hb : ∀ p, f p = 0 ∨ f p = 1)
    (hf : ∀ p, L A f p = (k : ℝ) * (f p - 1 / (k : ℝ))) :
    Balanced A U f ↔ ¬ Invariant A U f := by
  refine ⟨fun h hi => incompatible A U f hk hb hi h.1, fun hn => ?_⟩
  have hi (p) : ∃ z : ℤ, f p = (z : ℝ) := by
    rcases hb p with e | e
    · exact ⟨0, by simp [e]⟩
    · exact ⟨1, by simp [e]⟩
  have bounds (p) : 0 ≤ f p ∧ f p ≤ 1 := by
    rcases hb p with e | e <;> simp [e]
  obtain ⟨ho,hc,hl⟩ := kernels A U f (by omega : 2 ≤ k) _ hf
  have hd := all_edges A U hk f hi ho hc hl
  obtain ⟨r,hr⟩ := constant_of_change A U f bounds hd hn
  have he := mean_value A U f (by omega : 0 < k) _ r hf hr
  refine ⟨fun p => (hr p).trans he, ?_⟩
  have hout : OutsideConstant A U f := by
    intro p q hpq hnq
    have h := ho p q hpq hnq
    simp only [KempeTransport.residual, hr, sub_left_inj] at h
    exact h
  exact depends_of_outside A U f hout

end KempeDichotomy

namespace Hexagon
open KempeDichotomy

/-- The published dichotomy for an arbitrary component isomorphism.
The second alternative includes a function of the single restriction. -/
theorem lemma_3_2 {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) (hk : 3 ≤ k)
    (A : (graph G k).ConnectedComponent) (D : (graph H k).ConnectedComponent)
    (Φ : (graph G k).induce A.supp ≃g (graph H k).induce D.supp)
    (C : G.ConnectedComponent) (v : W) (c : Fin k) :
    let ρ := palette A (Region.component C)
    let f := fun p : A.supp => if (Φ p).val v = c then (1 : ℝ) else 0
    let m := fun p : A.supp =>
      (∑ g : Perm (Fin k), f (ρ g p)) / (Fintype.card (Perm (Fin k)) : ℝ)
    let invariant := ∀ (p : A.supp) (g : Perm (Fin k)), f (ρ g p) = f p
    let balanced := (∀ p, m p = 1 / (k : ℝ)) ∧
      (∀ p q : A.supp, (∀ x ∈ C.supp, p.val x = q.val x) → f p = f q)
    (invariant ∨ balanced) ∧ (balanced ↔ ¬ invariant) ∧
      (balanced → ∃ F : (C.supp → Fin k) → ℝ, ∀ p : A.supp,
        f p = F (fun x => p.val x.val)) := by
  let U := Region.component C
  let f := indicator A D Φ v c
  have hb (p) : f p = 0 ∨ f p = 1 := by
    unfold f indicator
    split <;> simp
  have he := balanced_iff A U f hk hb (indicator_eq A D Φ v c)
  refine ⟨?_, he, fun h => factor A U f h.2⟩
  by_cases hi : Invariant A U f
  · exact Or.inl hi
  · exact Or.inr (he.mpr hi)

#print axioms KempeDichotomy.factor
#print axioms KempeDichotomy.balanced_iff
#print axioms Hexagon.lemma_3_2
end Hexagon
