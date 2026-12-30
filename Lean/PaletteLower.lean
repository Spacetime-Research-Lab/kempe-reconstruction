module

public import KempeComparison

@[expose] public section

/-!
Proposition 2.2, lower bound. A translate difference of an eigenfunction
is again a solution of the eigenvalue equation and has zero orbit average.
The energy bound in Lemma 2.1 then forces all low modes to be invariant.
-/
open Equiv Finset KempePilot KempeModel KempeEdges KempeComparison
open scoped Classical
noncomputable section
namespace KempePalette

section Relations
variable {X Y : Type*} [Fintype X] [Fintype Y]
variable (R : X → X → Prop) (S : Y → Y → Prop)

/-- No choice of basis or enumeration of eigenvalues is involved. -/
def Separates (t : ℝ) : Prop :=
  ∀ p q : X, p ≠ q → ∃ μ : ℝ, ∃ f : X → ℝ, μ ≤ t ∧ f ≠ 0 ∧
    (∀ x, lap R f x = μ * f x) ∧ f p ≠ f q

lemma lap_pullback (e : X ≃ Y) (he : ∀ p q, R p q ↔ S (e p) (e q))
    (f : Y → ℝ) (p : X) : lap R (f ∘ e) p = lap S f (e p) := by
  unfold lap
  refine sum_bij (fun x _ => e x) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (he p x).mp (mem_filter.mp hx).2⟩
  · exact fun _ _ _ _ h => e.injective h
  · intro y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, (he p x).mpr (mem_filter.mp hy).2⟩, rfl⟩

lemma separates_pullback (e : X ≃ Y) (he : ∀ p q, R p q ↔ S (e p) (e q))
    {t : ℝ} (h : Separates S t) : Separates R t := by
  intro p q hpq
  obtain ⟨μ,f,hμ,_,hf,hd⟩ := h _ _ (e.injective.ne hpq)
  refine ⟨μ, f ∘ e, hμ, ?_, ?_, hd⟩
  · intro hz
    apply hd
    change (f ∘ e) p = (f ∘ e) q
    rw [hz]; rfl
  · intro x
    rw [lap_pullback R S e he, hf]
    rfl

lemma lap_difference (f g : X → ℝ) (p : X) :
    lap R (f - g) p = lap R f p - lap R g p := by
  simp only [lap, Pi.sub_apply, ← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  ring

end Relations

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
variable (A : (graph G k).ConnectedComponent)

/-- The full palette action restricted to one state component. -/
abbrev permute := palette A (Region.whole G)

lemma permute_apply (g : Perm (Fin k)) (p : State G k A) (v : V) :
    (permute A g p).val v = g (p.val v) := by
  simp [permute, palette_apply, Region.whole]

lemma edge_map (g : Perm (Fin k)) (p q : State G k A) (h : Edge A p q) :
    Edge A (permute A g p) (permute A g q) := by
  obtain ⟨a,b,hab,T,hT,hq⟩ := h
  have hpair : pairSet (permute A g p).val (g a) (g b) = pairSet p.val a b := by
    ext v
    simp [pairSet, permute_apply]
  refine ⟨g a,g b,g.injective.ne hab,T,hpair.symm ▸ hT,?_⟩
  intro v
  rw [permute_apply, hq]
  by_cases hv : v ∈ T
  · simp only [KempePilot.flip, hv, ite_true, permute_apply]
    exact g.injective.map_swap a b _
  · simp [KempePilot.flip, hv, permute_apply]

lemma edge_iff (g : Perm (Fin k)) (p q : State G k A) :
    Edge A p q ↔ Edge A (permute A g p) (permute A g q) := by
  refine ⟨edge_map A g p q, fun h => ?_⟩
  have h' := edge_map A g⁻¹ _ _ h
  simpa only [← Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Perm.one_apply] using h'

lemma average_difference (g : Perm (Fin k)) (z : State G k A → ℝ) (p : State G k A) :
    P A (Region.whole G) (z - z ∘ permute A g) p = 0 := by
  have h := Equiv.sum_comp (Equiv.mulLeft g) (fun u => z (permute A u p))
  simp only [Equiv.coe_mulLeft, map_mul, Perm.mul_apply] at h
  change ((∑ u : Perm (Fin k), (z (permute A u p) - z (permute A g (permute A u p)))) /
    (Fintype.card (Perm (Fin k)) : ℝ)) = 0
  rw [sum_sub_distrib, h, sub_self, zero_div]

lemma low_zero (hk : 2 ≤ k) (w : State G k A → ℝ) (μ : ℝ) (hlt : μ < (k : ℝ))
    (hw : ∀ p, L A w p = μ * w p)
    (havg : ∀ p, P A (Region.whole G) w p = 0) : w = 0 := by
  obtain ⟨h₁,h₂,h₃,_⟩ := lemma_2_1 A (Region.whole G) w hk
  have h := h₃.trans (h₂.trans h₁)
  rw [K_form] at h
  have right : form w (L A w) = μ * ∑ p, w p ^ 2 := by
    simp only [form, hw, sq, mul_sum, mul_left_comm]
  rw [right] at h
  simp only [havg, sub_zero] at h
  by_contra hn
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hn
  have pos : 0 < ∑ p, w p ^ 2 :=
    sum_pos' (fun i _ => sq_nonneg (w i)) ⟨p, mem_univ _, sq_pos_of_ne_zero hp⟩
  exact (not_lt.mpr h) (mul_lt_mul_of_pos_right hlt pos)

/-- All real eigensolutions strictly below k are constant on palette orbits. -/
theorem low_invariant (hk : 2 ≤ k) (z : State G k A → ℝ) (μ : ℝ) (hlt : μ < (k : ℝ))
    (hz : ∀ p, L A z p = μ * z p) (g : Perm (Fin k)) (p : State G k A) :
    z p = z (permute A g p) := by
  have hw (q : State G k A) :
      L A (z - z ∘ permute A g) q = μ * (z - z ∘ permute A g) q := by
    unfold L
    rw [lap_difference, lap_pullback _ _ _ (edge_iff A g)]
    change L A z q - L A z (permute A g q) = μ * (z q - z (permute A g q))
    rw [hz, hz, mul_sub]
  have h := low_zero A hk _ μ hlt hw (average_difference A g z)
  exact sub_eq_zero.mp (congrFun h p)

theorem orbit_moves [Nonempty V] (hk : 2 ≤ k) (p : State G k A) :
    ∃ g, p ≠ permute A g p := by
  let v := Classical.arbitrary V
  have hcard : 1 < Fintype.card (Fin k) := by rw [Fintype.card_fin]; exact hk
  obtain ⟨d,hd⟩ := Fintype.exists_ne_of_one_lt_card hcard (p.val v)
  refine ⟨swap (p.val v) d, fun e => hd ?_⟩
  have h := congrArg (fun r : State G k A => r.val v) e
  simpa only [permute_apply, swap_apply_left] using h.symm

theorem threshold_lower [Nonempty V] (hk : 2 ≤ k) {t : ℝ}
    (h : Separates (Edge A) t) : (k : ℝ) ≤ t := by
  by_contra! ht
  let p : State G k A := ⟨A.nonempty_supp.choose, A.nonempty_supp.choose_spec⟩
  obtain ⟨g,hg⟩ := orbit_moves A hk p
  obtain ⟨μ,z,hμ,_,hz,hd⟩ := h p _ hg
  exact hd (low_invariant A hk z μ (hμ.trans_lt ht) hz g p)

#print axioms KempePalette.low_invariant
#print axioms KempePalette.threshold_lower
end KempePalette
