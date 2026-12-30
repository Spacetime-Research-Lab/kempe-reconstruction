module

public import PairForms
public import PairTwoMoves

@[expose] public section

/-! Realise both endpoint moves in the target state component and
pull them back. Adjacent labels differ, forcing common relabellings. -/
open Equiv SimpleGraph KempePilot KempeModel KempePalette KempeMatching
open scoped Classical
noncomputable section
namespace KempePair
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}

lemma swap_of_image {a c l m : Fin k} (hne : a ≠ c) (he : swap l m a = c) :
    swap l m = swap a c := by
  by_cases h : a = l
  · rw [h,swap_apply_left] at he
    rw [h,he]
  by_cases h' : a = m
  · rw [h',swap_apply_right] at he
    rw [h',he,swap_comm]
  rw [swap_apply_of_ne_of_ne h h'] at he
  exact (hne he).elim

variable [Fintype V] [Fintype W]
variable (A : (graph G k).ConnectedComponent) (D : (graph H k).ConnectedComponent)
variable (Φ : (graph G k).induce A.supp ≃g (graph H k).induce D.supp)
variable (hk : 3 ≤ k) (hG : G.Connected) (hH : H.Connected)
include hk hG hH

theorem col_edit {v : W} {j : Fin k} {π : State G k A → Perm (Fin k)}
    (hc : ColAt A D Φ v j π) {p q : State G k A} {a b : Fin k}
    (h : HasPair p.val q.val a b) : π q = π p ∨ π q = π p * swap a b := by
  apply edit
  intro x
  let g := swap x j
  have hx : g.symm j = x := swap_apply_right _ _
  have inv : (g * swap a b).symm j = swap a b x := by
    change (swap a b).symm (g.symm j) = _
    rw [hx]
    rfl
  have he := choice_on_edge A D Φ hk hG hH v (p := p) (q := q) h g
  rw [hc q g,hc p g,hc p _,hx,inv] at he
  exact he

theorem distinct_labels {u v : W} (e : H.Adj u v) {j : Fin k}
    {π ρ : State G k A → Perm (Fin k)} (hu : ColAt A D Φ u j π)
    (hv : ColAt A D Φ v j ρ) : False := by
  let _ : Nonempty (State G k A) := ⟨rootState A⟩
  have eval_u (p a) : (Φ (permute A (swap a j) p)).val u = π p a := by
    change out A D Φ u p (swap a j) = _
    rw [hu p _,show (swap a j).symm j = a from swap_apply_right _ _]
  have eval_v (p a) : (Φ (permute A (swap a j) p)).val v = ρ p a := by
    change out A D Φ v p (swap a j) = _
    rw [hv p _,show (swap a j).symm j = a from swap_apply_right _ _]
  have proper (p a) : π p a ≠ ρ p a := by
    rw [← eval_u,← eval_v]
    exact (Φ (permute A (swap a j) p)).val.valid e
  have effect (p : State G k A) (a c : Fin k) (hne : a ≠ c) :
      ∃ q, π q = π p * swap a c ∧ (ρ q = ρ p ∨ ρ q = ρ p * swap a c) ∧
        (ρ p a = π p c → ρ q a = π p a) ∧ (ρ p a ≠ π p c → ρ q a = ρ p a) := by
    have hd := (π p).injective.ne hne
    obtain ⟨z,hm,hz,hboth,hfix⟩ := recolour D (Φ (permute A (swap a j) p)) e (π p c)
      (by rw [eval_u]; exact hd)
    obtain ⟨q,l,m,hpair,rfl⟩ := pull_neighbour A D Φ p (swap a j) z hm
    rw [eval_u] at hz
    rw [eval_v,eval_v,eval_u] at hboth
    rw [eval_v,eval_v] at hfix
    have hπ := col_edit A D Φ hk hG hH hu (p := p) (q := q) hpair
    have hρ := col_edit A D Φ hk hG hH hv (p := p) (q := q) hpair
    have change_u := hπ.resolve_left (fun he => hd (by rw [← hz,he]))
    rw [change_u,Perm.mul_apply] at hz
    have ht := swap_of_image hne ((π p).injective hz)
    rw [ht] at change_u hρ
    exact ⟨q,change_u,hρ,hboth,hfix⟩
  apply incompatible hk π ρ proper
  · intro p a
    obtain ⟨b,hb⟩ := (π p).surjective (ρ p a)
    have hab : a ≠ b := fun he => proper p a ((congrArg (π p) he).trans hb)
    obtain ⟨q,_,hρ,hboth,_⟩ := effect p a b hab
    have h := hboth hb.symm
    rcases hρ with h' | h'
    · rw [h'] at h
      exact (proper p a h.symm).elim
    · rw [h',Perm.mul_apply,swap_apply_left] at h
      exact ⟨b,hb,h⟩
  · intro p a c hac hn
    obtain ⟨q,hπ,hρ,_,hfix⟩ := effect p a c hac
    refine ⟨q,hπ,hρ.resolve_right ?_⟩
    intro he
    have h := hfix hn.symm
    rw [he,Perm.mul_apply,swap_apply_left] at h
    exact hac ((ρ p).injective h.symm)

theorem columns (h : ∀ v, Col A D Φ v) :
    ∃ (j : W → Fin k) (π : State G k A → Perm (Fin k)), ∀ v, ColAt A D Φ v (j v) π := by
  unfold Col at h
  choose j π hπ using h
  obtain ⟨u⟩ := hH.nonempty
  refine ⟨j,π u,?_⟩
  have eq : ∀ v, π u = π v := by
    apply propagate (P := fun v => π u = π v) hH _ (u := u) rfl
    intro x y e hx
    have hn : j x ≠ j y := by
      intro he
      have h₁ := hπ x
      rw [he] at h₁
      exact distinct_labels A D Φ hk hG hH e h₁ (hπ y)
    rw [hx]
    funext p
    apply separate hn
    intro g
    have h₁ := hπ x p g.symm
    have h₂ := hπ y p g.symm
    rw [Equiv.symm_symm] at h₁ h₂
    rw [← h₁, ← h₂]
    exact (Φ (permute A g.symm p)).val.valid e
  intro v
  rw [eq v]
  exact hπ v

#print axioms KempePair.col_edit
#print axioms KempePair.distinct_labels
#print axioms KempePair.columns
end KempePair
