module

public import MixedCount

@[expose] public section

/-! The two-colour case of the mixed-spare bound. Restricting a proper
two-colouring to one vertex per component is injective. No connectedness
of the state graphs is required. -/
open SimpleGraph KempePilot Finset
open scoped Classical
noncomputable section
namespace KempeMixed

private lemma two_samples {W : Type*} (H : SimpleGraph W)
    (p q : H.Coloring (Fin 2))
    (h : ∀ C : H.ConnectedComponent, p C.nonempty_supp.choose = q C.nonempty_supp.choose) :
    p = q := by
  have path {i j : W} (w : H.Walk i j) (hi : p i = q i) : p j = q j := by
    induction w with
    | nil => exact hi
    | cons e _ ih =>
      apply ih
      have hp := p.valid e
      have hq := q.valid e
      omega
  apply DFunLike.ext
  intro x
  let C := H.connectedComponentMk x
  have hx : x ∈ C.supp := rfl
  exact path (C.reachable_of_mem_supp C.nonempty_supp.choose_spec hx).some (h C)

/-- With two colours, every function on the source is a proper colouring.
Its image is determined by at most one binary choice per component. -/
theorem two_bound {V W : Type*} [Finite V] [Finite W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hg : G.chromaticNumber < (2 : ℕ))
    (e : graph G 2 ≃g graph H 2) :
    Nat.card V + Nat.card {C : H.ConnectedComponent //
      (H.induce C.supp).chromaticNumber = (2 : ℕ)} ≤ Nat.card W := by
  have hbot : G = ⊥ := by
    by_contra hn
    exact hg.not_ge (by simpa using (two_le_chromaticNumber_iff_ne_bot.mpr hn))
  subst G
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite H.ConnectedComponent
  let c (f : V → Fin 2) : (⊥ : SimpleGraph V).Coloring (Fin 2) :=
    Coloring.mk f (fun {_ _} h => False.elim h)
  let sample (f : V → Fin 2) (C : H.ConnectedComponent) :=
    e (c f) C.nonempty_supp.choose
  have inj : Function.Injective sample := by
    intro f g h
    have he : c f = c g := e.injective (two_samples H _ _ (congrFun h))
    exact funext (fun x => DFunLike.congr_fun he x)
  have hc : (2 : ℕ) ^ Fintype.card V ≤ 2 ^ Fintype.card H.ConnectedComponent := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective sample inj
  have hv : Nat.card V ≤ ∑ _ : H.ConnectedComponent, (1 : ℕ) := by
    simpa [Nat.card_eq_fintype_card] using (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc
  refine le_trans (Nat.add_le_add_right hv _) (add_bound H 2 (fun _ => 1) ?_ ?_)
  · intro C
    let _ : Nonempty C.supp := C.nonempty_supp.to_subtype
    exact Nat.card_pos
  · intro C h
    let _ := Fintype.ofFinite C.supp
    have hle := (chromaticNumber_le_card (G := H.induce C.supp))
    rw [h, ENat.natCast_le_natCast] at hle
    rw [Nat.card_eq_fintype_card]
    exact hle

#print axioms KempeMixed.two_bound
end KempeMixed
