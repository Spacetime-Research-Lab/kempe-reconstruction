module

public import MatchingBalance

@[expose] public section

/-!
One controlled component per source, in each direction, suffices.
Composing the two dependencies forces the original component to return.
-/
open SimpleGraph Equiv KempePilot KempeModel
open scoped Classical
noncomputable section
namespace KempeMatching
open KempeTransport KempeDichotomy
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
variable (A : (graph G k).ConnectedComponent) (D : (graph H k).ConnectedComponent)
variable (Φ : (graph G k).induce A.supp ≃g (graph H k).induce D.supp)
variable [Fintype V] [Fintype W] (hk : 3 ≤ k)
include hk

omit [Fintype W] in
lemma changes (C : G.ConnectedComponent) (p : State G k A) :
    ∃ g, ∃ x ∈ C.supp, p.val x ≠ (palette A (Region.component C) g p).val x := by
  obtain ⟨x,hx⟩ := C.nonempty_supp
  have hcard : 1 < Fintype.card (Fin k) := by rw [Fintype.card_fin]; omega
  obtain ⟨c,hc⟩ := Fintype.exists_ne_of_one_lt_card hcard (p.val x)
  refine ⟨swap (p.val x) c,x,hx,?_⟩
  have hx' : x ∈ (Region.component C).carrier := hx
  rw [palette_apply, ite_eq_left hx', swap_apply_left]
  exact hc.symm

theorem has_target (C : G.ConnectedComponent) : ∃ J, Controls A D Φ C J := by
  let p : State G k A := ⟨A.nonempty_supp.choose,A.nonempty_supp.choose_spec⟩
  obtain ⟨g,x,_,hx⟩ := changes A hk C p
  let q := palette A (Region.component C) g p
  have hdiff : ∃ v, (Φ p).val v ≠ (Φ q).val v := by
    by_contra! h
    have he : p = q := Φ.injective (Subtype.ext (DFunLike.ext _ _ h))
    exact hx (congrArg (fun r : State G k A => r.val x) he)
  obtain ⟨v,hv⟩ := hdiff
  have h : Varies A D Φ C v ((Φ p).val v) := by
    intro hinv
    have he := hinv p g
    change (if (Φ q).val v = (Φ p).val v then (1 : ℝ) else 0) =
      (if (Φ p).val v = (Φ p).val v then 1 else 0) at he
    simp [Ne.symm hv] at he
  exact ⟨_, controls_of_change A D Φ C hk h⟩

omit [Fintype W] in
lemma round_trip {C B : G.ConnectedComponent} {J : H.ConnectedComponent}
    (h : Controls A D Φ C J) (e : Controls D A Φ.symm J B) : B = C := by
  let p : State G k A := ⟨A.nonempty_supp.choose,A.nonempty_supp.choose_spec⟩
  obtain ⟨g,x,hx,hn⟩ := changes A hk B p
  let q := palette A (Region.component B) g p
  by_contra hne
  have agree (y : V) (hy : y ∈ C.supp) : p.val y = q.val y := by
    have hn' : y ∉ (Region.component B).carrier :=
      fun hb => hne (((B.mem_supp_iff y).mp hb).symm.trans ((C.mem_supp_iff y).mp hy))
    unfold q
    rw [palette_apply, ite_eq_right hn']
  have he := e (Φ p) (Φ q) (h p q agree) x hx
  apply hn
  simpa only [RelIso.symm_apply_apply] using he

theorem matching :
    ∃ σ : G.ConnectedComponent ≃ H.ConnectedComponent, ∀ C,
      Controls A D Φ C (σ C) ∧ Controls D A Φ.symm (σ C) C := by
  choose f hf using has_target A D Φ hk
  choose g hg using has_target D A Φ.symm hk
  have hgf (C) : g (f C) = C := round_trip A D Φ hk (hf C) (hg (f C))
  have hfg (J) : f (g J) = J := round_trip D A Φ.symm hk (hg J) (hf (g J))
  refine ⟨⟨f,g,hgf,hfg⟩, fun C => ⟨hf C, ?_⟩⟩
  change Controls D A Φ.symm (f C) C
  have h := hg (f C)
  rw [hgf] at h
  exact h

#print axioms KempeMatching.has_target
#print axioms KempeMatching.matching
end KempeMatching
