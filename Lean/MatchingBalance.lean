module

public import Dichotomy

@[expose] public section

/-!
A change under the palette action forces every colour at a target vertex
to occur on every source orbit. Properness propagates this condition.
-/
open SimpleGraph Equiv KempePilot KempeModel
open scoped Classical
noncomputable section
namespace KempeMatching
open KempeDichotomy KempeTransport
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
variable (A : (graph G k).ConnectedComponent) (D : (graph H k).ConnectedComponent)
variable (Φ : (graph G k).induce A.supp ≃g (graph H k).induce D.supp)

def Controls (C : G.ConnectedComponent) (J : H.ConnectedComponent) : Prop :=
  ∀ p q : State G k A, (∀ x ∈ C.supp, p.val x = q.val x) →
    ∀ y ∈ J.supp, (Φ p).val y = (Φ q).val y

variable [Fintype V] [Fintype W] (C : G.ConnectedComponent)

def Varies (v : W) (c : Fin k) : Prop :=
  ¬ Invariant A (Region.component C) (indicator A D Φ v c)

def Responsive (v : W) : Prop := ∀ c, Varies A D Φ C v c

omit [Fintype V] in
lemma occurs (v : W) (c : Fin k) : ∃ p, (Φ p).val v = c := by
  let r : State H k D := ⟨D.nonempty_supp.choose,D.nonempty_supp.choose_spec⟩
  obtain ⟨p,hp⟩ := Φ.surjective (KempePalette.permute D (swap (r.val v) c) r)
  exact ⟨p, by rw [hp, KempePalette.permute_apply, swap_apply_left]⟩

lemma fixed_orbit {v : W} {c : Fin k} (hn : ¬ Varies A D Φ C v c) :
    ∃ p, ∀ g, (Φ (palette A (Region.component C) g p)).val v = c := by
  obtain ⟨p,hp⟩ := occurs A D Φ v c
  have hi : Invariant A (Region.component C) (indicator A D Φ v c) :=
    Classical.byContradiction hn
  refine ⟨p, fun g => ?_⟩
  by_contra h
  have e := hi p g
  simp [indicator,h,hp] at e

variable (hk : 3 ≤ k)
include hk

lemma on_orbit {v : W} {c : Fin k} (h : Varies A D Φ C v c) (p : State G k A) :
    ∃ g, (Φ (palette A (Region.component C) g p)).val v = c := by
  have hm := ((Hexagon.lemma_3_2 G H k hk A D Φ C v c).2.1.mpr h).1 p
  by_contra! hn
  have hp : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hne : (0 : ℝ) ≠ 1 / (k : ℝ) := (div_pos one_pos hp).ne
  apply hne
  simpa [hn] using hm

lemma all_colours {v : W} {c : Fin k} (h : Varies A D Φ C v c) :
    Responsive A D Φ C v := by
  intro d
  by_contra hn
  obtain ⟨p,hp⟩ := fixed_orbit A D Φ C hn
  obtain ⟨g,hg⟩ := on_orbit A D Φ C hk h p
  exact hn ((hg.symm.trans (hp g)) ▸ h)

lemma along_edge {v w : W} (e : H.Adj v w) (h : Responsive A D Φ C v) :
    Responsive A D Φ C w := by
  intro c
  by_contra hn
  obtain ⟨p,hp⟩ := fixed_orbit A D Φ C hn
  obtain ⟨g,hg⟩ := on_orbit A D Φ C hk (h c) p
  exact (Φ (palette A (Region.component C) g p)).val.valid e (hg.trans (hp g).symm)

lemma along_walk {v w : W} (u : H.Walk v w) (h : Responsive A D Φ C v) :
    Responsive A D Φ C w := by
  induction u with
  | nil => exact h
  | cons e _ ih => exact ih (along_edge A D Φ C hk e h)

theorem controls_of_change {v : W} {c : Fin k} (h : Varies A D Φ C v c) :
    Controls A D Φ C (H.connectedComponentMk v) := by
  intro p q hpq w hw
  have hv : v ∈ (H.connectedComponentMk v).supp := rfl
  have u := ((H.connectedComponentMk v).reachable_of_mem_supp hv hw).some
  have hall := along_walk A D Φ C hk u (all_colours A D Φ C hk h)
  let d := (Φ p).val w
  have he := ((Hexagon.lemma_3_2 G H k hk A D Φ C w d).2.1.mpr (hall d)).2 p q hpq
  by_contra hn
  have hn' : (Φ q).val w ≠ d := Ne.symm hn
  have hp : (Φ p).val w = d := rfl
  simp only [hp, hn', ite_true, ite_false, one_ne_zero] at he

#print axioms KempeMatching.on_orbit
#print axioms KempeMatching.controls_of_change
end KempeMatching
