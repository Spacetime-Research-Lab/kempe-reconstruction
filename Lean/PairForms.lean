module

public import PairBase
public import PairCells

@[expose] public section

/-! The image label is constant along state walks. The type is constant
along walks of the underlying connected target graph. -/
open Equiv SimpleGraph KempePilot KempeModel KempePalette KempeMatching
open scoped Classical
noncomputable section
namespace KempePair
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}

lemma propagate {P : W → Prop} (h : H.Connected)
    (step : ∀ u v, H.Adj u v → P u → P v) {u : W} (hu : P u) (v : W) : P v := by
  have path {x y} (w : H.Walk x y) : P x → P y := by
    induction w with
    | nil => exact id
    | cons e _ ih => exact fun hx => ih (step _ _ e hx)
  exact path (h u v).some hu

variable [Fintype V] [Fintype W]
variable (A : (graph G k).ConnectedComponent) (D : (graph H k).ConnectedComponent)
variable (Φ : (graph G k).induce A.supp ≃g (graph H k).induce D.supp)
variable (hk : 3 ≤ k) (hG : G.Connected) (hH : H.Connected)

include hk hG hH in
theorem vertex_form (v : W) : Row A D Φ v ∨ Col A D Φ v := by
  have hex (p : State G k A) (c : Fin k) : ∃ a : Fin k × Fin k, ∀ g : Perm (Fin k),
      out A D Φ v p g = c ↔ g a.1 = a.2 :=
    (Hexagon.orbit_cell G H hG hH k hk A D Φ v c p).exists
  choose d hd using hex
  have step (p q : State G k A) (h : Move p.val q.val) (c : Fin k) :
      (d p c).2 = (d q c).2 := by
    obtain ⟨a,b,hp⟩ := h
    apply carry_cell hk (swap a b) (s := (d p c).1) (t := (d q c).1)
    intro g
    have e := carry A D Φ hk hG hH v (p := p) (q := q) hp c g
    simp only [hd, Perm.mul_apply] at e
    exact e
  let S := fun p c => (d p c).1
  let J := fun c => (d (rootState A) c).2
  have hj (p : State G k A) (c : Fin k) : (d p c).2 = J c := by
    have path {x y : G.Coloring (Fin k)} (w : (graph G k).Walk x y)
        (hx : x ∈ A.supp) (hy : y ∈ A.supp) :
        (d ⟨x,hx⟩ c).2 = (d ⟨y,hy⟩ c).2 := by
      induction w with
      | nil => rfl
      | cons e _ ih =>
        have hz := A.mem_supp_of_adj_mem_supp hx e
        exact (step ⟨_,hx⟩ ⟨_,hz⟩ e c).trans (ih hz hy)
    exact path (A.reachable_of_mem_supp p.property (rootState A).property).some
      p.property (rootState A).property
  have law (p c g) : out A D Φ v p g = c ↔ g (S p c) = J c := by
    rw [hd, hj]
  have forms p := cell_forms (out A D Φ v p) (S p) J (law p)
  by_cases hinj : Function.Injective J
  · have row (p) : ∃ s, ∀ c, S p c = s := by
      rcases forms p with h | ⟨⟨j,h⟩,_⟩
      · exact h.2
      · obtain ⟨x,hx,_⟩ := KempeCell.third hk j j
        exact (hx (hinj ((h j).trans (h x).symm))).elim
    choose s hs using row
    let π : Perm (Fin k) := Equiv.ofBijective J ⟨hinj,Finite.surjective_of_injective hinj⟩
    refine Or.inl ⟨π.symm,s,fun p g => ?_⟩
    apply π.injective
    rw [π.apply_symm_apply]
    have he := (law p (out A D Φ v p g) g).mp rfl
    rw [hs p] at he
    exact he.symm
  · have col p := (forms p).resolve_left (fun h => hinj h.1)
    obtain ⟨j,hj'⟩ := (col (rootState A)).1
    let π (p) : Perm (Fin k) := Equiv.ofBijective (S p)
      ⟨(col p).2,Finite.surjective_of_injective (col p).2⟩
    refine Or.inr ⟨j,fun p => (π p).symm,fun p g => ?_⟩
    apply (π p).injective
    rw [(π p).apply_symm_apply]
    apply g.injective
    rw [g.apply_symm_apply]
    exact ((law p (out A D Φ v p g) g).mp rfl).trans (hj' _)

omit [Fintype W] in
include hk in
lemma mixed_edge {u v : W} (e : H.Adj u v) (hr : Row A D Φ u) (hc : Col A D Φ v) : False := by
  obtain ⟨π,s,hs⟩ := hr
  obtain ⟨j,ρ,hρ⟩ := hc
  let p := rootState A
  obtain ⟨z,hz,hz'⟩ := KempeCell.third hk (π j) (ρ p (s p))
  have h₁ : s p ≠ (ρ p).symm z := fun h => hz' (by rw [h,Equiv.apply_symm_apply])
  have h₂ : π.symm z ≠ j := fun h => hz (by rw [← h,Equiv.apply_symm_apply])
  obtain ⟨g,hg,hg'⟩ := prescribe h₁ h₂
  have h₃ : g.symm j = (ρ p).symm z := by rw [← hg',g.symm_apply_apply]
  apply (Φ (permute A g p)).val.valid e
  change out A D Φ u p g = out A D Φ v p g
  rw [hs p g,hρ p g,hg,h₃,π.apply_symm_apply,(ρ p).apply_symm_apply]

include hk hG hH in
theorem uniform : (∀ v, Row A D Φ v) ∨ (∀ v, Col A D Φ v) := by
  by_cases hex : ∃ u, Row A D Φ u
  · obtain ⟨u,hu⟩ := hex
    exact Or.inl (propagate (P := Row A D Φ) hH (fun x y e hr =>
      (vertex_form A D Φ hk hG hH y).resolve_right (mixed_edge A D Φ hk e hr)) hu)
  · exact Or.inr fun v => (vertex_form A D Φ hk hG hH v).resolve_left (fun h => hex ⟨v,h⟩)

#print axioms KempePair.vertex_form
#print axioms KempePair.mixed_edge
#print axioms KempePair.uniform
end KempePair
