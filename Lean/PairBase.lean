module

public import CellOrbit

@[expose] public section

/-!
A colour pair witnesses a move. The isomorphism has no pair labels.
The prescribed neighbour lemma gives the effect on an adjacent vertex.
-/
open Equiv SimpleGraph KempePilot KempeModel KempePalette KempeMatching
open scoped Classical
noncomputable section
namespace KempePair
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}

def HasPair (p q : G.Coloring (Fin k)) (a b : Fin k) : Prop :=
  a ≠ b ∧ ∃ S, Block G (pairSet p a b) S ∧ ∀ x, q x = KempePilot.flip p a b S x

lemma reverse_pair {p q : G.Coloring (Fin k)} {a b : Fin k}
    (h : HasPair p q a b) : HasPair p q b a := by
  obtain ⟨hne,S,hs,he⟩ := h
  have hp : pairSet p b a = pairSet p a b := by ext; simp [pairSet,or_comm]
  exact ⟨hne.symm,S,hp.symm ▸ hs,fun x => by simp [he,KempePilot.flip,swap_comm b a]⟩

lemma recolour (D : (graph H k).ConnectedComponent) (y : State H k D)
    {u v : W} (e : H.Adj u v) (d : Fin k) (hd : y.val u ≠ d) :
    ∃ z : State H k D, Move y.val z.val ∧ z.val u = d ∧
      (y.val v = d → z.val v = y.val u) ∧ (y.val v ≠ d → z.val v = y.val v) := by
  obtain ⟨z,⟨hm,hz⟩,_⟩ := unique_neighbor y.val u d hd.symm
  obtain ⟨S,hs,hu,hflip⟩ := normalize_move hm u d hd.symm hz
  refine ⟨⟨z,D.mem_supp_of_adj_mem_supp y.property hm⟩,hm,hz,?_,?_⟩
  · intro hv
    have hin := hs.closed hu (show v ∈ pairSet y.val (y.val u) d from Or.inr hv) e
    change z v = _
    simp [hflip,KempePilot.flip,hin,hv]
  · intro hv
    have hout : v ∉ S := fun h => (hs.subset h).elim (y.val.valid e).symm hv
    change z v = _
    simp [hflip,KempePilot.flip,hout]

variable [Fintype V]
variable (A : (graph G k).ConnectedComponent) (D : (graph H k).ConnectedComponent)
variable (Φ : (graph G k).induce A.supp ≃g (graph H k).induce D.supp)

abbrev out (v : W) (p : State G k A) (g : Perm (Fin k)) : Fin k :=
  (Φ (permute A g p)).val v

lemma at_one (v : W) (p : State G k A) : out A D Φ v p 1 = (Φ p).val v := by
  simp only [out, map_one, Perm.one_apply]

def RowAt (v : W) (π : Perm (Fin k)) (s : State G k A → Fin k) : Prop :=
  ∀ p g, out A D Φ v p g = π (g (s p))

def ColAt (v : W) (j : Fin k) (π : State G k A → Perm (Fin k)) : Prop :=
  ∀ p g, out A D Φ v p g = π p (g.symm j)

def Row (v : W) : Prop := ∃ π s, RowAt A D Φ v π s
def Col (v : W) : Prop := ∃ j π, ColAt A D Φ v j π

lemma pull_neighbour (p : State G k A) (g : Perm (Fin k)) (y : State H k D)
    (hy : Move (Φ (permute A g p)).val y.val) :
    ∃ (q : State G k A) (a b : Fin k), HasPair p.val q.val a b ∧ Φ (permute A g q) = y := by
  obtain ⟨q,he⟩ := (permute A g).surjective (Φ.symm y)
  have he' : Φ (permute A g q) = y := by rw [he, RelIso.apply_symm_apply]
  rw [← he'] at hy
  have h := (edge_iff A g p q).mpr (Φ.map_adj_iff.mp hy)
  obtain ⟨a,b,hp⟩ := h
  exact ⟨q,a,b,hp,he'⟩

variable [Fintype W] (hk : 3 ≤ k) (hG : G.Connected) (hH : H.Connected)
include hk hG hH

theorem carry (v : W) {p q : State G k A} {a b : Fin k}
    (h : HasPair p.val q.val a b) (c : Fin k) (g : Perm (Fin k)) :
    (out A D Φ v p g = c ∨ out A D Φ v p (g * swap a b) = c) ↔
    (out A D Φ v q g = c ∨ out A D Φ v q (g * swap a b) = c) := by
  obtain ⟨x⟩ := hG.nonempty
  let C := G.connectedComponentMk x
  have hU : Region.component C = Region.whole G := by
    have he : C.supp = Set.univ := Set.eq_univ_of_forall fun y => ConnectedComponent.sound (hG y x)
    unfold Region.component Region.whole
    congr 1
  obtain ⟨hab,S,hs,hq⟩ := h
  have hsub : S ⊆ C.supp := fun y _ => ConnectedComponent.sound (hG y x)
  obtain ⟨t,ht⟩ := (Hexagon.lemma_3_1 G H k hk A D Φ C v c).1 p q a b hab S hs hsub hq
  let f := KempeTransport.indicator A D Φ v c
  have hm (r : State G k A) : KempeComparison.P A (Region.component C) f r = 1 / (k : ℝ) :=
    (KempeCell.orbit_data A D Φ hk hH C v c r).2
  change ∀ σ, f (palette A (Region.component C) σ p) - f (palette A (Region.component C) σ q) =
    KempeComparison.P A (Region.component C) f p - KempeComparison.P A (Region.component C) f q +
      t (σ a) - t (σ b) at ht
  rw [hm,hm,hU] at ht
  have h₁ := ht g
  have h₂ := ht (g * swap a b)
  rw [Perm.mul_apply,Perm.mul_apply,swap_apply_left,swap_apply_right] at h₂
  let I := fun z : Fin k => if z = c then (1 : ℝ) else 0
  have eq : I (out A D Φ v p g) + I (out A D Φ v p (g * swap a b)) =
      I (out A D Φ v q g) + I (out A D Φ v q (g * swap a b)) := by
    change f (permute A g p) + f (permute A (g * swap a b) p) =
      f (permute A g q) + f (permute A (g * swap a b) q)
    unfold permute
    linarith only [h₁,h₂]
  have pos (i j : Fin k) : (i = c ∨ j = c) ↔ 0 < I i + I j := by
    by_cases hi : i = c <;> by_cases hj : j = c <;> simp [I,hi,hj]
  rw [pos,pos,eq]

theorem choice_on_edge (v : W) {p q : State G k A} {a b : Fin k}
    (h : HasPair p.val q.val a b) (g : Perm (Fin k)) :
    out A D Φ v q g = out A D Φ v p g ∨
      out A D Φ v q g = out A D Φ v p (g * swap a b) := by
  exact ((carry A D Φ hk hG hH v (p := p) (q := q) h (out A D Φ v q g) g).mpr
    (Or.inl rfl)).imp Eq.symm Eq.symm

#print axioms KempePair.recolour
#print axioms KempePair.pull_neighbour
#print axioms KempePair.carry
end KempePair
