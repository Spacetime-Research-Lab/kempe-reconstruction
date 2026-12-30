module

public import PairForms

@[expose] public section

/-! One output permutation works on every edge, including when the
target graph has a single vertex. -/
open Equiv SimpleGraph KempePilot KempeModel KempePalette KempeMatching
open scoped Classical
noncomputable section
namespace KempePair
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
variable [Fintype V]
variable (A : (graph G k).ConnectedComponent) (D : (graph H k).ConnectedComponent)
variable (Φ : (graph G k).induce A.supp ≃g (graph H k).induce D.supp)
variable (hk : 3 ≤ k) (hG : G.Connected) (hH : H.Connected)

def SendsPairs (π : Perm (Fin k)) : Prop :=
  ∀ (p q : State G k A) (a b : Fin k), HasPair p.val q.val a b →
    HasPair (Φ p).val (Φ q).val (π a) (π b)

lemma row_base {v : W} {π : Perm (Fin k)} {s : State G k A → Fin k}
    (h : RowAt A D Φ v π s) (p : State G k A) : (Φ p).val v = π (s p) :=
  (at_one A D Φ v p).symm.trans (h p 1)

include hk in
lemma row_adj {u v : W} (e : H.Adj u v) {π ρ : Perm (Fin k)}
    {s t : State G k A → Fin k} (hu : RowAt A D Φ u π s) (hv : RowAt A D Φ v ρ t) :
    π = ρ := by
  have diff : ∃ p, s p ≠ t p := by
    by_contra! he
    let p := rootState A
    obtain ⟨d,hd,hd'⟩ := KempeCell.third hk ((Φ p).val u) ((Φ p).val v)
    obtain ⟨z,_,hz,_,hfix⟩ := recolour D (Φ p) e d hd
    obtain ⟨q,rfl⟩ := Φ.surjective z
    have h := hfix hd'
    rw [row_base A D Φ hv,row_base A D Φ hv] at h
    apply hd
    rw [row_base A D Φ hu,he,← ρ.injective h,← he,← row_base A D Φ hu]
    exact hz
  obtain ⟨p,hp⟩ := diff
  apply separate hp
  intro g
  rw [← hu p g, ← hv p g]
  exact (Φ (permute A g p)).val.valid e

variable [Fintype W]
include hk hG hH

theorem row_pair (π : Perm (Fin k)) (hall : ∀ v, ∃ s, RowAt A D Φ v π s) :
    SendsPairs A D Φ π := by
  intro p q a b h
  have hm : Move (Φ p).val (Φ q).val :=
    Φ.map_adj_iff.mpr (show Move p.val q.val from ⟨a,b,h⟩)
  have diff : ∃ v, (Φ p).val v ≠ (Φ q).val v := by
    by_contra! he
    exact hm.ne (DFunLike.ext _ _ he)
  obtain ⟨v,hv⟩ := diff
  obtain ⟨s,hs⟩ := hall v
  have choice := choice_on_edge A D Φ hk hG hH v (p := p) (q := q) h 1
  rw [at_one,at_one,one_mul,hs p] at choice
  have hq := choice.resolve_left (Ne.symm hv)
  have hp := row_base A D Φ hs p
  have pair : HasPair (Φ p).val (Φ q).val ((Φ p).val v) ((Φ q).val v) :=
    by
      obtain ⟨S,hS,_,he⟩ := normalize_move hm v ((Φ q).val v) hv.symm rfl
      exact ⟨hv,S,hS,he⟩
  have mem : s p = a ∨ s p = b := by
    by_contra! hne
    rw [swap_apply_of_ne_of_ne hne.1 hne.2] at hq
    exact hv (hp.trans hq.symm)
  rw [hp,hq] at pair
  rcases mem with ha | hb
  · rw [ha,swap_apply_left] at pair
    exact pair
  · rw [hb,swap_apply_right] at pair
    exact reverse_pair pair

theorem rows (h : ∀ v, Row A D Φ v) :
    ∃ π, (∀ v, ∃ s, RowAt A D Φ v π s) ∧ SendsPairs A D Φ π := by
  obtain ⟨u⟩ := hH.nonempty
  obtain ⟨π,s,hs⟩ := h u
  have all : ∀ v, ∃ t, RowAt A D Φ v π t := by
    apply propagate (P := fun v => ∃ t, RowAt A D Φ v π t) hH _ (u := u) ⟨s,hs⟩
    intro x y e hx
    obtain ⟨t,ht⟩ := hx
    obtain ⟨ρ,r,hr⟩ := h y
    rw [row_adj A D Φ hk e ht hr]
    exact ⟨r,hr⟩
  exact ⟨π,all,row_pair A D Φ hk hG hH π all⟩

#print axioms KempePair.row_adj
#print axioms KempePair.row_pair
#print axioms KempePair.rows
end KempePair
