module

public import PairBase

@[expose] public section

/-! The binary mark on edges and its pointwise consequences. -/
open SimpleGraph KempePilot KempePair KempeModel
open scoped Classical
noncomputable section
namespace KempeMark
variable {V : Type*} {G : SimpleGraph V} {k : ℕ}
variable {p q r : G.Coloring (Fin k)} {u v : V} {d : Fin k}

def Mark (d : Fin k) (p q : G.Coloring (Fin k)) : Prop := ∃ a, HasPair p q d a

lemma Mark.move (h : Mark d p q) : Move p q := by
  obtain ⟨a,ha⟩ := h
  exact ⟨d,a,ha⟩

lemma Mark.touch (h : Mark d p q) (hu : q u ≠ p u) : p u = d ∨ q u = d := by
  obtain ⟨a,_,S,hS,hf⟩ := h
  have hs : u ∈ S := by
    by_contra hn
    exact hu (by simp [hf,KempePilot.flip,hn])
  rcases hS.subset hs with hd | ha
  · exact Or.inl hd
  · exact Or.inr (by simp [hf,KempePilot.flip,hs,ha])

lemma Mark.keep (h : Mark d p q) (hp : p u ≠ d) (hq : q u ≠ d) : q u = p u := by
  by_contra hn
  exact (h.touch hn).elim hp hq

lemma mark_of_change (h : Move p q) (hu : q u ≠ p u) (hd : p u = d ∨ q u = d) :
    Mark d p q := by
  obtain ⟨S,hS,_,hf⟩ := normalize_move h u (q u) hu rfl
  have pair : HasPair p q (p u) (q u) := ⟨hu.symm,S,hS,hf⟩
  rcases hd with rfl | rfl
  · exact ⟨_,pair⟩
  · exact ⟨_,reverse_pair pair⟩

lemma Mark.symm (h : Mark d p q) : Mark d q p := by
  have diff : ∃ x, q x ≠ p x := by
    by_contra! he
    exact h.move.ne (DFunLike.ext _ _ he).symm
  obtain ⟨x,hx⟩ := diff
  exact mark_of_change h.move.symm hx.symm (h.touch hx).symm

lemma return_root (h : Move p q) (e : Move q r) (hu : q u ≠ p u) (hr : r u = p u) :
    r = p :=
  (unique_neighbor q u (p u) hu.symm).unique ⟨e,hr⟩ ⟨h.symm,rfl⟩

lemma other_fixed (h : Mark d p q) (g : Mark d p r) (hne : q ≠ r)
    (hp : p u ≠ d) (hq : q u = d) : r u = p u := by
  apply g.keep hp
  intro hr
  exact hne ((unique_neighbor p u d hp.symm).unique ⟨h.move,hq⟩ ⟨g.move,hr⟩)

#print axioms KempeMark.Mark.touch
#print axioms KempeMark.Mark.symm
#print axioms KempeMark.other_fixed
end KempeMark
