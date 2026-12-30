module

public import MarkTriangle
public import PairBase

@[expose] public section

/-! Singleton recolourings and a marked square at an unused colour. -/
open SimpleGraph KempePilot KempePair
open scoped Classical
noncomputable section
namespace KempeMark

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}
variable {p q r : G.Coloring (Fin k)} {u v : V} {d : Fin k}

lemma isolated_move (hd : d ≠ p u) (hi : ∀ x, G.Adj u x → p x ≠ d) :
    ∃ q, HasPair p q d (p u) ∧ Single p q u ∧ q u = d := by
  obtain ⟨q,⟨hm,hq⟩,_⟩ := unique_neighbor p u d hd
  obtain ⟨S,hS,hu,hflip⟩ := normalize_move hm u d hd hq
  have iso (x : V) (e : G.Adj u x) (hx : x ∈ S) : False :=
    (hS.subset hx).elim (p.valid e).symm (hi x e)
  refine ⟨q,reverse_pair ⟨hd.symm,S,hS,hflip⟩,⟨?_,?_⟩,hq⟩
  · exact fun he => hd (hq.symm.trans he)
  · intro x hne
    have hx : x ∉ S := fun h => hne (block_single hS hu iso x h)
    simp [hflip,KempePilot.flip,hx]

lemma single_move (h : Single p q u) : HasPair p q (p u) (q u) := by
  have hi (x : V) (e : G.Adj u x) : p x ≠ q u := by
    rw [← h.2 x e.ne.symm]
    exact (q.valid e).symm
  obtain ⟨r,hm,hs,he⟩ := isolated_move h.1 hi
  have eq : r = q := by
    refine DFunLike.ext _ _ fun x => ?_
    by_cases hx : x = u
    · exact hx.symm ▸ he
    · exact (hs.2 x hx).trans (h.2 x hx).symm
  subst r
  exact reverse_pair hm

theorem square (hp : ∀ x, p x ≠ d) (hu : Single p q u) (hv : Single p r v)
    (hq : q u = d) (hr : r v = d) (hne : u ≠ v) (hn : ¬ G.Adj u v) :
    ∃ s, s ≠ p ∧ HasPair q s d (q v) ∧ HasPair r s d (r u) := by
  have hi (x : V) (e : G.Adj v x) : q x ≠ d := by
    have hx : x ≠ u := fun h => hn (h ▸ e.symm)
    rw [hu.2 x hx]
    exact hp x
  have hj (x : V) (e : G.Adj u x) : r x ≠ d := by
    have hx : x ≠ v := fun h => hn (h ▸ e)
    rw [hv.2 x hx]
    exact hp x
  obtain ⟨s,hs,hsv,he⟩ := isolated_move (p := q) (u := v) (d := d)
    (by rw [hu.2 v hne.symm]; exact (hp v).symm) hi
  obtain ⟨t,ht,htu,hf⟩ := isolated_move (p := r) (u := u) (d := d)
    (by rw [hv.2 u hne]; exact (hp u).symm) hj
  have eq : s = t := by
    refine DFunLike.ext _ _ fun x => ?_
    by_cases hx : x = u
    · subst x
      rw [hsv.2 u hne,hq,hf]
    by_cases hy : x = v
    · subst x
      rw [htu.2 v hne.symm,hr,he]
    rw [hsv.2 x hy,hu.2 x hx,htu.2 x hx,hv.2 x hy]
  subst t
  refine ⟨s,?_,hs,ht⟩
  intro h
  rw [h] at he
  exact hp v he

#print axioms KempeMark.isolated_move
#print axioms KempeMark.single_move
#print axioms KempeMark.square
end KempeMark
