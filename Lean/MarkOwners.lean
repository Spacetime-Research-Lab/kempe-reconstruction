module

public import MarkRule
public import MarkSquare

@[expose] public section

/-! Each marked neighbour has at least one indexing vertex. The sets of
indices agree within a class and are disjoint across distinct classes. -/
open SimpleGraph KempePilot KempePair KempeModel
open scoped Classical
noncomputable section
namespace KempeMark
variable {V : Type*} {G : SimpleGraph V} {k : ℕ}
variable {p q r : G.Coloring (Fin k)} {u v : V} {d : Fin k}

def Index (d : Fin k) (p q : G.Coloring (Fin k)) (u : V) : Prop :=
  q u ≠ p u ∧ (p u = d → Single p q u)

theorem has_index (h : Mark d p q) : ∃ u, Index d p q u := by
  by_cases hex : ∃ u, q u ≠ p u ∧ p u ≠ d
  · obtain ⟨u,hq,hu⟩ := hex
    exact ⟨u,hq,fun e => (hu e).elim⟩
  have diff : ∃ u, q u ≠ p u := by
    by_contra! he
    exact h.move.ne (DFunLike.ext _ _ he).symm
  obtain ⟨u,hu⟩ := diff
  refine ⟨u,hu,fun hd => ⟨hu,?_⟩⟩
  obtain ⟨S,hS,hs,hf⟩ := normalize_move h.move u (q u) hu rfl
  have iso (v : V) (e : G.Adj u v) (hv : v ∈ S) : False := by
    have hn := (p.valid e).symm
    have hpv : p v = q u :=
      (show p v = p u ∨ p v = q u from hS.subset hv).resolve_left hn
    have hqv : q v = p u := by
      rw [hf v]
      simp [KempePilot.flip,hv,hpv]
    exact hex ⟨v,fun he => hn (he.symm.trans hqv),hd ▸ hn⟩
  intro x hx
  have hout : x ∉ S := fun hin => hx (block_single hS hs iso x hin)
  rw [hf x]
  simp [KempePilot.flip,hout]

lemma index_step (h : Mark d p q) (g : Mark d p r) (e : Move q r)
    (hu : Index d p q u) : Index d p r u := by
  have hs := (triangle h.move g.move e hu.1).2
  exact ⟨hs.1,fun _ => hs⟩

lemma index_clique (h : Mark d p q) (g : Mark d p r) (hu : Index d p q u)
    (hv : Index d p r u) (hne : q ≠ r) : Move q r := by
  have hd : p u = d := by
    by_contra hn
    have hq := (h.touch hu.1).resolve_left hn
    exact hv.1 (other_fixed h g hne hn hq)
  have fix (x) (hx : x ≠ u) := ((hv.2 hd).2 x hx).trans ((hu.2 hd).2 x hx).symm
  have diff : r u ≠ q u := by
    intro he
    apply hne
    symm
    refine DFunLike.ext _ _ fun x => ?_
    by_cases hx : x = u
    · rwa [hx]
    exact fix x hx
  exact ⟨_,_,single_move (show Single q r u from ⟨diff,fix⟩)⟩

lemma spare_single (hp : ∀ x, p x ≠ d) (h : Mark d p q) (hu : Index d p q u) :
    Single p q u ∧ q u = d := by
  have he := (h.touch hu.1).resolve_left (hp u)
  obtain ⟨r,hr,hs,hru⟩ := isolated_move (hp u).symm (fun x _ => hp x)
  have eq := (unique_neighbor p u d (hp u).symm).unique
    ⟨h.move,he⟩ ⟨(show Mark d p r from ⟨_,hr⟩).move,hru⟩
  exact ⟨eq.symm ▸ hs,he⟩

#print axioms KempeMark.has_index
#print axioms KempeMark.index_step
#print axioms KempeMark.index_clique
#print axioms KempeMark.spare_single
end KempeMark
