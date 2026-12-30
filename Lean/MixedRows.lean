module

public import MixedDefs
public import FinishConnected

@[expose] public section

/-! A family of marked moves through a common target vertex.
Neither the supports nor the colour pairs label the state isomorphism. -/
open SimpleGraph KempePilot KempeModel KempeMark KempePair KempeFinish
open scoped Classical
noncomputable section
namespace KempeMixed
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}

lemma only_back {p q r z : G.Coloring (Fin k)} {x : V} {d : Fin k}
    (hp : p x = d) (h : Mark d p q) (hq : q x ≠ d) (hr : r x ≠ d)
    (hne : q x ≠ r x) (hqz : Mark d q z) (hrz : Mark d r z) : z = p := by
  have hz : z x = d := by
    by_contra hn
    exact hne ((hqz.keep hq hn).symm.trans (hrz.keep hr hn))
  exact return_root h.move hqz.move (by rwa [hp]) (hz.trans hp.symm)

variable (A : (graph G k).ConnectedComponent) (D : (graph H k).ConnectedComponent)
variable (Φ : (graph G k).induce A.supp ≃g (graph H k).induce D.supp)
variable (p : State G k A) (d : Fin k) (hd : ∀ v, p.val v ≠ d)
include hd D Φ

theorem rows_clique (π : Equiv.Perm (Fin k)) (h : SendsPairs A D Φ π)
    (x : W) (hx : (Φ p).val x = π d) : HasClique G (k-1) := by
  let e := π d
  let c : Fin (k-1) ≃ {a : Fin k // a ≠ e} := Fintype.equivOfCardEq (by simp)
  have take (i : Fin (k-1)) : ∃ q : State G k A,
      flag A d p q ∧ (Φ q).val x = (c i).val := by
    have hn : (c i).val ≠ (Φ p).val x := by rw [hx]; exact (c i).property
    obtain ⟨z,⟨hm,hz⟩,_⟩ := unique_neighbor (Φ p).val x (c i).val hn
    let t : State H k D := ⟨z,D.mem_supp_of_adj_mem_supp (Φ p).property hm⟩
    obtain ⟨q,hq⟩ := Φ.surjective t
    refine ⟨q,(flag_iff A D Φ h d p q).mpr ?_,by rw [hq]; exact hz⟩
    rw [hq]
    exact mark_of_change hm (fun he => hn (hz.symm.trans he)) (Or.inl hx)
  choose q hq hval using take
  choose u hu using fun i => has_index (hq i)
  refine ⟨u,fun i j hij => ?_⟩
  have diff : (Φ (q i)).val x ≠ (Φ (q j)).val x := by
    rw [hval,hval]
    exact fun hh => hij (c.injective (Subtype.ext hh))
  obtain ⟨hi,ei⟩ := spare_single hd (hq i) (hu i)
  obtain ⟨hj,ej⟩ := spare_single hd (hq j) (hu j)
  have ne : u i ≠ u j := by
    intro hn
    rw [← hn] at ej
    have eq : q i = q j := Subtype.ext ((unique_neighbor p.val (u i) d (hd _).symm).unique
      ⟨(hq i).move,ei⟩ ⟨(hq j).move,ej⟩)
    exact diff (by rw [eq])
  by_contra hadj
  obtain ⟨s,hs,ms,ns⟩ := square hd hi hj ei ej ne hadj
  have mi : Mark d (q i).val s := ⟨_,ms⟩
  have mj : Mark d (q j).val s := ⟨_,ns⟩
  let t : State G k A := ⟨s,A.mem_supp_of_adj_mem_supp (q i).property mi.move⟩
  have tf := flag_iff A D Φ h d
  have back : (Φ t).val = (Φ p).val :=
    only_back hx ((tf _ _).mp (hq i))
      (by rw [hval]; exact (c i).property) (by rw [hval]; exact (c j).property)
      diff ((tf (q i) t).mp mi) ((tf (q j) t).mp mj)
  exact hs (congrArg Subtype.val (Φ.injective (Subtype.ext back)))

theorem connected_clique [Fintype V] [Fintype W] (hG : G.Connected) (hH : H.Connected)
    (hk : 3 ≤ k) (hχ : H.chromaticNumber = k) : HasClique G (k-1) := by
  obtain ⟨types,rows,cols⟩ := Hexagon.proposition_4_2 G H hG hH k hk A D Φ
  rcases types with hr | hcol
  · obtain ⟨π,_,hπ⟩ := rows hr
    obtain ⟨x,hx⟩ := le_chromaticNumber_iff_forall_surjective.mp hχ.ge (Φ p).val (π d)
    exact rows_clique A D Φ p d hd π hπ x hx
  · obtain ⟨hsize,hcomp⟩ := regular_source A (cols hcol).1 p d hd
    rw [Nat.card_eq_fintype_card] at hsize
    let f : Fin (k-1) ≃ V := Fintype.equivOfCardEq (by rw [Fintype.card_fin]; omega)
    exact ⟨f,fun i j hn => hcomp _ _ (f.injective.ne hn)⟩

#print axioms KempeMixed.rows_clique
#print axioms KempeMixed.connected_clique
end KempeMixed
