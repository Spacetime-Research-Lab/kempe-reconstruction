module

public import MixedRows
public import MixedCount
public import FinishComparison

@[expose] public section

/-! Use the first matching only. A target component of full chromatic
number forces both a source clique and a strict local order increase. -/
open SimpleGraph KempePilot KempeModel KempeMatching KempeFinish
open scoped Classical
noncomputable section
namespace KempeMixed
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}

theorem full_factor (H : SimpleGraph W) (hk : 2 ≤ k) (hH : H.chromaticNumber = k) :
    Nonempty {C : H.ConnectedComponent // (H.induce C.supp).chromaticNumber = k} := by
  cases k with
  | zero => omega
  | succ n =>
    rw [Nat.cast_succ,chromaticNumber_eq_iff_colorable_not_colorable,
      colorable_iff_forall_connectedComponent,colorable_iff_forall_connectedComponent] at hH
    obtain ⟨C,hC⟩ := not_forall.mp hH.2
    refine ⟨C,?_⟩
    rw [Nat.cast_succ,chromaticNumber_eq_iff_colorable_not_colorable]
    exact ⟨hH.1 C,hC⟩

lemma compare_strict (h : Comparison G H) (hg : G.chromaticNumber < k)
    (hh : H.chromaticNumber = k) : Nat.card V < Nat.card W := by
  refine lt_of_le_of_ne h.1 fun he => ?_
  obtain ⟨e,he'⟩ := h.2 he
  let f : H →g G := ⟨e,fun {x y} ha => he' x y ha⟩
  exact hg.not_ge (hh ▸ chromaticNumber_mono_of_hom f)

theorem matched [Fintype V] [Fintype W] (hk : 3 ≤ k)
    (A : (graph G k).ConnectedComponent) (D : (graph H k).ConnectedComponent)
    (Φ : (graph G k).induce A.supp ≃g (graph H k).induce D.supp)
    (p : State G k A) (d : Fin k) (hd : ∀ v, p.val v ≠ d)
    (hH : H.chromaticNumber = k) :
    HasClique G (k-1) ∧ Nat.card V + Nat.card {C : H.ConnectedComponent //
      (H.induce C.supp).chromaticNumber = k} ≤ Nat.card W := by
  obtain ⟨_,_,_,σ,i,_⟩ := Hexagon.proposition_3_3 G H k hk A D Φ
  have cmp (C : G.ConnectedComponent) :
      Comparison (G.induce C.supp) (H.induce (σ C).supp) :=
    connected_compare (factorComponent A C) (factorComponent D (σ C))
      (i C) (coord A C p) d (fun x => hd x.val)
      C.connected_toSimpleGraph (σ C).connected_toSimpleGraph hk
  constructor
  · obtain ⟨J,hJ⟩ := full_factor H (by omega) hH
    obtain ⟨C,rfl⟩ := σ.surjective J
    obtain ⟨s,hs⟩ := connected_clique (factorComponent A C) (factorComponent D (σ C))
      (i C) (coord A C p) d (fun x => hd x.val)
      C.connected_toSimpleGraph (σ C).connected_toSimpleGraph hk hJ
    exact ⟨fun i => (s i).val,hs⟩
  · let _ := Fintype.ofFinite G.ConnectedComponent
    let _ := Fintype.ofFinite H.ConnectedComponent
    let a (J : H.ConnectedComponent) := Nat.card (σ.symm J).supp
    have ha : ∑ J, a J = Nat.card V :=
      (Equiv.sum_comp σ.symm (fun C => Nat.card C.supp)).trans (total G)
    rw [← ha]
    refine add_bound H k a ?_ ?_
    · intro J
      obtain ⟨C,rfl⟩ := σ.surjective J
      simp only [a, Equiv.symm_apply_apply]
      exact (cmp C).1
    · intro J hJ
      obtain ⟨C,rfl⟩ := σ.surjective J
      simp only [a, Equiv.symm_apply_apply]
      apply compare_strict (cmp C) _ hJ
      exact (spare_iff _ _).mpr ⟨(coord A C p).val,d,fun x => hd x.val⟩

#print axioms KempeMixed.full_factor
#print axioms KempeMixed.matched
end KempeMixed
