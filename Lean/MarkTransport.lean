module

public import MarkStatement
public import PairRows

@[expose] public section

/-! The same isomorphism as in the row case transports the binary mark
in both directions. This gives the class graph comparison in Section 6. -/
open SimpleGraph KempePilot KempePair KempeModel
open scoped Classical
noncomputable section
namespace KempeMark
variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

lemma mark_iff {p q : G.Coloring (Fin k)} {a b d : Fin k} (h : HasPair p q a b) :
    Mark d p q ↔ d = a ∨ d = b := by
  constructor
  · intro hm
    obtain ⟨hab,S,hS,hq⟩ := h
    obtain ⟨v,hv⟩ := hS.inhabited
    have diff : q v ≠ p v := by
      rcases hS.subset hv with ha | hb
      · simp [hq,KempePilot.flip,hv,ha,Ne.symm hab]
      · simp [hq,KempePilot.flip,hv,hb,hab]
    have t := hm.touch diff
    rcases hS.subset hv with ha | hb
    · simp [hq,KempePilot.flip,hv,ha] at t
      exact t.imp Eq.symm Eq.symm
    · simp [hq,KempePilot.flip,hv,hb] at t
      exact t.symm.imp Eq.symm Eq.symm
  · rintro (rfl | rfl)
    · exact ⟨_,h⟩
    · exact ⟨_,reverse_pair h⟩

variable {W : Type*} {H : SimpleGraph W}
variable (A : (graph G k).ConnectedComponent) (D : (graph H k).ConnectedComponent)
variable (Φ : (graph G k).induce A.supp ≃g (graph H k).induce D.supp)
variable {π : Equiv.Perm (Fin k)}

theorem flag_iff (h : SendsPairs A D Φ π) (d : Fin k) (x y : State G k A) :
    flag A d x y ↔ flag D (π d) (Φ x) (Φ y) := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨_,h x y d a ha⟩
  · intro hm
    have g : Move x.val y.val := Φ.map_adj_iff.mp (Mark.move hm)
    obtain ⟨a,b,hp⟩ := g
    apply (mark_iff (d := d) (show HasPair x.val y.val a b from hp)).mpr
    exact ((mark_iff (d := π d) (h x y a b hp)).mp hm).imp
      (fun e => π.injective e) (fun e => π.injective e)

theorem row_transport (h : SendsPairs A D Φ π) (p : State G k A) (d : Fin k) :
    Nonempty (F A p d ≃g F D (Φ p) (π d)) :=
  transport Φ (flag_iff A D Φ h d) p

#print axioms KempeMark.mark_iff
#print axioms KempeMark.flag_iff
#print axioms KempeMark.row_transport
end KempeMark
