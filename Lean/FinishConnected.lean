module

public import FinishRegular
public import FinishOrder
public import PairStatement
public import MarkTransport

@[expose] public section

/-! Compare the two connected originals of a single factor. Only the
source root must omit a colour, even when the vertex counts are equal. -/
open SimpleGraph KempePilot KempeModel
open scoped Classical
noncomputable section
namespace KempeFinish
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k l : ℕ}
open KempeMark KempePair
variable (A : (graph G k).ConnectedComponent) (D : (graph H k).ConnectedComponent)
variable (Φ : (graph G k).induce A.supp ≃g (graph H k).induce D.supp)
variable (p : State G k A) (d : Fin k) (hd : ∀ v, p.val v ≠ d)
include hd D Φ

theorem rows_compare [Fintype V] [Fintype W] (π : Equiv.Perm (Fin k))
    (h : SendsPairs A D Φ π) : Comparison G H := by
  obtain ⟨_,⟨i⟩⟩ := (Hexagon.lemma_5_1 G k A p d).2.2 hd
  obtain ⟨j⟩ := row_transport A D Φ h p d
  let f : F D (Φ p) (π d) ≃g G := j.symm.trans i
  have hc := Nat.card_congr f.toEquiv
  obtain ⟨hle,he,_⟩ := Hexagon.lemma_5_1 H k D (Φ p) (π d)
  refine ⟨hc.symm.le.trans hle,fun ht => ?_⟩
  obtain ⟨e,he'⟩ := he (hc.trans ht)
  exact ⟨e.trans f.toEquiv,fun u v huv => f.map_adj_iff.mpr (he' u v huv)⟩

theorem columns_compare [Fintype V] [Fintype W] (ha : Regular A) (hb : Regular D) :
    Comparison G H := by
  obtain ⟨hc,complete⟩ := regular_source A ha p d hd
  have hle := regular_lower D hb (Φ p)
  refine ⟨by omega,fun he => ?_⟩
  let e : W ≃ V := Fintype.equivOfCardEq (by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at he
    exact he.symm)
  exact ⟨e,fun u v huv => complete _ _ (e.injective.ne huv.ne)⟩

theorem connected_compare [Fintype V] [Fintype W] (hG : G.Connected) (hH : H.Connected)
    (hk : 3 ≤ k) : Comparison G H := by
  obtain ⟨types,rows,cols⟩ := Hexagon.proposition_4_2 G H hG hH k hk A D Φ
  rcases types with hr | hcol
  · obtain ⟨π,_,hπ⟩ := rows hr
    exact rows_compare A D Φ p d hd π hπ
  · exact columns_compare A D Φ p d hd (cols hcol).1 (cols hcol).2

#print axioms KempeFinish.rows_compare
#print axioms KempeFinish.columns_compare
#print axioms KempeFinish.connected_compare
end KempeFinish
