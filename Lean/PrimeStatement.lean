module

public import PrimeSquare

@[expose] public section

/-!
Corollary 3.4 of Hexagon 2612.11655v1.
Proposition 3.3 forbids a mixed first output on the square.
-/
open SimpleGraph Equiv KempePilot KempeModel KempeMatching
open scoped Classical
noncomputable section
namespace KempePrime
variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

lemma tag_equal {x y : Bool × V} (w : (twice G).Walk x y) : x.1 = y.1 := by
  induction w with
  | nil => rfl
  | cons e _ ih => exact e.1.trans ih

variable [Fintype V] (A : (graph G k).ConnectedComponent)
variable (hG : G.Connected) (hk : 3 ≤ k)
include hG hk

/-- The first output copy is determined by a single input copy. -/
theorem single_side (Φ : piece (square A) ≃g piece (square A)) :
    ∃ i, ∀ p q : (square A).supp, side p.val i = side q.val i →
      side (Φ p).val false = side (Φ q).val false := by
  let D := square A
  obtain ⟨_,_,_,σ,F,hF⟩ := Hexagon.proposition_3_3 (twice G) (twice G) k hk D D Φ
  obtain ⟨x⟩ := hG.nonempty
  obtain ⟨C,hC⟩ := σ.surjective ((twice G).connectedComponentMk (false,x))
  obtain ⟨z,hz⟩ := C.nonempty_supp
  refine ⟨z.1,fun p q he => ?_⟩
  have hin : coord D C p = coord D C q := by
    apply (coord_eq D C p q).mpr
    rintro ⟨i,v⟩ hv
    have hi : i = z.1 := tag_equal (C.reachable_of_mem_supp hv hz).some
    subst i
    exact DFunLike.congr_fun he v
  have hout : coord D (σ C) (Φ p) = coord D (σ C) (Φ q) := by
    rw [← hF p C, ← hF q C, hin]
  let left : G →g twice G := ⟨Prod.mk false,fun e => ⟨rfl,e⟩⟩
  refine DFunLike.ext _ _ fun v => ?_
  have hv : (false,v) ∈ (σ C).supp := by
    rw [hC]
    exact ConnectedComponent.sound ((hG v x).map left)
  exact (coord_eq D (σ C) (Φ p) (Φ q)).mp hout _ hv

theorem no_product {X Y : Type*} [Nontrivial X] [Nontrivial Y]
    (P : SimpleGraph X) (Q : SimpleGraph Y) : ¬ Nonempty (piece A ≃g box P Q) := by
  rintro ⟨e⟩
  obtain ⟨f,⟨p,q,he,hne⟩,⟨r,s,he',hne'⟩⟩ := mixed e
  let d := squareIso A
  let Φ := (d.symm.trans f).trans d
  have out (t : PairState A) : side (Φ (d t)).val false = (f t).1.val := by
    change side (d (f (d.symm (d t)))).val false = _
    rw [RelIso.symm_apply_apply]
    exact side₀ _ _
  obtain ⟨i,hi⟩ := single_side A hG hk Φ
  cases i
  · have h : side (d p).val false = side (d q).val false :=
      (side₀ p.1.val p.2.val).trans ((congrArg Subtype.val he).trans (side₀ q.1.val q.2.val).symm)
    exact hne (Subtype.ext ((out p).symm.trans ((hi _ _ h).trans (out q))))
  · have h : side (d r).val true = side (d s).val true :=
      (side₁ r.1.val r.2.val).trans ((congrArg Subtype.val he').trans (side₁ s.1.val s.2.val).symm)
    exact hne' (Subtype.ext ((out r).symm.trans ((hi _ _ h).trans (out s))))

lemma nontrivial_piece : Nontrivial A.supp := by
  let _ : Nonempty V := hG.nonempty
  obtain ⟨g,hg⟩ := KempePalette.orbit_moves A (by omega) (rootState A)
  exact ⟨⟨_,_,hg⟩⟩

end KempePrime

namespace Hexagon
open KempePrime

/-- Every state component is connected, has at least two states and
admits no Cartesian decomposition with two nontrivial factors.
The supplied component already witnesses existence of a colouring. -/
theorem corollary_3_4 {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (k : ℕ) (hk : 3 ≤ k) (A : (graph G k).ConnectedComponent) :
    ((graph G k).induce A.supp).Connected ∧ Nontrivial A.supp ∧
      ∀ {X Y : Type*} [Nontrivial X] [Nontrivial Y] (P : SimpleGraph X) (Q : SimpleGraph Y),
        ¬ Nonempty ((graph G k).induce A.supp ≃g box P Q) := by
  refine ⟨A.connected_toSimpleGraph, nontrivial_piece A hG hk, ?_⟩
  intro X Y _ _ P Q
  exact no_product A hG hk P Q

#print axioms KempePrime.single_side
#print axioms KempePrime.no_product
#print axioms Hexagon.corollary_3_4
end Hexagon
