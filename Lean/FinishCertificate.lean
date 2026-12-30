module

public import FinishSpec
public import FinishStatement

@[expose] public section

/-! Relate the independent component-membership rule to the pilot move
and bind the checked theorem to the separate mathlib-only statement. -/
open SimpleGraph KempePilot
open scoped Classical
noncomputable section
namespace Hexagon
universe u v
variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

lemma exchange_value (p : G.Coloring (Fin k)) (a b : Fin k) (hne : a ≠ b)
    (C : (G.induce (pairSet p a b)).ConnectedComponent) (x : V) :
    KempePilot.flip p a b (Subtype.val '' C.supp) x =
      if ∃ hx : p x = a ∨ p x = b, (⟨x,hx⟩ : pairSet p a b) ∈ C.supp
        then (if p x = a then b else a) else p x := by
  have mem : x ∈ Subtype.val '' C.supp ↔
      ∃ hx : p x = a ∨ p x = b, (⟨x,hx⟩ : pairSet p a b) ∈ C.supp := by
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · rintro ⟨hx,h⟩
      exact ⟨⟨x,hx⟩,h,rfl⟩
  unfold KempePilot.flip
  rw [if_congr mem rfl rfl]
  split
  · rename_i he
    obtain ⟨hx,_⟩ := he
    rcases hx with ha | hb
    · simp [ha]
    · simp [hb,Ne.symm hne]
  · rfl

theorem exchange_iff (p q : G.Coloring (Fin k)) :
    (graph G k).Adj p q ↔ HexagonSpec.Exchange p q := by
  constructor
  · rintro ⟨a,b,hn,S,⟨C,rfl⟩,hq⟩
    exact ⟨a,b,hn,C,fun x => (hq x).trans (exchange_value p a b hn C x)⟩
  · rintro ⟨a,b,hn,C,hq⟩
    exact ⟨a,b,hn,_,⟨C,rfl⟩,fun x => (hq x).trans (exchange_value p a b hn C x).symm⟩

theorem certificate : HexagonSpec.Statement.{u,v} := by
  intro X Y _ _ _ _ F H m n R S hF hH hr hs e
  have rr : R = graph F m := SimpleGraph.ext (by
    funext p q
    exact propext ((hr p q).trans (exchange_iff p q).symm))
  have ss : S = graph H n := SimpleGraph.ext (by
    funext p q
    exact propext ((hs p q).trans (exchange_iff p q).symm))
  subst R
  subst S
  exact theorem_1_1 F H m n hF hH e

#print axioms Hexagon.exchange_iff
#print axioms Hexagon.certificate
end Hexagon
