module

public import PairColumns

@[expose] public section

/-! A bijective orbit map at every state expresses transitivity and
freeness together. Transport to the target uses conjugation and inversion. -/
open Equiv SimpleGraph KempePilot KempeModel KempePalette KempeMatching
open scoped Classical
noncomputable section
namespace KempePair
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
variable [Fintype V] [Fintype W]
variable (A : (graph G k).ConnectedComponent) (D : (graph H k).ConnectedComponent)
variable (Φ : (graph G k).induce A.supp ≃g (graph H k).induce D.supp)
variable (hk : 3 ≤ k) (hG : G.Connected) (hH : H.Connected)

def Regular : Prop :=
  ∀ p : State G k A, Function.Bijective (fun g : Perm (Fin k) => permute A g p)

omit [Fintype W] in
include hH in
theorem source_regular (j : W → Fin k) (π : State G k A → Perm (Fin k))
    (h : ∀ v, ColAt A D Φ v (j v) π) : Regular A := by
  intro p
  constructor
  · intro g f he
    change permute A g p = permute A f p at he
    obtain ⟨v⟩ := hH.nonempty
    have eq : g.symm = f.symm := by
      refine Equiv.ext fun x => ?_
      let t := swap x (j v)
      have ht : t.symm (j v) = x := swap_apply_right _ _
      have hg : out A D Φ v p (t * g) = out A D Φ v p (t * f) := by
        simp only [out,map_mul,Perm.mul_apply,he]
      rw [h v p _,h v p _] at hg
      have hi := (π p).injective hg
      change g.symm (t.symm (j v)) = f.symm (t.symm (j v)) at hi
      rwa [ht] at hi
    exact congrArg Equiv.symm eq
  · intro q
    let g := (π q).symm * π p
    refine ⟨g,Φ.injective (Subtype.ext (DFunLike.ext _ _ fun v => ?_))⟩
    change out A D Φ v p g = (Φ q).val v
    rw [← at_one A D Φ v q,h v p g,h v q 1]
    change π p ((π p).symm (π q (j v))) = π q (j v)
    rw [Equiv.apply_symm_apply]

theorem target_regular (j : W → Fin k) (π : State G k A → Perm (Fin k))
    (h : ∀ v, ColAt A D Φ v (j v) π) (hr : Regular A) : Regular D := by
  intro y
  obtain ⟨p,rfl⟩ := Φ.surjective y
  have tr (f : Perm (Fin k)) :
      permute D f (Φ p) = Φ (permute A ((π p)⁻¹ * f⁻¹ * π p) p) := by
    refine Subtype.ext (DFunLike.ext _ _ fun v => ?_)
    rw [permute_apply]
    change f ((Φ p).val v) = out A D Φ v p ((π p)⁻¹ * f⁻¹ * π p)
    rw [← at_one A D Φ v p,h v p 1,h v p _]
    change f (π p (j v)) = π p ((π p).symm (f (π p (j v))))
    rw [Equiv.apply_symm_apply]
  constructor
  · intro f g he
    change permute D f (Φ p) = permute D g (Φ p) at he
    rw [tr,tr] at he
    have e := (hr p).1 (Φ.injective he)
    exact inv_injective (mul_left_cancel (mul_right_cancel e))
  · intro z
    obtain ⟨q,rfl⟩ := Φ.surjective z
    obtain ⟨g,hg⟩ := (hr p).2 q
    change permute A g p = q at hg
    refine ⟨π p * g⁻¹ * (π p)⁻¹,?_⟩
    change permute D _ (Φ p) = _
    rw [tr]
    simp [mul_assoc,hg]

include hk hG hH in
theorem column_orbits (h : ∀ v, Col A D Φ v) : Regular A ∧ Regular D := by
  obtain ⟨j,π,hπ⟩ := columns A D Φ hk hG hH h
  have hr := source_regular A D Φ hH j π hπ
  exact ⟨hr,target_regular A D Φ j π hπ hr⟩

#print axioms KempePair.source_regular
#print axioms KempePair.target_regular
#print axioms KempePair.column_orbits
end KempePair
