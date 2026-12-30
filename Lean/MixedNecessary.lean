module

public import MixedTwo
public import MixedFactors

@[expose] public section

/-! Unrestricted targets. This covers every finite vertex type, including
those in a different universe from the source. -/
open SimpleGraph KempePilot KempeFinish
open scoped Classical
noncomputable section
namespace KempeMixed
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k n : ℕ}

theorem clique_iff : HasClique G n ↔ ∃ t, G.IsNClique n t := by
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨Finset.univ.image s, ?_,?_⟩
    · intro x hx y hy hne
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      exact hs i j (fun he => hne (congrArg s he))
    · rw [Finset.card_image_of_injective _ (clique_inj hs),Finset.card_univ,Fintype.card_fin]
  · rintro ⟨t,ht⟩
    let f := (Finset.equivFinOfCardEq ht.card_eq).symm
    exact ⟨fun i => (f i).val,fun i j hij => ht.isClique (f i).property (f j).property
      (fun he => hij (f.injective (Subtype.ext he)))⟩

theorem numeric_iff [Finite V] (hk : 2 ≤ k) (hg : G.chromaticNumber < k) :
    HasClique G (k-1) ↔ G.cliqueNum = k-1 ∧ G.chromaticNumber = ↑(k-1 : ℕ) := by
  have hu : G.chromaticNumber ≤ ↑(k-1 : ℕ) := by
    apply Order.le_of_lt_add_one
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    exact hg
  constructor
  · intro hc
    obtain ⟨s,hs⟩ := clique_iff.mp hc
    have hl : k-1 ≤ G.cliqueNum := hs.card_eq ▸ hs.isClique.card_le_cliqueNum
    have hm : (G.cliqueNum : ℕ∞) ≤ G.chromaticNumber := cliqueNum_le_chromaticNumber
    exact ⟨le_antisymm (Nat.cast_le.mp (hm.trans hu)) hl,
      le_antisymm hu ((Nat.cast_le.mpr hl).trans hm)⟩
  · rintro ⟨he,_⟩
    rw [clique_iff, ← he]
    exact G.exists_isNClique_cliqueNum

theorem necessity [Finite V] [Finite W] [Nonempty V] [Nonempty W] (hk : 2 ≤ k)
    (hg : G.chromaticNumber < k) (hh : H.chromaticNumber = k)
    (e : graph G k ≃g graph H k) :
    HasClique G (k-1) ∧ Nat.card V + Nat.card {C : H.ConnectedComponent //
      (H.induce C.supp).chromaticNumber = k} ≤ Nat.card W ∧ Nat.card V < Nat.card W := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  let T := {C : H.ConnectedComponent // (H.induce C.supp).chromaticNumber = k}
  have aux : HasClique G (k-1) ∧ Nat.card V + Nat.card T ≤ Nat.card W := by
    by_cases h : k = 2
    · subst k
      obtain ⟨x⟩ := ‹Nonempty V›
      exact ⟨⟨fun _ => x,fun i j hij => False.elim (hij (by omega))⟩,
        two_bound G H hg e⟩
    obtain ⟨p,d,hd⟩ := (spare_iff G k).mp hg
    exact matched (by omega) ((graph G k).connectedComponentMk p)
      ((graph H k).connectedComponentMk (e p)) (atRoot e p) ⟨p,rfl⟩ d hd hh
  let _ : Nonempty T := full_factor H hk hh
  have pos : 0 < Nat.card T := Nat.card_pos
  exact ⟨aux.1,aux.2,lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) aux.2⟩

#print axioms KempeMixed.clique_iff
#print axioms KempeMixed.numeric_iff
#print axioms KempeMixed.necessity
end KempeMixed
