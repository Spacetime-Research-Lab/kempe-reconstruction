module

public import PairOrbit
public import MarkSquare

@[expose] public section

/-! Free palette orbits omit at most one colour. In a transitive orbit
with a spare colour, singleton moves force the original graph to be complete. -/
open SimpleGraph KempePilot KempeModel KempePalette KempePair KempeMark
open scoped Classical
noncomputable section
namespace KempeFinish
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}

theorem regular_lower (A : (graph G k).ConnectedComponent) (hr : Regular A)
    (p : State G k A) : k ≤ Nat.card V + 1 := by
  by_cases h : ∃ d, ∀ v, p.val v ≠ d
  · obtain ⟨d,hd⟩ := h
    let f : Option V → Fin k := fun o => match o with
      | none => d
      | some v => p.val v
    have onto : Function.Surjective f := by
      intro c
      by_cases hex : ∃ v, p.val v = c
      · obtain ⟨v,hv⟩ := hex
        exact ⟨some v,hv⟩
      have hc : ∀ v, p.val v ≠ c := fun v e => hex ⟨v,e⟩
      have fixed : permute A (Equiv.swap d c) p = permute A 1 p := by
        refine Subtype.ext (DFunLike.ext _ _ fun v => ?_)
        rw [permute_apply,permute_apply,Equiv.swap_apply_of_ne_of_ne (hd v) (hc v)]
        rfl
      have eq : Equiv.swap d c = 1 := (hr p).1 fixed
      refine ⟨none,?_⟩
      change d = c
      exact (congrArg (fun g : Equiv.Perm (Fin k) => g d) eq).symm.trans
        (Equiv.swap_apply_left d c)
    simpa only [Nat.card_eq_fintype_card,Fintype.card_fin,Fintype.card_option] using
      Nat.card_le_card_of_surjective f onto
  · have onto : Function.Surjective (fun v => p.val v) := by
      intro c
      by_contra hn
      exact h ⟨c,fun v e => hn ⟨v,e⟩⟩
    have le := Nat.card_le_card_of_surjective _ onto
    rw [Nat.card_fin] at le
    exact le.trans (Nat.le_succ _)

lemma regular_single (A : (graph G k).ConnectedComponent) (hr : Regular A)
    (p : State G k A) {u v : V} (hne : u ≠ v) {c : Fin k} (hc : c ≠ p.val u)
    (hi : ∀ x, G.Adj u x → p.val x ≠ c) :
    p.val u = p.val v ↔ c = p.val v := by
  obtain ⟨q,hq,hs,hu⟩ := isolated_move hc hi
  have hm : Move p.val q := ⟨c,p.val u,hq⟩
  let y : State G k A := ⟨q,A.mem_supp_of_adj_mem_supp p.property hm⟩
  obtain ⟨g,hg⟩ := (hr p).2 y
  change permute A g p = y at hg
  have eq (x : V) : g (p.val x) = q x := by
    rw [← permute_apply A g p x,hg]
  exact (g.injective.eq_iff.symm.trans (by rw [eq u,eq v,hu,hs.2 v hne.symm]))

theorem regular_source (A : (graph G k).ConnectedComponent) (hr : Regular A)
    (p : State G k A) (d : Fin k) (hd : ∀ v, p.val v ≠ d) :
    Nat.card V + 1 = k ∧ ∀ u v : V, u ≠ v → G.Adj u v := by
  have inj : Function.Injective (fun v => p.val v) := by
    intro u v he
    by_contra hn
    exact hd v ((regular_single A hr p hn (hd u).symm (fun x _ => hd x)).mp he).symm
  constructor
  · let f : Option V → Fin k := fun o => match o with
      | none => d
      | some v => p.val v
    have hf : Function.Injective f := by
      rintro (_ | u) (_ | v) he
      · rfl
      · exact (hd v he.symm).elim
      · exact (hd u he).elim
      · exact congrArg some (inj he)
    apply le_antisymm _ (regular_lower A hr p)
    simpa only [Nat.card_eq_fintype_card,Fintype.card_fin,Fintype.card_option] using
      Nat.card_le_card_of_injective f hf
  · intro u v hn
    by_contra he
    have hi (x) (e : G.Adj u x) : p.val x ≠ p.val v := by
      intro hx
      exact he ((inj hx) ▸ e)
    exact hn (inj ((regular_single A hr p hn (inj.ne hn.symm) hi).mpr rfl))

#print axioms KempeFinish.regular_lower
#print axioms KempeFinish.regular_single
#print axioms KempeFinish.regular_source
end KempeFinish
