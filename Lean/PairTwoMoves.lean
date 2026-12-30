module

public import CellStatement

@[expose] public section

/-!
Two elementary facts used in the column case of Proposition 4.2.
A pointwise choice between a permutation and a single transposition
gives one of the two maps globally. Two prescribed endpoint moves
then rule out equal labels at adjacent vertices.
-/
open Equiv
noncomputable section
namespace KempePair

theorem edit {k : ℕ} {π ρ : Perm (Fin k)} {a b : Fin k}
    (he : ∀ x, ρ x = π x ∨ ρ x = π (swap a b x)) :
    ρ = π ∨ ρ = π * swap a b := by
  by_cases hab : a = b
  · subst b
    left
    exact Equiv.ext fun x => by simpa using he x
  have ha := he a
  have hb := he b
  rw [swap_apply_left] at ha
  rw [swap_apply_right] at hb
  rcases ha with ha | ha
  · have hbb := hb.resolve_right (fun h => hab (ρ.injective (ha.trans h.symm)))
    left
    refine Equiv.ext fun x => ?_
    by_cases hxa : x = a
    · subst x; exact ha
    by_cases hxb : x = b
    · subst x; exact hbb
    simpa only [swap_apply_of_ne_of_ne hxa hxb, or_self] using he x
  · have hba := hb.resolve_left (fun h => hab (ρ.injective (ha.trans h.symm)))
    right
    refine Equiv.ext fun x => ?_
    rw [Perm.mul_apply]
    by_cases hxa : x = a
    · rw [hxa,swap_apply_left,ha]
    by_cases hxb : x = b
    · rw [hxb,swap_apply_right,hba]
    rw [swap_apply_of_ne_of_ne hxa hxb]
    simpa only [swap_apply_of_ne_of_ne hxa hxb, or_self] using he x

/-- The first move pairs a with b. After changing the first endpoint
at a to its value at a third position c, the first move at b still
forces its partner to be a. The other equality would then identify c and a. -/
theorem incompatible {k : ℕ} (hk : 3 ≤ k) {S : Type*} [Nonempty S]
    (π ρ : S → Perm (Fin k)) (proper : ∀ p a, π p a ≠ ρ p a)
    (first : ∀ p a, ∃ b, π p b = ρ p a ∧ ρ p b = π p a)
    (second : ∀ p a c, a ≠ c → π p c ≠ ρ p a →
      ∃ q, π q = π p * swap a c ∧ ρ q = ρ p) : False := by
  let p := Classical.arbitrary S
  let a : Fin k := ⟨0,by omega⟩
  obtain ⟨b,hb,hb'⟩ := first p a
  have hba : b ≠ a := fun e => proper p a ((congrArg (π p) e.symm).trans hb)
  obtain ⟨c,hac,hbc⟩ := KempeCell.third hk a b
  have hca : π p c ≠ ρ p a := fun e => hbc ((π p).injective (hb.trans e.symm))
  obtain ⟨q,hπ,hρ⟩ := second p a c hac hca
  obtain ⟨d,hd,hd'⟩ := first q b
  rw [hρ,hπ,Perm.mul_apply,swap_apply_of_ne_of_ne hba hbc,hb] at hd'
  have hda := (ρ p).injective hd'
  rw [hπ,hρ,Perm.mul_apply,hda,swap_apply_left,hb'] at hd
  exact hac ((π p).injective hd.symm)

#print axioms KempePair.edit
#print axioms KempePair.incompatible
end KempePair
