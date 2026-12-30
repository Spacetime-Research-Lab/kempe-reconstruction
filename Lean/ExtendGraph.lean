module

public import MixedDefs

@[expose] public section

/-! Attach any number of independent vertices to exactly the chosen clique.
Restriction to the old vertices is a bijection on proper colourings. -/
open SimpleGraph KempePilot
open scoped Classical
noncomputable section
namespace KempeMixed
variable {V : Type*} {G : SimpleGraph V} {k r : ℕ}

def attach (G : SimpleGraph V) (s : Fin (k-1) → V) (r : ℕ) : SimpleGraph (V ⊕ Fin r) where
  Adj := fun x y => match x, y with
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr _ => ∃ i, s i = u
    | .inr _, .inl v => ∃ i, s i = v
    | .inr _, .inr _ => False
  symm := by
    constructor
    rintro (u|u) (v|v) h
    · exact (show G.Adj u v from h).symm
    · exact h
    · exact h
    · exact h
  loopless := by
    constructor
    rintro (x|x) h
    · exact G.loopless.irrefl x h
    · exact h

variable {s : Fin (k-1) → V}

def forget (p : (attach G s r).Coloring (Fin k)) : G.Coloring (Fin k) :=
  Coloring.mk (fun v => p (.inl v))
    (fun {x y} h => p.valid (show (attach G s r).Adj (.inl x) (.inl y) from h))

theorem forget_onto (G : SimpleGraph V) (k r : ℕ) (hk : 2 ≤ k) (s : Fin (k-1) → V) :
    Function.Surjective (forget (G := G) (s := s) (r := r)) := by
  intro p
  obtain ⟨d,hd⟩ : ∃ d : Fin k, ∀ i, p (s i) ≠ d := by
    by_contra! h
    have le := Fintype.card_le_of_surjective (fun i => p (s i)) h
    rw [Fintype.card_fin,Fintype.card_fin] at le
    omega
  let f : V ⊕ Fin r → Fin k := Sum.elim p (fun _ => d)
  have valid : ∀ {x y}, (attach G s r).Adj x y → f x ≠ f y := by
    rintro (u|u) (v|v) edge
    · exact p.valid (show G.Adj u v from edge)
    · obtain ⟨i,rfl⟩ := (show ∃ i, s i = u from edge)
      exact hd i
    · obtain ⟨i,rfl⟩ := (show ∃ i, s i = v from edge)
      exact (hd i).symm
    · exact False.elim edge
  exact ⟨Coloring.mk f valid,DFunLike.ext _ _ fun _ => rfl⟩

variable (hk : 2 ≤ k) (hs : ∀ i j, i ≠ j → G.Adj (s i) (s j))
include hk hs

/-- The old clique together with one added vertex uses all colours. -/
theorem covers (p : (attach G s r).Coloring (Fin k)) (t : Fin r) (d : Fin k) :
    p (.inr t) = d ∨ ∃ i, p (.inl (s i)) = d := by
  let f : Option (Fin (k-1)) → Fin k
    | none => p (.inr t)
    | some i => p (.inl (s i))
  have inj : Function.Injective f := by
    rintro (_|i) (_|j) e
    · rfl
    · exact False.elim (p.valid (show (attach G s r).Adj (.inr t) (.inl (s j))
        from ⟨j,rfl⟩) e)
    · exact False.elim (p.valid (show (attach G s r).Adj (.inl (s i)) (.inr t)
        from ⟨i,rfl⟩) e)
    · by_contra hn
      exact p.valid (show (attach G s r).Adj (.inl (s i)) (.inl (s j))
        from hs i j (fun h => hn (congrArg some h))) e
  have onto := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by
    rw [Fintype.card_option,Fintype.card_fin,Fintype.card_fin]
    omega⟩).2
  obtain ⟨(_|i),h⟩ := onto d
  · exact Or.inl h
  · exact Or.inr ⟨i,h⟩

theorem forget_inj (r : ℕ) :
    Function.Injective (forget (G := G) (s := s) (r := r)) := by
  intro p q eq
  have old (v : V) : p (.inl v) = q (.inl v) := DFunLike.congr_fun eq v
  refine DFunLike.ext _ _ ?_
  rintro (v|t)
  · exact old v
  · rcases covers hk hs p t (q (.inr t)) with e|⟨i,h⟩
    · exact e
    · exact False.elim (q.valid (show (attach G s r).Adj (.inl (s i)) (.inr t)
        from ⟨i,rfl⟩) ((old _).symm.trans h))

theorem attach_chromatic (hg : G.chromaticNumber < k) (hr : 0 < r) :
    (attach G s r).chromaticNumber = k := by
  obtain ⟨p,_,_⟩ := (spare_iff G k).mp hg
  obtain ⟨q,_⟩ := forget_onto G k r hk s p
  refine (chromaticNumber_eq_iff_forall_surjective (G := attach G s r)
    (n := k) ⟨q⟩).mpr ?_
  intro z d
  rcases covers hk hs z ⟨0,hr⟩ d with h|⟨i,h⟩
  · exact ⟨.inr ⟨0,hr⟩,h⟩
  · exact ⟨.inl (s i),h⟩

#print axioms KempeMixed.forget_onto
#print axioms KempeMixed.forget_inj
#print axioms KempeMixed.attach_chromatic
end KempeMixed
