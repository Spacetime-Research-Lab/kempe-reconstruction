module

public import MatchingStatement

@[expose] public section

/-!
A nontrivial Cartesian factorisation gives an automorphism of the square
whose first output cannot be determined by either input alone.
-/
open SimpleGraph
noncomputable section
namespace KempePrime
variable {S X Y : Type*}

/-- The Cartesian adjacency rule, as in SimpleGraph.boxProd. -/
def box (G : SimpleGraph S) (H : SimpleGraph X) : SimpleGraph (S × X) where
  Adj p q := G.Adj p.1 q.1 ∧ p.2 = q.2 ∨ H.Adj p.2 q.2 ∧ p.1 = q.1
  symm.symm p q := by simp [eq_comm, adj_comm]

private def doubleIso {B : SimpleGraph S} {D : SimpleGraph X} (e : B ≃g D) :
    box B B ≃g box D D where
  toEquiv := e.toEquiv.prodCongr e.toEquiv
  map_rel_iff' := by
    intro p q
    change (D.Adj (e p.1) (e q.1) ∧ e p.2 = e q.2 ∨ D.Adj (e p.2) (e q.2) ∧ e p.1 = e q.1) ↔
      (B.Adj p.1 q.1 ∧ p.2 = q.2 ∨ B.Adj p.2 q.2 ∧ p.1 = q.1)
    simp only [e.map_adj_iff, e.injective.eq_iff]

private def exchange (p : (X × Y) × (X × Y)) : (X × Y) × (X × Y) :=
  ((p.2.1,p.1.2),(p.1.1,p.2.2))

private lemma exchange_adj {P : SimpleGraph X} {Q : SimpleGraph Y}
    {p q : (X × Y) × (X × Y)} (h : (box (box P Q) (box P Q)).Adj p q) :
    (box (box P Q) (box P Q)).Adj (exchange p) (exchange q) := by
  rcases h with ⟨h,h₂⟩ | ⟨h,h₁⟩
  · have sx := congrArg Prod.fst h₂
    have sy := congrArg Prod.snd h₂
    rcases h with ⟨a,b⟩ | ⟨a,b⟩
    · exact Or.inr ⟨Or.inl ⟨a,sy⟩,Prod.ext (sx) b⟩
    · exact Or.inl ⟨Or.inr ⟨a,sx⟩,Prod.ext b (sy)⟩
  · have sx := congrArg Prod.fst h₁
    have sy := congrArg Prod.snd h₁
    rcases h with ⟨a,b⟩ | ⟨a,b⟩
    · exact Or.inl ⟨Or.inl ⟨a,sy⟩,Prod.ext (sx) b⟩
    · exact Or.inr ⟨Or.inr ⟨a,sx⟩,Prod.ext b (sy)⟩

private def exchangeIso (P : SimpleGraph X) (Q : SimpleGraph Y) :
    box (box P Q) (box P Q) ≃g box (box P Q) (box P Q) where
  toEquiv := ⟨exchange, exchange, fun _ => rfl, fun _ => rfl⟩
  map_rel_iff' := by
    intro p q
    exact ⟨fun h => exchange_adj (P := P) (Q := Q) (p := exchange p) (q := exchange q) h,
      fun h => exchange_adj (P := P) (Q := Q) (p := p) (q := q) h⟩

theorem mixed {B : SimpleGraph S} {P : SimpleGraph X} {Q : SimpleGraph Y}
    [Nontrivial X] [Nontrivial Y] (e : B ≃g box P Q) :
    ∃ f : box B B ≃g box B B, (∃ p q, p.1 = q.1 ∧ (f p).1 ≠ (f q).1) ∧
      (∃ p q, p.2 = q.2 ∧ (f p).1 ≠ (f q).1) := by
  let d := doubleIso e
  let f := (d.trans (exchangeIso P Q)).trans d.symm
  have first (x u : X) (y v : Y) :
      (f (e.symm (x,y), e.symm (u,v))).1 = e.symm (u,y) := by
    change e.symm ((e (e.symm (u,v))).1, (e (e.symm (x,y))).2) = e.symm (u,y)
    rw [RelIso.apply_symm_apply, RelIso.apply_symm_apply]
  obtain ⟨x,u,hx⟩ := exists_pair_ne X
  obtain ⟨y,v,hy⟩ := exists_pair_ne Y
  refine ⟨f, ⟨(e.symm (x,y),e.symm (x,y)), (e.symm (x,y),e.symm (u,y)),rfl,?_⟩,
    ⟨(e.symm (x,y),e.symm (x,y)), (e.symm (x,v),e.symm (x,y)),rfl,?_⟩⟩
  · rw [first, first]
    exact fun h => hx (congrArg Prod.fst (e.symm.injective h))
  · rw [first, first]
    exact fun h => hy (congrArg Prod.snd (e.symm.injective h))

#print axioms KempePrime.mixed
end KempePrime
