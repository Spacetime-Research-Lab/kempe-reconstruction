module

public import ExtendGraph

@[expose] public section

/-! Projection preserves all Kempe edges. The old vertices of a component
remain connected because paths through the new vertices only join members
of a clique. The unique-neighbour theorem then lifts every old edge. -/
open SimpleGraph KempePilot
open scoped Classical
noncomputable section
namespace KempeMixed
variable {V : Type*} {G : SimpleGraph V} {k r : ℕ} {s : Fin (k-1) → V}

private theorem block_minimal {T S A : Set V} (h : Block G T S)
    (step : ∀ {v w}, v ∈ A → w ∈ T → G.Adj v w → w ∈ A)
    {v : V} (hv : v ∈ S) (hi : v ∈ A) : S ⊆ A := by
  obtain ⟨C,rfl⟩ := h
  obtain ⟨x,hx,rfl⟩ := hv
  have prop {y : T} (p : Relation.ReflTransGen (G.induce T).Adj x y) : y.val ∈ A := by
    induction p with
    | refl => exact hi
    | @tail _ z _ e ih => exact step ih z.property e
  rintro _ ⟨y,hy,rfl⟩
  exact prop ((reachable_iff_reflTransGen x y).mp (C.reachable_of_mem_supp hx hy))

/-- This holds for every induced vertex set, not only for colour pairs. -/
theorem project_block (hs : ∀ i j, i ≠ j → G.Adj (s i) (s j))
    {T S : Set (V ⊕ Fin r)} {R : Set V}
    (hS : Block (attach G s r) T S) (hR : Block G (Sum.inl ⁻¹' T) R)
    {x : V} (hx : .inl x ∈ S) (hx' : x ∈ R) (v : V) : .inl v ∈ S ↔ v ∈ R := by
  let A : Set (V ⊕ Fin r) := {y | match y with
    | .inl u => u ∈ R
    | .inr _ => ∃ i, s i ∈ R}
  have step : ∀ {u w}, u ∈ A → w ∈ T → (attach G s r).Adj u w → w ∈ A := by
    rintro (u|u) (w|w) hu hw edge
    · exact hR.closed (x := u) (y := w) hu hw edge
    · obtain ⟨i,h⟩ := (show ∃ i, s i = u from edge)
      exact ⟨i,h.symm ▸ (show u ∈ R from hu)⟩
    · obtain ⟨i,hi⟩ := (show ∃ i, s i ∈ R from hu)
      obtain ⟨j,hj⟩ := (show ∃ j, s j = w from edge)
      subst w
      by_cases he : i = j
      · subst j
        exact hi
      · exact hR.closed hi hw (hs i j he)
    · exact False.elim edge
  have back : R ⊆ Sum.inl ⁻¹' S :=
    block_minimal hR (A := Sum.inl ⁻¹' S)
      (fun {u w} hu hw edge => hS.closed hu hw
        (show (attach G s r).Adj (.inl u) (.inl w) from edge)) hx' hx
  exact ⟨fun hv => block_minimal hS step hx hx' (show Sum.inl v ∈ S from hv),fun hv => back hv⟩

variable (hk : 2 ≤ k) (hs : ∀ i j, i ≠ j → G.Adj (s i) (s j))
include hk hs

theorem forget_move {p q : (attach G s r).Coloring (Fin k)} (h : Move p q) :
    Move (forget p) (forget q) := by
  have hne := (forget_inj hk hs r).ne h.ne
  obtain ⟨a,b,hab,S,hS,hq⟩ := h
  obtain ⟨x,hx⟩ : ∃ x, Sum.inl x ∈ S := by
    by_contra! he
    apply hne
    refine DFunLike.ext _ _ fun v => ?_
    change p (.inl v) = q (.inl v)
    rw [hq]
    simp [KempePilot.flip,he v]
  have hx' : x ∈ pairSet (forget p) a b := hS.subset hx
  obtain ⟨R,hR,hy⟩ := exists_block hx' G
  refine ⟨a,b,hab,R,hR,fun v => ?_⟩
  change q (.inl v) = (if v ∈ R then Equiv.swap a b (p (.inl v)) else p (.inl v))
  rw [hq]
  simp only [KempePilot.flip,project_block hs hS hR hx hy v]

theorem forget_iff {p q : (attach G s r).Coloring (Fin k)} :
    Move p q ↔ Move (forget p) (forget q) := by
  refine ⟨forget_move hk hs,fun edge => ?_⟩
  obtain ⟨x,hx⟩ : ∃ x, forget q x ≠ forget p x := by
    by_contra! he
    exact edge.ne (DFunLike.ext _ _ he).symm
  obtain ⟨z,⟨hz,hval⟩,_⟩ := unique_neighbor p (.inl x) (forget q x) hx
  have heq : forget z = forget q :=
    (unique_neighbor (forget p) x (forget q x) hx).unique
      ⟨forget_move hk hs hz,hval⟩ ⟨edge,rfl⟩
  have ez := forget_inj hk hs r heq
  subst z
  exact hz

omit hk hs in
/-- Each positive increase in the number of vertices is attainable. -/
theorem extend [Finite V] [Nonempty V] (G : SimpleGraph V) (k r : ℕ) (hk : 2 ≤ k)
    (hc : HasClique G (k-1)) (hg : G.chromaticNumber < k) (hr : 0 < r) :
    ∃ H : SimpleGraph (V ⊕ Fin r), H.chromaticNumber = k ∧
      Nonempty (graph G k ≃g graph H k) := by
  obtain ⟨s,hs⟩ := hc
  let e : graph (attach G s r) k ≃g graph G k :=
    { toEquiv := Equiv.ofBijective forget ⟨forget_inj hk hs r,forget_onto G k r hk s⟩
      map_rel_iff' := by
        intro p q
        exact (forget_iff hk hs (p := p) (q := q)).symm }
  exact ⟨attach G s r,attach_chromatic hk hs hg hr,⟨e.symm⟩⟩

#print axioms KempeMixed.project_block
#print axioms KempeMixed.forget_iff
#print axioms KempeMixed.extend
end KempeMixed
