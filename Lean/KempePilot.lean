module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Hexagon 2612.11655v1, a partial formalization

A state is a labelled proper colouring. One move swaps two colours on the
whole support of one component of the induced graph. The state graph keeps
only adjacency. The final definition states the reconstruction target.
-/

open SimpleGraph
open scoped Classical Matrix
noncomputable section

namespace KempePilot

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

def pairSet (p : G.Coloring (Fin k)) (a b : Fin k) : Set V :=
  {x | p x = a ∨ p x = b}

/-- Project exactly one component back from the induced graph to V. -/
def Block (G : SimpleGraph V) (T S : Set V) : Prop :=
  ∃ C : (G.induce T).ConnectedComponent, S = Subtype.val '' C.supp

section Blocks
variable {T S R : Set V} {x y : V}

lemma Block.subset (h : Block G T S) : S ⊆ T := by
  obtain ⟨C, rfl⟩ := h
  rintro _ ⟨v, _, rfl⟩
  exact v.property

lemma Block.inhabited (h : Block G T S) : S.Nonempty := by
  obtain ⟨C, rfl⟩ := h
  exact C.nonempty_supp.image _

lemma Block.closed (h : Block G T S) (hx : x ∈ S) (hy : y ∈ T)
    (e : G.Adj x y) : y ∈ S := by
  obtain ⟨C, rfl⟩ := h
  obtain ⟨u, hu, rfl⟩ := hx
  exact ⟨⟨y,hy⟩, C.mem_supp_of_adj_mem_supp hu e, rfl⟩

lemma Block.unique (h : Block G T S) (g : Block G T R)
    (hx : x ∈ S) (hx' : x ∈ R) : S = R := by
  obtain ⟨C, rfl⟩ := h
  obtain ⟨D, rfl⟩ := g
  obtain ⟨v, hv, rfl⟩ := hx
  obtain ⟨w, hw, he⟩ := hx'
  have hwv : w = v := Subtype.ext he
  subst w
  have : C = D := ((C.mem_supp_iff v).mp hv).symm.trans ((D.mem_supp_iff v).mp hw)
  rw [this]

lemma exists_block (hx : x ∈ T) (G : SimpleGraph V) :
    ∃ S, Block G T S ∧ x ∈ S := by
  let v : T := ⟨x,hx⟩
  let C := (G.induce T).connectedComponentMk v
  exact ⟨_, ⟨C, rfl⟩, v, (C.mem_supp_iff v).mpr rfl, rfl⟩
end Blocks

def flip (p : G.Coloring (Fin k)) (a b : Fin k) (S : Set V) (x : V) : Fin k :=
  if x ∈ S then Equiv.swap a b (p x) else p x

variable {p q : G.Coloring (Fin k)} {a b : Fin k} {S : Set V}

lemma flip_proper (h : Block G (pairSet p a b) S)
    {x y : V} (e : G.Adj x y) : flip p a b S x ≠ flip p a b S y := by
  have boundary {u v : V} (hu : u ∈ S) (hv : v ∉ S) (edge : G.Adj u v) :
      Equiv.swap a b (p u) ≠ p v := by
    intro bad
    apply hv
    apply h.closed hu _ edge
    change p v = a ∨ p v = b
    rw [← bad]
    rcases h.subset hu with h' | h' <;> simp [h']
  unfold flip
  split_ifs with hx hy hy
  · exact (Equiv.swap a b).injective.ne (p.valid e)
  · exact boundary hx hy e
  · exact (boundary hy hx e.symm).symm
  · exact p.valid e

/-- Witnesses are existential. No colour pair or move support labels an edge. -/
def Move (p q : G.Coloring (Fin k)) : Prop :=
  ∃ a b : Fin k, a ≠ b ∧ ∃ S, Block G (pairSet p a b) S ∧ ∀ v, q v = flip p a b S v

lemma Move.symm (h : Move p q) : Move q p := by
  obtain ⟨a,b,hn,S,hS,hq⟩ := h
  have hpq : pairSet q a b = pairSet p a b := by
    ext x
    change (q x = a ∨ q x = b) ↔ (p x = a ∨ p x = b)
    rw [hq]
    by_cases hx : x ∈ S
    · rcases hS.subset hx with h' | h' <;> simp [flip,hx,h']
    · simp [flip,hx]
  refine ⟨a,b,hn,S,hpq.symm ▸ hS,?_⟩
  intro x
  by_cases hx : x ∈ S <;> simp [flip,hx,hq]

lemma Move.ne (h : Move p q) : p ≠ q := by
  rintro rfl
  obtain ⟨a,b,hn,S,hS,hp⟩ := h
  obtain ⟨v,hv⟩ := hS.inhabited
  have z := hp v
  rcases hS.subset hv with h' | h' <;> simp [flip,hv,h',hn,Ne.symm hn] at z

def graph (G : SimpleGraph V) (k : ℕ) : SimpleGraph (G.Coloring (Fin k)) where
  Adj := Move
  symm := ⟨fun _ _ h => Move.symm h⟩
  loopless := ⟨fun _ h => Move.ne h rfl⟩

/-- Reading the changed colour at v identifies both the pair and its block. -/
lemma normalize_move (h : Move p q) (v : V) (d : Fin k)
    (hd : d ≠ p v) (he : q v = d) :
    ∃ S, Block G (pairSet p (p v) d) S ∧ v ∈ S ∧ ∀ x, q x = flip p (p v) d S x := by
  obtain ⟨a,b,_,S,hS,hq⟩ := h
  have hv : v ∈ S := by
    by_contra hnot
    exact hd (he.symm.trans (by simp [hq,flip,hnot]))
  rcases hS.subset hv with h' | h'
  · have hdb : d = b := by
      rw [← he, hq]
      simp [flip,hv,h']
    rw [h', hdb]
    exact ⟨S,hS,hv,hq⟩
  · have hda : d = a := by
      rw [← he, hq]
      simp [flip,hv,h']
    have hs : pairSet p b a = pairSet p a b := by ext; simp [pairSet, or_comm]
    rw [h',hda,hs]
    exact ⟨S,hS,hv,fun x => by simp [hq,flip,Equiv.swap_comm b a]⟩

/-- The uniqueness claim immediately before equation (1). -/
theorem unique_neighbor (p : G.Coloring (Fin k)) (v : V) (d : Fin k)
    (hd : d ≠ p v) : ∃! q, (graph G k).Adj p q ∧ q v = d := by
  have hv : v ∈ pairSet p (p v) d := Or.inl rfl
  obtain ⟨S,hS,hvS⟩ := exists_block hv G
  let q := Coloring.mk (flip p (p v) d S) (flip_proper hS)
  refine ⟨q, ⟨⟨p v,d,hd.symm,S,hS,fun _ => rfl⟩,?_⟩,?_⟩
  · change flip p (p v) d S v = d
    simp [flip,hvS]
  · rintro r ⟨hr,he⟩
    obtain ⟨R,hR,hvR,hf⟩ := normalize_move hr v d hd he
    have hRS := hR.unique hS hvR hvS
    subst R
    exact DFunLike.ext _ _ hf

/-- Equation (1) for the full state graph. Restriction to one component
does not change the neighbours of any of its states. -/
theorem indicator_laplacian [Fintype (G.Coloring (Fin k))]
    (p : G.Coloring (Fin k)) (v : V) (c : Fin k) :
    ((graph G k).lapMatrix ℝ *ᵥ (fun q => if q v = c then (1 : ℝ) else 0)) p =
      (k : ℝ) * (if p v = c then 1 else 0) - 1 := by
  classical
  let N := (graph G k).neighborFinset p
  let f : Fin k → ℝ := fun d => if d = c then 1 else 0
  rw [SimpleGraph.lapMatrix_mulVec_apply']
  change ∑ q ∈ N, (f (p v) - f (q v)) = (k : ℝ) * f (p v) - 1
  calc
    _ = ∑ q ∈ N.filter (fun q => q v ≠ p v), (f (p v) - f (q v)) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro q hn hn'
      have he : q v = p v := by
        by_contra h
        exact hn' (Finset.mem_filter.mpr ⟨hn,h⟩)
      rw [he,sub_self]
    _ = ∑ d ∈ Finset.univ.erase (p v), (f (p v) - f d) := by
      refine Finset.sum_bij (fun q _ => q v) ?_ ?_ ?_ ?_
      · intro q h
        exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp h).2,Finset.mem_univ _⟩
      · intro q h r h' eq
        obtain ⟨hn,hd⟩ := Finset.mem_filter.mp h
        have hn' := (Finset.mem_filter.mp h').1
        exact (unique_neighbor p v (q v) hd).unique
          ⟨(mem_neighborFinset _ _ _).mp hn,rfl⟩
          ⟨(mem_neighborFinset _ _ _).mp hn',eq.symm⟩
      · intro d hd
        have h := (Finset.mem_erase.mp hd).1
        obtain ⟨q,⟨hAdj,he⟩,_⟩ := unique_neighbor p v d h
        refine ⟨q,Finset.mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr hAdj,?_⟩,he⟩
        exact fun hbad => h (he.symm.trans hbad)
      · intro q _
        rfl
    _ = ∑ d : Fin k, (f (p v) - f d) := by
      apply Finset.sum_subset (Finset.erase_subset _ _)
      intro d hd hd'
      have he : d = p v := by
        by_contra h
        exact hd' (Finset.mem_erase.mpr ⟨h,hd⟩)
      rw [he,sub_self]
    _ = _ := by simp [Finset.sum_sub_distrib, f]

/-- Opening of §3. If the three PSD comparisons in Lemma 2.1 hold and
the endpoint energies agree, all three differences kill the same vector.
This lemma does not assume commutation or prove the PSD hypotheses. -/
theorem simultaneous_kernel {ι : Type*} [Fintype ι]
    (L U B K : Matrix ι ι ℝ) (x : ι → ℝ)
    (h₁ : (L - U).PosSemidef) (h₂ : (U - B).PosSemidef)
    (h₃ : (B - K).PosSemidef)
    (he : star x ⬝ᵥ (L *ᵥ x) = star x ⬝ᵥ (K *ᵥ x)) :
    (L - U) *ᵥ x = 0 ∧ (U - B) *ᵥ x = 0 ∧ (B - K) *ᵥ x = 0 := by
  have a := h₁.dotProduct_mulVec_nonneg x
  have b := h₂.dotProduct_mulVec_nonneg x
  have c := h₃.dotProduct_mulVec_nonneg x
  rw [← h₁.dotProduct_mulVec_zero_iff, ← h₂.dotProduct_mulVec_zero_iff,
      ← h₃.dotProduct_mulVec_zero_iff]
  simp only [Matrix.sub_mulVec, dotProduct_sub] at a b c ⊢
  exact ⟨by linarith, by linarith, by linarith⟩

theorem spare_iff (G : SimpleGraph V) (k : ℕ) :
    G.chromaticNumber < k ↔ ∃ p : G.Coloring (Fin k), ∃ d, ∀ v, p v ≠ d := by
  rw [← not_le, SimpleGraph.le_chromaticNumber_iff_forall_surjective]
  simp [Function.Surjective]

private def emptyColourings (X : Type*) :
    (⊥ : SimpleGraph X).Coloring (Fin 2) ≃ (X → Fin 2) where
  toFun p := p
  invFun f := Coloring.mk f (fun {_ _} h => False.elim h)
  left_inv _ := DFunLike.ext _ _ (fun _ => rfl)
  right_inv _ := rfl

/-- The elementary branch of §6, with both palettes already known to have
size two. No spectral comparison is used or inferred here. -/
theorem two_colours {X Y : Type*} [Finite X] [Finite Y]
    (F : SimpleGraph X) (H : SimpleGraph Y)
    (hF : F.chromaticNumber < 2) (hH : H.chromaticNumber < 2)
    (e : Nonempty (graph F 2 ≃g graph H 2)) : Nonempty (F ≃g H) := by
  have hX : F = ⊥ := by
    by_contra h
    exact hF.not_ge (SimpleGraph.two_le_chromaticNumber_iff_ne_bot.mpr h)
  have hY : H = ⊥ := by
    by_contra h
    exact hH.not_ge (SimpleGraph.two_le_chromaticNumber_iff_ne_bot.mpr h)
  subst F
  subst H
  obtain ⟨i⟩ := e
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let j := (emptyColourings X).symm.trans (i.toEquiv.trans (emptyColourings Y))
  have counts : (2 : ℕ) ^ Fintype.card X = 2 ^ Fintype.card Y := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_congr j
  have sizes : Fintype.card X = Fintype.card Y := Nat.pow_right_injective (by decide : 2 ≤ 2) counts
  exact ⟨⟨Fintype.equivOfCardEq sizes, by simp⟩⟩

/-- This is a proposition only. There is no proof of it in this pilot. -/
def Reconstruction : Prop :=
  ∀ {X Y : Type} [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    (F : SimpleGraph X) (H : SimpleGraph Y) (m n : ℕ),
    F.chromaticNumber < m → H.chromaticNumber < n →
    Nonempty (graph F m ≃g graph H n) → m = n ∧ Nonempty (F ≃g H)

#print axioms graph
#print axioms unique_neighbor
#print axioms indicator_laplacian
#print axioms simultaneous_kernel
#print axioms spare_iff
#print axioms two_colours
#print Reconstruction

end KempePilot
