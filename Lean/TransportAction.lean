module

public import PaletteLower

@[expose] public section

/-!
Preservation of Kempe adjacency by the palette action on a union of base
components. Block membership only depends on the colour pair within the
closed region containing that block.
-/
open Equiv Finset SimpleGraph KempePilot KempeModel KempeComparison
open scoped Classical
noncomputable section
namespace KempeTransport
variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

lemma block_mono (U : Region G) {T T' S R : Set V} {x : V}
    (h : Block G T S) (h' : Block G T' R)
    (hx : x ∈ S) (hx' : x ∈ R) (hu : x ∈ U.carrier)
    (agree : ∀ v ∈ U.carrier, v ∈ T → v ∈ T') : S ⊆ R := by
  have step {i j : T} (hi : i.val ∈ U.carrier) (hr : i.val ∈ R)
      (e : (G.induce T).Adj i j) : j.val ∈ R :=
    h'.closed hr (agree _ (U.closed hi e) j.property) e
  have path {i j : T} (w : (G.induce T).Walk i j) (hi : i.val ∈ U.carrier)
      (hr : i.val ∈ R) : j.val ∈ R := by
    induction w with
    | nil => exact hr
    | cons e _ ih =>
      exact ih (U.closed hi e) (step hi hr e)
  obtain ⟨C,rfl⟩ := h
  obtain ⟨i,hi,rfl⟩ := hx
  rintro _ ⟨j,hj,rfl⟩
  exact path (C.reachable_of_mem_supp hi hj).some hu hx'

lemma block_transfer (U : Region G) {T T' S : Set V}
    (hs : Block G T S) (hu : S ⊆ U.carrier)
    (agree : ∀ v ∈ U.carrier, v ∈ T ↔ v ∈ T') : Block G T' S := by
  obtain ⟨x,hx⟩ := hs.inhabited
  have hx' := (agree x (hu hx)).mp (hs.subset hx)
  obtain ⟨R,hr,hxr⟩ := exists_block hx' G
  have he : S = R := Set.Subset.antisymm
    (block_mono U hs hr hx hxr (hu hx) (fun v hv => (agree v hv).mp))
    (block_mono U hr hs hxr hx (hu hx) (fun v hv => (agree v hv).mpr))
  rw [he]
  exact hr

def outside (U : Region G) : Region G :=
  ⟨U.carrierᶜ, fun hx e hy => hx (U.closed hy e.symm)⟩

variable [Fintype V] (A : (graph G k).ConnectedComponent) (U : Region G)
variable (g : Perm (Fin k)) {a b : Fin k} {S : Set V} {p q : State G k A}

lemma active_map (hs : Active A U a b S p) :
    Active A U (g a) (g b) S (palette A U g p) := by
  refine ⟨block_transfer U hs.1 hs.2 ?_, hs.2⟩
  intro v hv
  simp [pairSet, palette_apply, hv]

lemma map_flip (hu : S ⊆ U.carrier)
    (hq : ∀ v, q.val v = KempePilot.flip p.val a b S v) (v : V) :
    (palette A U g q).val v =
      KempePilot.flip (palette A U g p).val (g a) (g b) S v := by
  by_cases hv : v ∈ S
  · simp only [palette_apply, hq, KempePilot.flip, hv, hu hv, ite_true]
    exact g.injective.map_swap a b _
  · simp [palette_apply, hq, KempePilot.flip, hv]

lemma local_map (h : Edge A p q) :
    Edge A (palette A U g p) (palette A U g q) := by
  obtain ⟨a,b,hab,S,hs,hq⟩ := h
  obtain ⟨x,hx⟩ := hs.inhabited
  by_cases hu : x ∈ U.carrier
  · have hsub := U.contains hs hx hu
    have hact : Active A U a b S p := ⟨hs,hsub⟩
    exact ⟨g a,g b,g.injective.ne hab,S,(active_map A U g hact).1,map_flip A U g hsub hq⟩
  · have hsub : S ⊆ (outside U).carrier := (outside U).contains hs hx hu
    refine ⟨a,b,hab,S,block_transfer (outside U) hs hsub ?_,?_⟩
    · intro v hv
      have hn : v ∉ U.carrier := hv
      simp [pairSet, palette_apply, hn]
    · intro v
      by_cases hv : v ∈ S
      · have hn : v ∉ U.carrier := hsub hv
        simp [palette_apply, hq, KempePilot.flip, hv, hn]
      · simp [palette_apply, hq, KempePilot.flip, hv]

theorem local_iff (p q : State G k A) :
    Edge A p q ↔ Edge A (palette A U g p) (palette A U g q) := by
  refine ⟨local_map A U g, fun h => ?_⟩
  have h' := local_map A U g⁻¹ h
  simpa only [← Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Perm.one_apply] using h'

#print axioms KempeTransport.local_iff
end KempeTransport
