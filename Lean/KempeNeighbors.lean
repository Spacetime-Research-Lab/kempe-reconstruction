module

public import KempeModel

@[expose] public section

/-!
Enumeration of the unlabelled neighbours supported in a region.
Only active blocks contribute. Strictly ordered colour pairs remove the
two possible orientations, and the changed set identifies the block.
-/
open KempePilot SimpleGraph Equiv Finset
open scoped Classical
noncomputable section
namespace KempeModel
variable {V : Type*} {G : SimpleGraph V} {k : ℕ}
variable (A : (graph G k).ConnectedComponent) (U : Region G)

def Inside (p q : State G k A) : Prop :=
  Move p.val q.val ∧ ∀ v, v ∉ U.carrier → p.val v = q.val v

lemma inside_dir {a b : Fin k} {S : Set V} {p : State G k A}
    (hab : a < b) (hs : Active A U a b S p) : Inside A U p (dir A U a b S p) := by
  refine ⟨⟨a,b,hab.ne,S,hs.1,dir_apply A U a b S p hs⟩, ?_⟩
  intro v hv
  have h : v ∉ S := fun h => hv (hs.2 h)
  rw [dir_apply A U a b S p hs]
  simp [KempePilot.flip,h]

lemma inside_exists {p q : State G k A} (h : Inside A U p q) :
    ∃ a b : Fin k, a < b ∧ ∃ S, Active A U a b S p ∧ dir A U a b S p = q := by
  obtain ⟨⟨a,b,hne,S,hs,hq⟩,ho⟩ := h
  have sub : S ⊆ U.carrier := by
    intro v hv
    by_contra hn
    have he := (ho v hn).trans (hq v)
    rcases hs.subset hv with ha | hb
    · simp [KempePilot.flip,hv,ha,hne] at he
    · simp [KempePilot.flip,hv,hb,hne.symm] at he
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h' : Active A U a b S p := ⟨hs,sub⟩
    refine ⟨a,b,hlt,S,h',Subtype.ext (DFunLike.ext _ _ fun v => ?_)⟩
    exact (dir_apply A U a b S p h' v).trans (hq v).symm
  · have hp : pairSet p.val b a = pairSet p.val a b := by ext; simp [pairSet,or_comm]
    have h' : Active A U b a S p := ⟨hp.symm ▸ hs,sub⟩
    refine ⟨b,a,hgt,S,h',Subtype.ext (DFunLike.ext _ _ fun v => ?_)⟩
    rw [dir_apply A U b a S p h' v, hq v]
    simp [KempePilot.flip,swap_comm b a]

lemma dir_identify {a b : Fin k} {S : Set V} {p : State G k A}
    (hab : a < b) (hs : Active A U a b S p) {v : V} (hv : v ∈ S) :
    min (p.val v) ((dir A U a b S p).val v) = a ∧
    max (p.val v) ((dir A U a b S p).val v) = b := by
  rw [dir_apply A U a b S p hs]
  rcases hs.1.subset hv with ha | hb
  · simp [KempePilot.flip,hv,ha,min_eq_left hab.le,max_eq_right hab.le]
  · simp [KempePilot.flip,hv,hb,min_eq_right hab.le,max_eq_left hab.le]

lemma dir_injective {a b c d : Fin k} {S R : Set V} {p : State G k A}
    (hab : a < b) (hcd : c < d) (hs : Active A U a b S p) (hr : Active A U c d R p)
    (he : dir A U a b S p = dir A U c d R p) : ((a,b),S) = ((c,d),R) := by
  obtain ⟨v,hv⟩ := hs.1.inhabited
  have hs' := dir_identify A U hab hs hv
  rw [he] at hs'
  have hv' : v ∈ R := by
    by_contra hn
    rw [dir_apply A U c d R p hr] at hs'
    simp [KempePilot.flip,hn] at hs'
    exact hab.ne (hs'.1.symm.trans hs'.2)
  have hr' := dir_identify A U hcd hr hv'
  obtain rfl : a = c := hs'.1.symm.trans hr'.1
  obtain rfl : b = d := hs'.2.symm.trans hr'.2
  rw [hs.1.unique hr.1 hv hv']

variable [Fintype V] [Fintype (State G k A)]

theorem neighbors (f : State G k A → ℝ) (p : State G k A) :
    (∑ q ∈ Finset.univ.filter (Inside A U p), (f p - f q)) =
      ∑ ab ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun i => i.1 < i.2),
        ∑ S : Set V, (f p - f (dir A U ab.1 ab.2 S p)) := by
  let pairs := (Finset.univ : Finset (Fin k × Fin k)).filter (fun i => i.1 < i.2)
  let all := pairs ×ˢ (Finset.univ : Finset (Set V))
  let good := fun i : (Fin k × Fin k) × Set V => Active A U i.1.1 i.1.2 i.2 p
  let q := fun i : (Fin k × Fin k) × Set V => dir A U i.1.1 i.1.2 i.2 p
  have key (i) : i ∈ all.filter good ↔ i.1.1 < i.1.2 ∧ Active A U i.1.1 i.1.2 i.2 p := by
    simp [all,pairs,good]
  symm
  calc
    _ = ∑ i ∈ all, (f p - f (q i)) := by rw [show all = pairs ×ˢ univ from rfl,sum_product]
    _ = ∑ i ∈ all.filter good, (f p - f (q i)) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi hn
      have h : ¬ good i := fun h => hn (mem_filter.mpr ⟨hi,h⟩)
      rw [show q i = p from dir_inactive A U _ _ _ p h,sub_self]
    _ = _ := by
      refine Finset.sum_bij (fun i _ => q i) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro i hi
        obtain ⟨hab,hs⟩ := (key i).mp hi
        exact mem_filter.mpr ⟨mem_univ _,inside_dir A U hab hs⟩
      · intro i hi j hj he
        obtain ⟨hab,hs⟩ := (key i).mp hi
        obtain ⟨hcd,hr⟩ := (key j).mp hj
        exact dir_injective A U hab hcd hs hr he
      · intro r hr
        obtain ⟨a,b,hab,S,hs,he⟩ := inside_exists A U (mem_filter.mp hr).2
        exact ⟨((a,b),S),(key _).mpr ⟨hab,hs⟩,he⟩

#print axioms KempeModel.neighbors
end KempeModel
