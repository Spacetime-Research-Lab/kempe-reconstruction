module

public import KempePilot
public import Mathlib.GroupTheory.Perm.Sign

@[expose] public section

/-!
Local palette actions on a state component.
The coordinates of a two-colour cube are indexed by all subsets of the
vertex set, with inactive coordinates acting trivially. This lets every
state use one fixed coordinate type while its active blocks may vary.
-/

open KempePilot SimpleGraph Equiv
open scoped Classical
noncomputable section
namespace KempeModel
variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- This includes a single connected component and the entire graph. -/
structure Region (G : SimpleGraph V) where
  carrier : Set V
  closed : ∀ {x y}, x ∈ carrier → G.Adj x y → y ∈ carrier

def Region.whole (G : SimpleGraph V) : Region G :=
  ⟨Set.univ, fun _ _ => Set.mem_univ _⟩

def Region.component (C : G.ConnectedComponent) : Region G :=
  ⟨C.supp, fun hx e => C.mem_supp_of_adj_mem_supp hx e⟩

lemma Region.contains (U : Region G) {T S : Set V} {x : V}
    (h : Block G T S) (hx : x ∈ S) (hu : x ∈ U.carrier) : S ⊆ U.carrier := by
  have path {i j : T} (w : (G.induce T).Walk i j) (hi : i.val ∈ U.carrier) :
      j.val ∈ U.carrier := by
    induction w with
    | nil => exact hi
    | cons e _ ih => exact ih (U.closed hi e)
  obtain ⟨C,rfl⟩ := h
  obtain ⟨i,hi,rfl⟩ := hx
  rintro _ ⟨j,hj,rfl⟩
  exact path (C.reachable_of_mem_supp hi hj).some hu

abbrev State (G : SimpleGraph V) (k : ℕ) (A : (graph G k).ConnectedComponent) := ↥A.supp
variable (A : (graph G k).ConnectedComponent) (U : Region G) (a b : Fin k)

def Active (S : Set V) (p : State G k A) : Prop :=
  Block G (pairSet p.val a b) S ∧ S ⊆ U.carrier

def marked (t : Finset (Set V)) (p : State G k A) : Set V :=
  {x | ∃ S ∈ t, Active A U a b S p ∧ x ∈ S}

lemma marked_insert (S : Set V) (t : Finset (Set V)) (p : State G k A) (x : V) :
    x ∈ marked A U a b (insert S t) p ↔
      (Active A U a b S p ∧ x ∈ S) ∨ x ∈ marked A U a b t p := by
  simp only [marked, Set.mem_ofPred_eq, Finset.mem_insert]
  constructor
  · rintro ⟨T,hT,h⟩
    rcases hT with rfl | hT
    · exact Or.inl h
    · exact Or.inr ⟨_,hT,h⟩
  · rintro (h | ⟨T,hT,h⟩)
    · exact ⟨_,Or.inl rfl,h⟩
    · exact ⟨_,Or.inr hT,h⟩

lemma preserve_pair (p q : State G k A) (S : Set V)
    (h : ∀ x, q.val x = KempePilot.flip p.val a b S x) : pairSet q.val a b = pairSet p.val a b := by
  ext x
  change (q.val x = a ∨ q.val x = b) ↔ (p.val x = a ∨ p.val x = b)
  rw [h]
  by_cases hs : x ∈ S
  · by_cases ha : p.val x = a
    · simp [KempePilot.flip,hs,ha]
    by_cases hb : p.val x = b
    · simp [KempePilot.flip,hs,hb]
    simp [KempePilot.flip,hs,swap_apply_of_ne_of_ne ha hb,ha,hb]
  · simp [KempePilot.flip,hs]

lemma single_exists (S : Set V) (p : State G k A)
    (h : Active A U a b S p) : ∃ q : State G k A, ∀ x, q.val x = KempePilot.flip p.val a b S x := by
  by_cases he : a = b
  · subst b
    exact ⟨p,fun x => by simp [KempePilot.flip]⟩
  let q := Coloring.mk (KempePilot.flip p.val a b S) (flip_proper h.1)
  have adj : (graph G k).Adj p.val q := ⟨a,b,he,S,h.1,fun _ => rfl⟩
  exact ⟨⟨q,A.mem_supp_of_adj_mem_supp p.property adj⟩,fun _ => rfl⟩

lemma add_block (S : Set V) (t : Finset (Set V)) (hs : S ∉ t)
    (p q : State G k A) (hq : ∀ x, q.val x = KempePilot.flip p.val a b (marked A U a b t p) x)
    (h : Active A U a b S p) (x : V) :
    KempePilot.flip q.val a b S x = KempePilot.flip p.val a b (marked A U a b (insert S t) p) x := by
  by_cases hx : x ∈ S
  · have hm : x ∉ marked A U a b t p := by
      rintro ⟨R,hr,hR,hxR⟩
      exact hs ((hR.1.unique h.1 hxR hx) ▸ hr)
    simp [KempePilot.flip,hq,hx,hm,marked_insert,h]
  · simp [KempePilot.flip,hq,hx,marked_insert]

lemma many_exists (t : Finset (Set V)) (p : State G k A) :
    ∃ q : State G k A, ∀ x, q.val x = KempePilot.flip p.val a b (marked A U a b t p) x := by
  induction t using Finset.induction_on with
  | empty => exact ⟨p,fun x => by simp [KempePilot.flip,marked]⟩
  | @insert S t hs ih =>
    obtain ⟨q,hq⟩ := ih
    by_cases h : Active A U a b S p
    · have h' : Active A U a b S q := by
        rwa [Active, preserve_pair A a b p q _ hq]
      obtain ⟨z,hz⟩ := single_exists A U a b S q h'
      exact ⟨z,fun x => (hz x).trans (add_block A U a b S t hs p q hq h x)⟩
    · exact ⟨q,fun x => by simp [hq,KempePilot.flip,marked_insert,h]⟩

def act (t : Finset (Set V)) (p : State G k A) : State G k A :=
  (many_exists A U a b t p).choose

lemma act_apply (t : Finset (Set V)) (p : State G k A) (x : V) :
    (act A U a b t p).val x = KempePilot.flip p.val a b (marked A U a b t p) x :=
  (many_exists A U a b t p).choose_spec x

lemma act_inv (t : Finset (Set V)) (p : State G k A) : act A U a b t (act A U a b t p) = p := by
  have he := preserve_pair A a b p _ _ (act_apply A U a b t p)
  have hm : marked A U a b t (act A U a b t p) = marked A U a b t p := by
    simp only [marked,Active,he]
  refine Subtype.ext (DFunLike.ext _ _ fun x => ?_)
  rw [act_apply,hm]
  by_cases hx : x ∈ marked A U a b t p <;> simp [KempePilot.flip,hx,act_apply]

def flips (t : Finset (Set V)) : Perm (State G k A) :=
  ⟨act A U a b t, act A U a b t, act_inv A U a b t, act_inv A U a b t⟩

def dir (S : Set V) : Perm (State G k A) := flips A U a b {S}

lemma flips_empty (p : State G k A) : flips A U a b ∅ p = p := by
  refine Subtype.ext (DFunLike.ext _ _ fun x => ?_)
  exact (act_apply A U a b ∅ p x).trans (by simp [KempePilot.flip,marked])

lemma dir_apply (S : Set V) (p : State G k A) (h : Active A U a b S p) (x : V) :
    (dir A U a b S p).val x = KempePilot.flip p.val a b S x := by
  exact (act_apply A U a b {S} p x).trans (by simp [KempePilot.flip,marked,h])

lemma dir_inactive (S : Set V) (p : State G k A) (h : ¬ Active A U a b S p) :
    dir A U a b S p = p := by
  refine Subtype.ext (DFunLike.ext _ _ fun x => ?_)
  exact (act_apply A U a b {S} p x).trans (by simp [KempePilot.flip,marked,h])

lemma dir_inv (S : Set V) (p : State G k A) : dir A U a b S (dir A U a b S p) = p :=
  act_inv A U a b {S} p

lemma flips_insert (S : Set V) (t : Finset (Set V)) (hs : S ∉ t) (p : State G k A) :
    flips A U a b (insert S t) p = dir A U a b S (flips A U a b t p) := by
  let q := flips A U a b t p
  have hq : ∀ x, q.val x = KempePilot.flip p.val a b (marked A U a b t p) x := act_apply A U a b t p
  have ha : Active A U a b S q ↔ Active A U a b S p := by
    rw [Active, preserve_pair A a b p q _ hq]; rfl
  by_cases h : Active A U a b S p
  · refine Subtype.ext (DFunLike.ext _ _ fun x => ?_)
    exact (act_apply A U a b _ p x).trans ((dir_apply A U a b S q (ha.mpr h) x).trans
      (add_block A U a b S t hs p q hq h x)).symm
  · change _ = dir A U a b S q
    rw [dir_inactive A U a b S q (mt ha.mp h)]
    refine Subtype.ext (DFunLike.ext _ _ fun x => ?_)
    exact (act_apply A U a b _ p x).trans (by simp [hq,KempePilot.flip,marked_insert,h])

lemma dir_comm (S R : Set V) (p : State G k A) :
    dir A U a b S (dir A U a b R p) = dir A U a b R (dir A U a b S p) := by
  by_cases h : S = R
  · subst R; rfl
  change dir A U a b S (flips A U a b {R} p) = dir A U a b R (flips A U a b {S} p)
  rw [← flips_insert _ _ _ _ _ _ (by simp [h]), ← flips_insert _ _ _ _ _ _ (by simp [Ne.symm h])]
  rw [Finset.pair_comm]

variable [Fintype V]

lemma all_apply (p : State G k A) (x : V) :
    (flips A U a b Finset.univ p).val x =
      if x ∈ U.carrier then swap a b (p.val x) else p.val x := by
  rw [show (flips A U a b Finset.univ p).val x =
    KempePilot.flip p.val a b (marked A U a b Finset.univ p) x from act_apply A U a b _ p x]
  by_cases hu : x ∈ U.carrier
  · by_cases hp : x ∈ pairSet p.val a b
    · obtain ⟨S,hS,hx⟩ := exists_block hp G
      have hm : x ∈ marked A U a b Finset.univ p :=
        ⟨S,Finset.mem_univ _,⟨hS,U.contains hS hx hu⟩,hx⟩
      simp [KempePilot.flip,hu,hm]
    · change ¬(p.val x = a ∨ p.val x = b) at hp
      simp [KempePilot.flip,swap_apply_of_ne_of_ne (mt Or.inl hp) (mt Or.inr hp)]
  · have hm : x ∉ marked A U a b Finset.univ p := by
      rintro ⟨_,_,h,hx⟩
      exact hu (h.2 hx)
    simp [KempePilot.flip,hu,hm]

lemma exists_palette (σ : Perm (Fin k)) (p : State G k A) :
    ∃ q : State G k A, ∀ x, q.val x = if x ∈ U.carrier then σ (p.val x) else p.val x := by
  induction σ using Perm.swap_induction_on with
  | one => exact ⟨p,fun x => by simp⟩
  | swap_mul σ a b _ ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨flips A U a b Finset.univ q, fun x => ?_⟩
    by_cases hx : x ∈ U.carrier <;> simp [all_apply,hq,hx]

def paint (σ : Perm (Fin k)) (p : State G k A) : State G k A :=
  (exists_palette A U σ p).choose

lemma paint_apply (σ : Perm (Fin k)) (p : State G k A) (x : V) :
    (paint A U σ p).val x = if x ∈ U.carrier then σ (p.val x) else p.val x :=
  (exists_palette A U σ p).choose_spec x

lemma paint_mul (σ π : Perm (Fin k)) (p : State G k A) :
    paint A U (σ * π) p = paint A U σ (paint A U π p) := by
  refine Subtype.ext (DFunLike.ext _ _ fun x => ?_)
  by_cases hx : x ∈ U.carrier <;> simp [paint_apply,hx]

lemma paint_one (p : State G k A) : paint A U 1 p = p := by
  refine Subtype.ext (DFunLike.ext _ _ fun x => ?_)
  simp [paint_apply]

def palette : Perm (Fin k) →* Perm (State G k A) where
  toFun σ := ⟨paint A U σ, paint A U σ⁻¹,
    fun p => by rw [← paint_mul, inv_mul_cancel, paint_one],
    fun p => by rw [← paint_mul, mul_inv_cancel, paint_one]⟩
  map_one' := Equiv.ext (paint_one A U)
  map_mul' σ π := Equiv.ext (paint_mul A U σ π)

lemma palette_apply (σ : Perm (Fin k)) (p : State G k A) (x : V) :
    (palette A U σ p).val x = if x ∈ U.carrier then σ (p.val x) else p.val x :=
  paint_apply A U σ p x

theorem flips_all : flips A U a b Finset.univ = palette A U (swap a b) := by
  refine Equiv.ext fun p => Subtype.ext (DFunLike.ext _ _ fun x => ?_)
  rw [all_apply,palette_apply]

#print axioms KempeModel.dir_comm
#print axioms KempeModel.flips_all
end KempeModel
