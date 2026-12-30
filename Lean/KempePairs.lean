module

public import KempeCube
public import KempeNeighbors
public import KempeEdges
public import Spec

@[expose] public section

/-!
Bridge the ordered transposition sum to the colour pairs of the state graph.
State the sign-coordinate criterion on exactly the active blocks at each state.
-/
open Equiv Finset KempePilot KempeModel
open scoped Classical
noncomputable section
namespace KempeComparison
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}

def pairs (k : ℕ) : Finset (Fin k × Fin k) := univ.filter (fun i => i.1 < i.2)

lemma pair_sum (d : Fin k → Fin k → ℝ)
    (hs : ∀ a b, d a b = d b a) (hd : ∀ a, d a a = 0) :
    (∑ a, ∑ b, d a b / 2) = ∑ i ∈ pairs k, d i.1 i.2 := by
  let w (a b : Fin k) := if a < b then d a b else 0
  have h (a b : Fin k) : d a b = w a b + w b a := by
    rcases lt_trichotomy a b with h|h|h
    · simp [w,h,not_lt.mpr h.le]
    · subst b; simp [w,hd]
    · simp [w,h,not_lt.mpr h.le,hs a b]
  unfold pairs
  rw [sum_filter]
  change _ = ∑ i : Fin k × Fin k, w i.1 i.2
  rw [Fintype.sum_prod_type' w]
  refine Eq.trans ?_ (KempeSlice.symmetrize_sum w)
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => congrArg (· / 2) (h a b)

variable (A : (graph G k).ConnectedComponent) (U : Region G)
variable (a b : Fin k) (f : State G k A → ℝ)

def blocks (p : State G k A) := univ.filter (fun S => Active A U a b S p)

/-- Only the two-colour components in U, without padding by inactive indices. -/
def SignAffine : Prop :=
  ∀ p : State G k A, ∃ C : ℝ, ∃ w : Set V → ℝ, ∀ t ⊆ blocks A U a b p,
    f (flips A U a b t p) = C + ∑ S ∈ blocks A U a b p, (if S ∈ t then -w S else w S)

lemma restrict_flip (p : State G k A) (t : Finset (Set V)) :
    flips A U a b (t ∩ blocks A U a b p) p = flips A U a b t p := by
  have he : marked A U a b (t ∩ blocks A U a b p) p = marked A U a b t p := by
    ext x
    constructor
    · rintro ⟨S,hS,h⟩
      exact ⟨S,(mem_inter.mp hS).1,h⟩
    · rintro ⟨S,hS,h,hx⟩
      exact ⟨S,mem_inter.mpr ⟨hS,mem_filter.mpr ⟨mem_univ _,h⟩⟩,h,hx⟩
  refine Subtype.ext (DFunLike.ext _ _ fun x => ?_)
  change (act A U a b (t ∩ blocks A U a b p) p).val x = (act A U a b t p).val x
  rw [act_apply,act_apply,he]

lemma affine_blocks :
    KempeCube.Affine (dir A U a b) (flips A U a b) univ f ↔ SignAffine A U a b f := by
  constructor
  · intro h p
    let w := fun S => (f p - f (dir A U a b S p)) / 2
    refine ⟨f p - ∑ S ∈ blocks A U a b p, w S, w, ?_⟩
    intro t ht
    rw [KempeCube.signed_sum _ _ ht, ← add_assoc, sub_add_cancel, h t (subset_univ t)]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    unfold w
    ring
  · intro h t _ p
    obtain ⟨C,w,hw⟩ := h p
    have base := hw ∅ (empty_subset _)
    simp only [flips_empty, notMem_empty, ite_false] at base
    have coeff (S : Set V) (hS : S ∈ blocks A U a b p) :
        f (dir A U a b S p) - f p = -2 * w S := by
      have ht := singleton_subset_iff.mpr hS
      have he := hw {S} ht
      rw [KempeCube.signed_sum _ _ ht, sum_singleton] at he
      unfold dir
      linarith only [he, base]
    have ht : t ∩ blocks A U a b p ⊆ blocks A U a b p := inter_subset_right
    have he := hw _ ht
    rw [restrict_flip, KempeCube.signed_sum _ _ ht, ← add_assoc, ← base] at he
    rw [he]
    congr 1
    calc
      _ = ∑ S ∈ t ∩ blocks A U a b p, (f (dir A U a b S p) - f p) :=
        sum_congr rfl fun S hS => (coeff S (mem_inter.mp hS).2).symm
      _ = _ := by
        refine sum_subset inter_subset_left fun S hS hnot => ?_
        have hn : ¬ Active A U a b S p := fun ha =>
          hnot (mem_inter.mpr ⟨hS,mem_filter.mpr ⟨mem_univ _,ha⟩⟩)
        rw [dir_inactive _ _ _ _ _ _ hn, sub_self]

def B (p : State G k A) : ℝ := KempeSlice.actionLap (palette A U) f p
def P (p : State G k A) : ℝ := KempeSlice.orbitMean (palette A U) f p

lemma B_pairs (p : State G k A) :
    B A U f p = ∑ i ∈ pairs k, (f p - f (flips A U i.1 i.2 univ p)) := by
  simp only [B, KempeSlice.actionLap, flips_all]
  apply pair_sum (fun a b => f p - f (palette A U (swap a b) p))
  · intro a b
    rw [swap_comm a b]
  · intro a
    rw [show swap a a = (1 : Perm (Fin k)) from swap_self a, map_one, Perm.one_apply, sub_self]

lemma pair_gap :
    KempeCube.energy (flips A U a b univ) f ≤ ∑ S, KempeCube.energy (dir A U a b S) f :=
  KempeCube.gap _ _ (dir_inv A U a b) (dir_comm A U a b)
    (flips_empty A U a b) (flips_insert A U a b) _ _

lemma pair_equal :
    KempeCube.energy (flips A U a b univ) f = ∑ S, KempeCube.energy (dir A U a b S) f ↔
      SignAffine A U a b f :=
  (KempeCube.equality _ _ (dir_inv A U a b) (dir_comm A U a b)
    (flips_empty A U a b) (flips_insert A U a b) _ _).trans (affine_blocks A U a b f)

#print axioms KempeComparison.pair_equal
end KempeComparison
