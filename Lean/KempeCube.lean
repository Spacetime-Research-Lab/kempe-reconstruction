module

public import KempeSlice

@[expose] public section

/-!
The cube comparison for commuting involutions. An inactive coordinate may
act trivially. The total flip has no more energy than the sum of the single
flips. Equality is exactly affine dependence on the set of flipped coordinates,
equivalently on their sign coordinates. The argument includes the empty cube.
-/

open Equiv Finset
noncomputable section
namespace KempeCube

variable {I X : Type*} [Fintype X] [DecidableEq I]

def energy (e : Perm X) (f : X → ℝ) : ℝ := ∑ p, f p * (f p - f (e p))

/-- Four copies of the gain from separating two commuting involutions
give the sum of the squared mixed differences. -/
lemma squares (a b c : Perm X)
    (ha : ∀ p, a (a p) = p) (hb : ∀ p, b (b p) = p)
    (hab : ∀ p, a (b p) = b (a p)) (hc : ∀ p, c p = a (b p)) (f : X → ℝ) :
    4 * (energy a f + energy b f - energy c f) =
      ∑ p, (f p - f (a p) - f (b p) + f (c p))^2 := by
  let q := fun p => f p * (f p - f (a p) - f (b p) + f (c p))
  have hq : energy a f + energy b f - energy c f = ∑ p, q p := by
    simp only [energy, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    unfold q
    ring
  have localSq (p : X) :
      q p + q (a p) + q (b p) + q (c p) = (f p - f (a p) - f (b p) + f (c p))^2 := by
    have hba : b (a p) = a (b p) := (hab p).symm
    have hbab : b (a (b p)) = a p := by rw [← hab, hb]
    simp only [q, hc, ha, hb, hba, hbab]
    ring
  rw [hq]
  simp only [← localSq, sum_add_distrib, Equiv.sum_comp a q, Equiv.sum_comp b q,
    Equiv.sum_comp c q]
  ring

variable (τ : I → Perm X) (T : Finset I → Perm X)

/-- In binary coordinates the constant is the value at the base point and
the coefficients are the first differences there. -/
def Affine (s : Finset I) (f : X → ℝ) : Prop :=
  ∀ t ⊆ s, ∀ p, f (T t p) = f p + ∑ i ∈ t, (f (τ i p) - f p)

def loss (s : Finset I) (f : X → ℝ) : ℝ :=
  (∑ i ∈ s, energy (τ i) f) - energy (T s) f

omit [Fintype X] [DecidableEq I] in
lemma affine_endpoint (s : Finset I) (f : X → ℝ) (h : Affine τ T s f) :
    ∀ p, f p - f (T s p) = ∑ i ∈ s, (f p - f (τ i p)) := by
  intro p
  rw [h s (Subset.refl s) p, sum_sub_distrib, sum_sub_distrib]
  ring

omit [DecidableEq I] in
lemma endpoint_energy (s : Finset I) (f : X → ℝ)
    (h : ∀ p, f p - f (T s p) = ∑ i ∈ s, (f p - f (τ i p))) :
    energy (T s) f = ∑ i ∈ s, energy (τ i) f := by
  simp only [energy, h, mul_sum]
  exact sum_comm

variable (hinv : ∀ i p, τ i (τ i p) = p)
variable (hcomm : ∀ i j p, τ i (τ j p) = τ j (τ i p))
variable (he : ∀ p, T ∅ p = p)
variable (hi : ∀ i s, i ∉ s → ∀ p, T (insert i s) p = τ i (T s p))

include hcomm he hi in
omit [Fintype X] in
lemma commute_total (i : I) (s : Finset I) (p : X) :
    τ i (T s p) = T s (τ i p) := by
  induction s using Finset.induction_on with
  | empty => rw [he, he]
  | @insert j t hj ih => rw [hi _ _ hj, hi _ _ hj, hcomm, ih]

include hinv hcomm he hi

omit [Fintype X] in
lemma involution_total (s : Finset I) (p : X) : T s (T s p) = p := by
  induction s using Finset.induction_on with
  | empty => rw [he, he]
  | @insert i t hi' ih =>
    rw [hi _ _ hi', hi _ _ hi', ← commute_total τ T hcomm he hi, hinv, ih]

lemma gain (i : I) (s : Finset I) (h : i ∉ s) (f : X → ℝ) :
    4 * (loss τ T (insert i s) f - loss τ T s f) =
      ∑ p, (f p - f (τ i p) - f (T s p) + f (T (insert i s) p))^2 := by
  rw [← squares _ _ _ (hinv i) (involution_total τ T hinv hcomm he hi s)
    (commute_total τ T hcomm he hi i s) (hi i s h)]
  unfold loss
  rw [sum_insert h]
  ring

lemma grow (i : I) (s : Finset I) (f : X → ℝ) :
    loss τ T s f ≤ loss τ T (insert i s) f := by
  by_cases h : i ∈ s
  · rw [insert_eq_of_mem h]
  have h0 : 0 ≤ 4 * (loss τ T (insert i s) f - loss τ T s f) := by
    rw [gain τ T hinv hcomm he hi i s h]
    exact sum_nonneg fun _ _ => sq_nonneg _
  linarith only [h0]

lemma monotone_loss (s t : Finset I) (hst : s ⊆ t) (f : X → ℝ) :
    loss τ T s f ≤ loss τ T t f := by
  have aux (u : Finset I) : loss τ T s f ≤ loss τ T (u ∪ s) f := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert i v _ ih =>
      rw [insert_union]
      exact ih.trans (grow τ T hinv hcomm he hi i (v ∪ s) f)
  simpa only [union_eq_left.mpr hst] using aux t

theorem gap (s : Finset I) (f : X → ℝ) :
    energy (T s) f ≤ ∑ i ∈ s, energy (τ i) f := by
  have h := monotone_loss τ T hinv hcomm he hi ∅ s (empty_subset _) f
  have hz : loss τ T ∅ f = 0 := by simp [loss, energy, he]
  rw [hz] at h
  exact sub_nonneg.mp h

theorem equality (s : Finset I) (f : X → ℝ) :
    energy (T s) f = ∑ i ∈ s, energy (τ i) f ↔ Affine τ T s f := by
  refine ⟨fun eq => ?_, fun h => endpoint_energy τ T s f (affine_endpoint τ T s f h)⟩
  have hz (t : Finset I) (ht : t ⊆ s) : loss τ T t f = 0 := by
    have h := monotone_loss τ T hinv hcomm he hi t s ht f
    have hs : loss τ T s f = 0 := sub_eq_zero.mpr eq.symm
    rw [hs] at h
    exact le_antisymm h (sub_nonneg.mpr (gap τ T hinv hcomm he hi t f))
  intro t ht p
  induction t using Finset.induction_on with
  | empty => simp [he]
  | @insert i t hit ih =>
    have ht' := (insert_subset_iff.mp ht).2
    have h := gain τ T hinv hcomm he hi i t hit f
    rw [hz _ ht, hz _ ht', sub_zero, mul_zero] at h
    have hm := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h.symm p (mem_univ p)
    have h0 := sq_eq_zero_iff.mp hm
    rw [sum_insert hit]
    linarith only [h0, ih ht']

theorem kernel (s : Finset I) (f : X → ℝ) :
    (∀ p, f p - f (T s p) = ∑ i ∈ s, (f p - f (τ i p))) ↔ Affine τ T s f :=
  ⟨fun h => (equality τ T hinv hcomm he hi s f).mp (endpoint_energy τ T s f h),
   affine_endpoint τ T s f⟩


/-- A sign is +1 at the base point and -1 when its coordinate is flipped.
The constant and coefficients are chosen separately for each base point. -/
def Signed (s : Finset I) (f : X → ℝ) : Prop :=
  ∀ p, ∃ C : ℝ, ∃ w : I → ℝ, ∀ t ⊆ s,
    f (T t p) = C + ∑ i ∈ s, (if i ∈ t then -w i else w i)

omit [Fintype X] hinv hcomm he hi in
lemma signed_sum (s t : Finset I) (ht : t ⊆ s) (w : I → ℝ) :
    (∑ i ∈ s, if i ∈ t then -w i else w i) =
      (∑ i ∈ s, w i) + ∑ i ∈ t, (-2 * w i) := by
  have hf : s.filter (fun i => i ∈ t) = t := by
    ext i
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun hi => ht hi
  calc
    _ = ∑ i ∈ s, (w i + if i ∈ t then -2 * w i else 0) := by
      refine sum_congr rfl fun i _ => ?_
      split <;> ring
    _ = _ := by rw [sum_add_distrib, ← sum_filter, hf]

omit [Fintype X] hinv hcomm in
theorem affine_iff_signed (s : Finset I) (f : X → ℝ) :
    Affine τ T s f ↔ Signed T s f := by
  constructor
  · intro h p
    let w := fun i => (f p - f (τ i p)) / 2
    refine ⟨f p - ∑ i ∈ s, w i, w, ?_⟩
    intro t ht
    rw [signed_sum s t ht, ← add_assoc, sub_add_cancel, h t ht]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    dsimp [w]
    ring
  · intro h t ht p
    obtain ⟨C,w,hw⟩ := h p
    have base := hw ∅ (empty_subset s)
    simp only [he, notMem_empty, ite_false] at base
    have coeff (i : I) (hit : i ∈ t) : f (τ i p) - f p = -2 * w i := by
      have his : ({i} : Finset I) ⊆ s := singleton_subset_iff.mpr (ht hit)
      have h := hw {i} his
      rw [signed_sum s _ his, sum_singleton] at h
      have hi' := hi i ∅ (notMem_empty i) p
      rw [he] at hi'
      rw [show T {i} p = τ i p from hi'] at h
      linarith only [base,h]
    rw [hw t ht, signed_sum s t ht, sum_congr rfl coeff, base, add_assoc]

#print axioms KempeCube.affine_iff_signed
#print axioms KempeCube.gap
#print axioms KempeCube.equality
#print axioms KempeCube.kernel
end KempeCube
