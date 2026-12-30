module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
The fixed-image slice step in Lemma 2.1 of Hexagon 2612.11655v1.
All swaps act on the right. The sums over positions are ordered, so each
off-diagonal generator has weight 1/2 here to count it once.
-/

open Equiv Finset
noncomputable section
namespace KempeSlice
abbrev Sn (k : ℕ) := Perm (Fin k)
variable {k n : ℕ}

def mass (F : Sn k → ℝ) := ∑ g, (F g)^2

def term (F : Sn k → ℝ) (a b : Fin k) (g : Sn k) :=
  F g * (F g - F (g * swap a b)) / 2

def energy (F : Sn k → ℝ) := ∑ a, ∑ b, ∑ g, term F a b g

def slot (s : Fin (n+2)) (a : Fin (n+1)) : Fin (n+2) := swap 0 s a.succ

def liftAt (s j : Fin (n+2)) (u : Sn (n+1)) : Sn (n+2) :=
  Perm.decomposeFin'Symm j u * swap 0 s

@[simp] lemma lift_image (s j : Fin (n+2)) (u : Sn (n+1)) :
    liftAt s j u s = j := by simp [liftAt]

lemma lift_swap (s j : Fin (n+2)) (u : Sn (n+1)) (a b : Fin (n+1)) :
    liftAt s j (u * swap a b) = liftAt s j u * swap (slot s a) (slot s b) := by
  have h (x : Fin (n+2)) :
      swap 0 s (swap (slot s a) (slot s b) x) =
        swap a.succ b.succ (swap 0 s x) := by
    rw [(swap 0 s).injective.map_swap]
    simp [slot]
  apply Equiv.ext
  intro x
  simp only [liftAt, Perm.mul_apply, h]
  generalize swap 0 s x = y
  cases y using Fin.cases with
  | zero => rw [swap_apply_of_ne_of_ne (Ne.symm a.succ_ne_zero) (Ne.symm b.succ_ne_zero)]; rfl
  | succ i =>
    rw [← (Fin.succ_injective _).map_swap a b i]
    simp

lemma slice_sum (s : Fin (n+2)) (f : Sn (n+2) → ℝ) :
    ∑ j, ∑ u, f (liftAt s j u) = ∑ g, f g := by
  let e : (Fin (n+2) × Sn (n+1)) ≃ Sn (n+2) :=
    Perm.decomposeFin'.symm.trans (Equiv.mulRight (swap 0 s))
  rw [← Fintype.sum_prod_type']
  exact e.sum_comp f

lemma slice_zero (F : Sn (n+2) → ℝ)
    (hz : ∀ s j, (∑ g : Sn (n+2), if g s = j then F g else 0) = 0)
    (s j : Fin (n+2)) : ∑ u, F (liftAt s j u) = 0 := by
  have h := hz s j
  rw [← slice_sum s] at h
  simpa [← Finset.ite_sum_zero] using h

lemma slot_sum (s : Fin (n+2)) (f : Fin (n+2) → ℝ) :
    ∑ a, f (slot s a) = (∑ a, f a) - f s := by
  have h := Equiv.sum_comp (swap 0 s) f
  rw [Fin.sum_univ_succ] at h
  simp only [swap_apply_left] at h
  unfold slot
  exact eq_sub_of_add_eq (by rw [add_comm]; exact h)

lemma multiplicity (w : Fin (n+2) → Fin (n+2) → ℝ) (hd : ∀ a, w a a = 0) :
    (∑ s, ∑ a, ∑ b, w (slot s a) (slot s b)) =
      (n : ℝ) * ∑ a, ∑ b, w a b := by
  have one (s : Fin (n+2)) :
      (∑ a, ∑ b, w (slot s a) (slot s b)) =
        (∑ a, ∑ b, w a b) - (∑ a, w a s) - (∑ b, w s b) := by
    simp_rw [slot_sum s, sum_sub_distrib]
    rw [slot_sum s (fun a => ∑ b, w a b), slot_sum s (fun a => w a s), hd]
    ring
  simp_rw [one, sum_sub_distrib]
  rw [Finset.sum_comm (f := fun s a => w a s)]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
  ring

/-- Energy on all fixed-image slices, including the exact generator multiplicity. -/
theorem energy_slices (F : Sn (n+2) → ℝ) :
    (∑ s, ∑ j, energy (fun u => F (liftAt s j u))) = (n : ℝ) * energy F := by
  let w (a b : Fin (n+2)) := ∑ g, term F a b g
  have hd (a : Fin (n+2)) : w a a = 0 := by
    have he : swap a a = (1 : Sn (n+2)) := swap_self a
    simp only [w, term, he, mul_one, sub_self, mul_zero, zero_div, sum_const_zero]
  refine Eq.trans ?_ (multiplicity w hd)
  apply sum_congr rfl
  intro s _
  unfold energy
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  unfold w
  rw [← slice_sum s]
  simp only [term, lift_swap]

/-- Inductive gap hypothesis in energy form for a smaller symmetric group. -/
def Gap (k : ℕ) : Prop :=
  ∀ f : Sn k → ℝ, (∑ g, f g) = 0 → (k : ℝ) * mass f ≤ energy f

/-- The strengthened estimate off the span of cells, conditional only on the
ordinary mean-zero bound at the preceding size. Here k = n + 2. -/
theorem slice_step (ih : Gap (n+1)) (F : Sn (n+2) → ℝ)
    (hz : ∀ s j, (∑ g : Sn (n+2), if g s = j then F g else 0) = 0) :
    ((n : ℝ) + 2) * (n + 1) * mass F ≤ (n : ℝ) * energy F := by
  have hs (s : Fin (n+2)) :
      ((n : ℝ) + 1) * mass F ≤ ∑ j, energy (fun u => F (liftAt s j u)) := by
    have hm : ∑ j, mass (fun u => F (liftAt s j u)) = mass F :=
      slice_sum s (fun g => (F g)^2)
    rw [← hm, mul_sum]
    apply sum_le_sum
    intro j _
    simpa only [Nat.cast_add, Nat.cast_one] using
      (ih (fun u => F (liftAt s j u)) (slice_zero F hz s j))
  have h := sum_le_sum (s := univ) (fun s _ => hs s)
  rw [energy_slices, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  simpa only [Nat.cast_add, Nat.cast_ofNat, mul_assoc] using h

/-- Off the cell span the energy is strictly above the first level. -/
theorem slice_strict (ih : Gap (n+1)) (F : Sn (n+2) → ℝ)
    (hz : ∀ s j, (∑ g : Sn (n+2), if g s = j then F g else 0) = 0)
    (hne : F ≠ 0) : ((n : ℝ) + 2) * mass F < energy F := by
  have hm : 0 < mass F := by
    obtain ⟨g,hg⟩ := Function.ne_iff.mp hne
    exact sum_pos' (fun i _ => sq_nonneg (F i)) ⟨g, mem_univ _, sq_pos_of_ne_zero hg⟩
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hp := mul_pos (show 0 < (n : ℝ) + 2 by linarith) hm
  by_contra! hle
  have h := mul_le_mul_of_nonneg_left hle hn
  linarith only [slice_step ih F hz, h, hp]

#print axioms KempeSlice.slice_strict
#print axioms KempeSlice.lift_swap
#print axioms KempeSlice.multiplicity
#print axioms KempeSlice.energy_slices
#print axioms KempeSlice.slice_step
end KempeSlice
