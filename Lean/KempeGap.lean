module

public import KempeSlice
public import Mathlib.Algebra.Module.Pi

@[expose] public section

/-!
The transposition comparison on the symmetric group in Hexagon 2612.11655v1,
Lemma 2.1. We retain the original pilot's right action and unnormalised sums.
-/

open Equiv Finset
noncomputable section
namespace KempeSlice
variable {k n : ℕ}

def pairing (F H : Sn k → ℝ) : ℝ := ∑ g, F g * H g

def cell (c : Fin k × Fin k) (g : Sn k) : ℝ :=
  if g c.1 = c.2 then 1 else 0

/-- A linear combination of cell indicators, in the paper's coefficient form. -/
def InCells (F : Sn k → ℝ) : Prop :=
  ∃ u : Fin k → Fin k → ℝ, ∀ g, F g = ∑ i, u i (g i)

def Vanishes (S : Finset (Fin k × Fin k)) (R : Sn k → ℝ) : Prop :=
  ∀ c ∈ S, pairing R (cell c) = 0

lemma pair_comm (F H : Sn k → ℝ) : pairing F H = pairing H F := by
  simp only [pairing, mul_comm]

lemma pair_sub (F G H : Sn k → ℝ) :
    pairing F (G - H) = pairing F G - pairing F H := by
  simp only [pairing, Pi.sub_apply, mul_sub, sum_sub_distrib]

lemma pair_scale (F G : Sn k → ℝ) (a : ℝ) :
    pairing F (a • G) = a * pairing F G := by
  simp only [pairing, Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm]

lemma pair_self (F : Sn k → ℝ) : pairing F F = mass F := by
  simp only [pairing, mass, sq]

lemma pair_definite (F : Sn k → ℝ) (h : pairing F F = 0) : F = 0 := by
  by_contra hn
  obtain ⟨g,hg⟩ := Function.ne_iff.mp hn
  have hp : 0 < mass F :=
    sum_pos' (fun i _ => sq_nonneg (F i)) ⟨g, mem_univ _, sq_pos_of_ne_zero hg⟩
  rw [pair_self] at h
  exact hp.ne' h

lemma one_cell (c : Fin k × Fin k) : InCells (cell c) := by
  refine ⟨fun i j => if i = c.1 then (if j = c.2 then 1 else 0) else 0, ?_⟩
  intro g
  simp [cell]

lemma combine {F G : Sn k → ℝ} (hf : InCells F) (hg : InCells G) (a : ℝ) :
    InCells (F + a • G) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  refine ⟨fun i j => u i j + a * v i j, ?_⟩
  intro g
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu, hv, sum_add_distrib, mul_sum]

/-- Successively remove cell directions. A redundant cell gives a zero
residual V, in which case the previous residual already vanishes on it. -/
theorem project (S : Finset (Fin k × Fin k)) :
    ∀ F : Sn k → ℝ, ∃ R, Vanishes S R ∧ InCells (F - R) ∧
      ∀ W, Vanishes S W → pairing W F = pairing W R := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro F
    refine ⟨F, by simp [Vanishes], ⟨fun _ _ => 0, ?_⟩, fun _ _ => rfl⟩
    simp
  | @insert c S _ ih =>
    intro F
    obtain ⟨R,hr,hl,he⟩ := ih F
    obtain ⟨V,hv,hm,hd⟩ := ih (cell c)
    let a := pairing R (cell c) / pairing V (cell c)
    have cancel : a * pairing V (cell c) = pairing R (cell c) := by
      by_cases h : pairing V (cell c) = 0
      · have vz := pair_definite V ((hd V hv).symm.trans h)
        rw [h, mul_zero, hd R hr, vz]
        simp [pairing]
      · exact div_mul_cancel₀ _ h
    have hv' : InCells V := by
      have h := combine (one_cell c) hm (-1)
      simpa only [neg_one_smul, ← sub_eq_add_neg, sub_sub_cancel] using h
    refine ⟨R - a • V, ?_, ?_, ?_⟩
    · intro d hd'
      rw [pair_comm, pair_sub, pair_scale, pair_comm _ R, pair_comm _ V]
      rcases mem_insert.mp hd' with rfl | hs
      · exact sub_eq_zero.mpr cancel.symm
      · rw [hr d hs, hv d hs, mul_zero, sub_zero]
    · rw [sub_sub_eq_add_sub, add_sub_right_comm]
      exact combine hl hv' a
    · intro W hw
      have hw' : Vanishes S W := fun d h => hw d (mem_insert_of_mem h)
      have hz : pairing W V = 0 := (hd W hw').symm.trans (hw c (mem_insert_self _ _))
      rw [he W hw', pair_sub, pair_scale, hz, mul_zero, sub_zero]

def lap (F : Sn k → ℝ) (g : Sn k) : ℝ :=
  ∑ a : Fin k, ∑ b : Fin k, (F g - F (g * swap a b)) / 2

lemma lap_sub (F H : Sn k → ℝ) : lap (F - H) = lap F - lap H := by
  funext g
  simp only [lap, Pi.sub_apply, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

lemma expand_pair (F H : Sn k → ℝ) :
    pairing F (lap H) =
      ∑ a : Fin k, ∑ b : Fin k, ∑ g, F g * (H g - H (g * swap a b)) / 2 := by
  simp only [pairing, lap, mul_sum, ← mul_div_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_comm

lemma energy_pair (F : Sn k → ℝ) : energy F = pairing F (lap F) :=
  (expand_pair F F).symm

lemma symmetric (F H : Sn k → ℝ) : pairing F (lap H) = pairing H (lap F) := by
  rw [expand_pair, expand_pair]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have h := Equiv.sum_comp (Equiv.mulRight (swap a b : Sn k)) (fun g => F g * H (g * swap a b))
  have he : (swap a b : Sn k) * swap a b = 1 := by
    ext i
    simp
  simp only [Equiv.coe_mulRight, mul_assoc, he, mul_one] at h
  simp only [div_eq_mul_inv, ← sum_mul, mul_sub, sum_sub_distrib]
  rw [← h]
  simp only [mul_comm]

lemma transposition_diff (u : Fin k → Fin k → ℝ) (g : Sn k) (a b : Fin k) :
    (∑ i, u i (g i)) - (∑ i, u i ((g * swap a b) i)) =
      (u a (g a) - u a (g b)) + (u b (g b) - u b (g a)) := by
  rw [← sum_sub_distrib]
  calc
    _ = ∑ i, ((if i = a then u a (g a) - u a (g b) else 0) +
              (if i = b then u b (g b) - u b (g a) else 0)) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases ha : i = a
      · subst i
        by_cases hab : a = b
        · subst b; simp
        · simp [hab]
      · by_cases hb : i = b
        · subst i; simp [ha]
        · simp [ha, hb, swap_apply_of_ne_of_ne ha hb]
    _ = _ := by simp [sum_add_distrib]

lemma symmetrize_sum (d : Fin k → Fin k → ℝ) :
    (∑ a, ∑ b, (d a b + d b a) / 2) = ∑ a, ∑ b, d a b := by
  simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib]
  rw [sum_comm (f := fun a b => d b a)]
  ring

/-- The concrete Laplacian has slope k on the cell span modulo constants. -/
theorem lap_cells {F : Sn k → ℝ} (hf : InCells F) :
    ∃ C : ℝ, ∀ g, lap F g = (k : ℝ) * F g - C := by
  obtain ⟨u,hu⟩ := hf
  refine ⟨∑ a, ∑ j, u a j, fun g => ?_⟩
  simp only [lap, hu, transposition_diff]
  rw [symmetrize_sum (fun a b => u a (g a) - u a (g b))]
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Equiv.sum_comp g, mul_sum]

lemma pair_cells {L : Sn k → ℝ} (hl : InCells L) (W : Sn k → ℝ)
    (hw : ∑ g, W g = 0) : pairing W (lap L) = (k : ℝ) * pairing W L := by
  obtain ⟨C,h⟩ := lap_cells hl
  simp only [pairing, h, mul_sub, sum_sub_distrib, ← sum_mul, hw, zero_mul, sub_zero]
  simp only [mul_sum, mul_left_comm]

lemma deficit {F R : Sn k → ℝ} (hf : ∑ g, F g = 0) (hr : ∑ g, R g = 0)
    (hl : InCells (F - R)) :
    energy F - (k : ℝ) * mass F = energy R - (k : ℝ) * mass R := by
  have h := pair_cells hl F hf
  have h' := pair_cells hl R hr
  rw [lap_sub, pair_sub, pair_sub, pair_self, ← energy_pair, symmetric F R, pair_comm F R] at h
  rw [lap_sub, pair_sub, pair_sub, pair_self, ← energy_pair] at h'
  linarith only [h,h']

lemma strict_step (ih : Gap (n+1)) (F : Sn (n+2) → ℝ) (hf : ∑ g, F g = 0)
    (hn : ¬ InCells F) : ((↑(n+2 : ℕ) : ℝ) * mass F) < energy F := by
  obtain ⟨R,hr,hl,_⟩ := project univ F
  have hz (s j : Fin (n+2)) :
      (∑ g : Sn (n+2), if g s = j then R g else 0) = 0 := by
    simpa [pairing, cell, mul_ite] using hr (s,j) (mem_univ _)
  have hs : ∑ g, R g = 0 := by
    have h := sum_eq_zero (s := univ) (fun j _ => hz 0 j)
    rw [sum_comm] at h
    simpa using h
  have hne : R ≠ 0 := by
    intro e
    apply hn
    simpa [e] using hl
  have h := deficit hf hs hl
  have hh := slice_strict ih R hz hne
  simp only [Nat.cast_add, Nat.cast_ofNat] at h ⊢
  linarith only [h, hh]

lemma equality_of_cells {F : Sn k → ℝ} (hf : ∑ g, F g = 0) (hc : InCells F) :
    energy F = (k : ℝ) * mass F := by
  rw [energy_pair, pair_cells hc F hf, pair_self]

/-- Induction starts on the trivial group. The strict estimate also handles
degree two without dividing by k - 2. -/
theorem gap_all (n : ℕ) : Gap (n+1) := by
  induction n with
  | zero =>
    intro F hf
    have h : F = 0 := by
      funext g
      rw [Finset.sum_eq_single_of_mem g (mem_univ g)] at hf
      · exact hf
      · exact fun b _ hb => (hb (Equiv.ext fun i => Subsingleton.elim (α := Fin 1) (b i) (g i))).elim
    simp [h, mass, energy, term]
  | succ n ih =>
    intro F hf
    by_cases hc : InCells F
    · exact (equality_of_cells hf hc).ge
    · exact (strict_step ih F hf hc).le

theorem mean_zero_equality (F : Sn (n+2) → ℝ) (hf : ∑ g, F g = 0) :
    energy F = (↑(n+2 : ℕ) : ℝ) * mass F ↔ InCells F := by
  refine ⟨fun h => ?_, equality_of_cells hf⟩
  by_contra hn
  exact (strict_step (gap_all n) F hf hn).ne' h


def avg (F : Sn k → ℝ) : ℝ := (∑ g, F g) / (Fintype.card (Sn k) : ℝ)
def center (F : Sn k → ℝ) : Sn k → ℝ := F - fun _ => avg F

lemma card_ne (k : ℕ) : (Fintype.card (Sn k) : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

lemma sum_center (F : Sn k → ℝ) : ∑ g, center F g = 0 := by
  simp only [center, Pi.sub_apply, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, avg]
  rw [mul_div_cancel₀ _ (card_ne k), sub_self]

lemma lap_center (F : Sn k → ℝ) : lap (center F) = lap F := by
  funext g
  simp only [lap, center, Pi.sub_apply, sub_sub_sub_cancel_right]

lemma energy_center (F : Sn k → ℝ) : energy (center F) = energy F := by
  rw [energy_pair, lap_center, symmetric, lap_center, ← energy_pair]

lemma const_cells (C : ℝ) : InCells (fun _ : Sn (n+2) => C) := by
  refine ⟨fun i _ => if i = 0 then C else 0, ?_⟩
  intro g
  simp

lemma center_cells (F : Sn (n+2) → ℝ) : InCells (center F) ↔ InCells F := by
  constructor
  · intro h
    simpa only [center, one_smul, sub_add_cancel] using combine h (const_cells (avg F)) 1
  · intro h
    simpa only [center, neg_one_smul, ← sub_eq_add_neg] using combine h (const_cells (avg F)) (-1)

/-- Sharp comparison on S_k, for arbitrary real functions and every k ≥ 2. -/
theorem transposition_gap (F : Sn (n+2) → ℝ) :
    (↑(n+2 : ℕ) : ℝ) * mass (center F) ≤ energy F := by
  rw [← energy_center F]
  exact gap_all (n+1) (center F) (sum_center F)

/-- The entire equality space in the coefficient form of Lemma 2.1. -/
theorem transposition_equality (F : Sn (n+2) → ℝ) :
    energy F = (↑(n+2 : ℕ) : ℝ) * mass (center F) ↔
      ∃ u : Fin (n+2) → Fin (n+2) → ℝ, ∀ g, F g = ∑ s, u s (g s) := by
  rw [← energy_center F, mean_zero_equality _ (sum_center F)]
  exact center_cells F

lemma pair_center (F : Sn k → ℝ) : pairing F (center F) = mass (center F) := by
  rw [← pair_self (center F), pair_comm F (center F)]
  have h : pairing (center F) (fun _ => avg F) = 0 := by
    unfold pairing
    rw [← sum_mul, sum_center, zero_mul]
  exact (show pairing (center F) F = pairing (center F) (F - fun _ => avg F) by
    rw [pair_sub, h, sub_zero])

lemma sum_lap (F : Sn k → ℝ) : ∑ g, lap F g = 0 := by
  simpa [pairing, show lap (fun _ : Sn k => (1 : ℝ)) = 0 by
    funext g; simp [lap]] using symmetric (fun _ => 1) F

/-- Operator kernel, without a mean-zero assumption. -/
theorem transposition_kernel (F : Sn (n+2) → ℝ) :
    (∀ g, lap F g = (↑(n+2 : ℕ) : ℝ) * center F g) ↔ InCells F := by
  constructor
  · intro h
    apply (transposition_equality F).mp
    rw [energy_pair, ← pair_center]
    simp only [pairing, h, mul_sum, mul_left_comm]
  · intro h
    obtain ⟨C,hC⟩ := lap_cells ((center_cells F).mpr h)
    have hz := sum_lap (center F)
    simp only [hC, sum_sub_distrib, ← mul_sum, sum_center, mul_zero, zero_sub, neg_eq_zero,
      sum_const, card_univ, nsmul_eq_mul] at hz
    have hc := (mul_eq_zero.mp hz).resolve_left (card_ne _)
    intro g
    rw [← lap_center F, hC, hc, sub_zero]

/-- A centred cell is nonzero, has zero sum and realises the eigenvalue k. -/
theorem sharp (n : ℕ) :
    ∃ F : Sn (n+2) → ℝ, F ≠ 0 ∧ (∑ g, F g) = 0 ∧
      ∀ g, lap F g = (↑(n+2 : ℕ) : ℝ) * F g := by
  let i : Fin (n+2) := ⟨0, by omega⟩
  let j : Fin (n+2) := ⟨1, by omega⟩
  have hji : j ≠ i := by intro h; have := congrArg Fin.val h; exact Nat.one_ne_zero this
  let F := cell (i,i)
  refine ⟨center F, ?_, sum_center F, fun g => ?_⟩
  · intro hz
    have ha := congrFun hz 1
    have hb := congrFun hz (swap i j)
    simp only [center, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at ha hb
    have h := ha.trans hb.symm
    simp [F, cell, hji] at h
  · rw [lap_center]
    exact (transposition_kernel F).mpr (one_cell _) g

/-- Conjugating reindexes the ordered sum, including its diagonal terms. -/
lemma lap_left (F : Sn k → ℝ) (g : Sn k) :
    lap F g = ∑ a : Fin k, ∑ b : Fin k, (F g - F (swap a b * g)) / 2 := by
  have hs (a b : Fin k) : g * swap a b = swap (g a) (g b) * g :=
    Equiv.ext fun i => g.injective.map_swap a b i
  simp only [lap, hs]
  let d (a b : Fin k) := (F g - F (swap a b * g)) / 2
  calc
    (∑ a, ∑ b, d (g a) (g b)) = ∑ a, ∑ b, d (g a) b :=
      sum_congr rfl fun a _ => Equiv.sum_comp g (d (g a))
    _ = ∑ a, ∑ b, d a b := Equiv.sum_comp g (fun a => ∑ b, d a b)

section Action
variable {X : Type*} (ρ : Sn k →* Perm X) (f : X → ℝ)

def pull (p : X) (g : Sn k) : ℝ := f (ρ g p)
def orbitMean (p : X) : ℝ := avg (pull ρ f p)
def actionLap (p : X) : ℝ :=
  ∑ a : Fin k, ∑ b : Fin k, (f p - f (ρ (swap a b) p)) / 2

lemma lap_pull (p : X) (g : Sn k) :
    lap (pull ρ f p) g = actionLap ρ f (ρ g p) := by
  rw [lap_left]
  simp only [pull, actionLap, map_mul, Perm.mul_apply]

lemma center_pull (p : X) (g : Sn k) :
    center (pull ρ f p) g = f (ρ g p) - orbitMean ρ f (ρ g p) := by
  have h := Equiv.sum_comp (Equiv.mulRight g) (pull ρ f p)
  simp only [Equiv.coe_mulRight, pull, map_mul, Perm.mul_apply] at h
  simp only [center, Pi.sub_apply, avg, pull, orbitMean, h]

/-- The third kernel comparison on any action, including nonfree actions. -/
theorem action_kernel (σ : Sn (n+2) →* Perm X) (h : X → ℝ) :
    (∀ p, actionLap σ h p = (↑(n+2 : ℕ) : ℝ) * (h p - orbitMean σ h p)) ↔
      ∀ p, ∃ u : Fin (n+2) → Fin (n+2) → ℝ, ∀ g : Sn (n+2), h (σ g p) = ∑ s, u s (g s) := by
  constructor
  · intro eqn p
    apply (transposition_kernel (pull σ h p)).mp
    intro g
    rw [lap_pull, center_pull, eqn]
  · intro hc p
    have e := (transposition_kernel (pull σ h p)).mpr (hc p) 1
    rw [lap_pull, center_pull, map_one, Perm.one_apply] at e
    exact e

variable [Fintype X]

/-- Sum over all base points instead of choosing orbit representatives.
For each g the action is a permutation, so the common factor is |S_k|. -/
lemma sum_pulls (w : X → ℝ) :
    (∑ p, ∑ g, w (ρ g p)) = (Fintype.card (Sn k) : ℝ) * ∑ p, w p := by
  rw [sum_comm]
  simp_rw [fun g => Equiv.sum_comp (ρ g) w]
  rw [sum_const, card_univ, nsmul_eq_mul]

lemma action_deficit (σ : Sn (n+2) →* Perm X) (h : X → ℝ) :
    (∑ p, (energy (pull σ h p) - (↑(n+2 : ℕ) : ℝ) * mass (center (pull σ h p)))) =
      (Fintype.card (Sn (n+2)) : ℝ) *
        ((∑ p, h p * actionLap σ h p) - (↑(n+2 : ℕ) : ℝ) * ∑ p, (h p - orbitMean σ h p)^2) := by
  simp only [sum_sub_distrib, mass, center_pull, energy_pair, pairing, lap_pull, pull, ← mul_sum]
  rw [sum_pulls σ (fun x => (h x - orbitMean σ h x)^2),
      sum_pulls σ (fun x => h x * actionLap σ h x)]
  ring

theorem action_gap (σ : Sn (n+2) →* Perm X) (h : X → ℝ) :
    (↑(n+2 : ℕ) : ℝ) * (∑ p, (h p - orbitMean σ h p)^2) ≤ ∑ p, h p * actionLap σ h p := by
  have b := sum_nonneg (s := univ) (fun p _ => sub_nonneg.mpr (transposition_gap (pull σ h p)))
  rw [action_deficit] at b
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right b (Nat.cast_pos.mpr Fintype.card_pos))

theorem action_equality (σ : Sn (n+2) →* Perm X) (h : X → ℝ) :
    (∑ p, h p * actionLap σ h p) = (↑(n+2 : ℕ) : ℝ) * (∑ p, (h p - orbitMean σ h p)^2) ↔
      ∀ p, ∃ u : Fin (n+2) → Fin (n+2) → ℝ, ∀ g : Sn (n+2), h (σ g p) = ∑ s, u s (g s) := by
  have hz := sum_eq_zero_iff_of_nonneg (s := univ)
    (fun p _ => sub_nonneg.mpr (transposition_gap (pull σ h p)))
  rw [action_deficit, mul_eq_zero, or_iff_right (card_ne _)] at hz
  simp only [mem_univ, forall_true_left, sub_eq_zero, transposition_equality] at hz
  exact hz

end Action

#print axioms KempeSlice.gap_all
#print axioms KempeSlice.mean_zero_equality
#print axioms KempeSlice.transposition_gap
#print axioms KempeSlice.transposition_equality
#print axioms KempeSlice.transposition_kernel
#print axioms KempeSlice.action_gap
#print axioms KempeSlice.action_kernel
#print axioms KempeSlice.sharp
#print axioms KempeSlice.action_equality
end KempeSlice
