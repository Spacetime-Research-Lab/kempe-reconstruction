module

public import KempePairs

@[expose] public section

/-!
Hexagon 2612.11655v1, Lemma 2.1. All operators below act on one connected
component of the unlabelled Kempe graph with the counting inner product.
-/

open Equiv Finset KempePilot KempeModel KempeEdges
open scoped Classical
noncomputable section
namespace KempeComparison
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
variable (A : (graph G k).ConnectedComponent) (U : Region G)
variable (f : State G k A → ℝ)

def Edge (p q : State G k A) : Prop := Move p.val q.val
def L := lap (Edge A) f
def LU := lap (Inside A U) f
def K (p : State G k A) : ℝ := (k : ℝ) * (f p - P A U f p)

def OutsideConstant : Prop :=
  ∀ p q, Edge A p q → ¬ Inside A U p q → f p = f q

def OnCubes : Prop := ∀ i ∈ pairs k, SignAffine A U i.1 i.2 f

def OnOrbits : Prop :=
  ∀ p, ∃ u : Fin k → Fin k → ℝ, ∀ g : Perm (Fin k), f (palette A U g p) = ∑ s, u s (g s)

lemma omitted :
    form f (LU A U f) ≤ form f (L A f) ∧
    (form f (L A f) = form f (LU A U f) ↔ OutsideConstant A U f) ∧
    ((∀ p, L A f p = LU A U f p) ↔ OutsideConstant A U f) :=
  KempeEdges.comparison (Edge A) (Inside A U) (fun _ _ h => Move.symm h)
    (fun _ _ h => ⟨h.1.symm, fun v hv => (h.2 v hv).symm⟩) (fun _ _ h => h.1) f

lemma LU_pairs (p : State G k A) :
    LU A U f p =
    ∑ i ∈ pairs k, ∑ S, (f p - f (dir A U i.1 i.2 S p)) :=
  neighbors A U f p

lemma B_form :
    form f (B A U f) = ∑ i ∈ pairs k, KempeCube.energy (flips A U i.1 i.2 univ) f := by
  simp only [form, B_pairs, mul_sum, KempeCube.energy]
  exact sum_comm

lemma LU_form :
    form f (LU A U f) = ∑ i ∈ pairs k, ∑ S, KempeCube.energy (dir A U i.1 i.2 S) f := by
  simp only [form, LU_pairs, mul_sum, KempeCube.energy]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

lemma cubes :
    form f (B A U f) ≤ form f (LU A U f) ∧
    (form f (LU A U f) = form f (B A U f) ↔ OnCubes A U f) ∧
    ((∀ p, LU A U f p = B A U f p) ↔ OnCubes A U f) := by
  have h (i : Fin k × Fin k) (_ : i ∈ pairs k) := pair_gap A U i.1 i.2 f
  have exact_eq : form f (LU A U f) = form f (B A U f) ↔ OnCubes A U f := by
    rw [LU_form, B_form, eq_comm, sum_eq_sum_iff_of_le h]
    simp only [pair_equal, OnCubes]
  refine ⟨?_, exact_eq, ⟨fun e => exact_eq.mp (by rw [funext e]), ?_⟩⟩
  · rw [B_form, LU_form]
    exact sum_le_sum h
  · intro ha p
    rw [LU_pairs, B_pairs]
    refine sum_congr rfl fun i hi => ?_
    have hc := (affine_blocks A U i.1 i.2 f).mpr (ha i hi)
    exact (KempeCube.affine_endpoint _ _ _ _ hc p).symm

/-- Squared distance from the group average equals its quadratic form. -/
lemma K_form :
    form f (K A U f) = (k : ℝ) * ∑ p, (f p - P A U f p)^2 := by
  let σ := palette A U
  have he (p : State G k A) := KempeSlice.pair_center (KempeSlice.pull σ f p)
  have h := sum_congr (s₁ := univ) rfl (fun p _ => he p)
  simp only [KempeSlice.pairing, KempeSlice.mass, KempeSlice.center_pull, KempeSlice.pull] at h
  rw [KempeSlice.sum_pulls σ (fun p => f p * (f p - KempeSlice.orbitMean σ f p)),
      KempeSlice.sum_pulls σ (fun p => (f p - KempeSlice.orbitMean σ f p)^2)] at h
  have hm : (∑ p, f p * (f p - P A U f p)) = ∑ p, (f p - P A U f p)^2 :=
    mul_left_cancel₀ (KempeSlice.card_ne k) h
  rw [← hm]
  simp only [form, K, mul_sum, mul_left_comm]

lemma orbits (hk : 2 ≤ k) :
    form f (K A U f) ≤ form f (B A U f) ∧
    (form f (B A U f) = form f (K A U f) ↔ OnOrbits A U f) ∧
    ((∀ p, B A U f p = K A U f p) ↔ OnOrbits A U f) := by
  rw [K_form]
  exact KempeSpec.comparison hk (palette A U) f

/-- The complete comparison, including quadratic equalities and operator kernels.
A region is any union of base components. Use Region.whole or Region.component
to obtain the two choices of U in the published statement. -/
theorem lemma_2_1 (hk : 2 ≤ k) :
    form f (LU A U f) ≤ form f (L A f) ∧
    form f (B A U f) ≤ form f (LU A U f) ∧
    form f (K A U f) ≤ form f (B A U f) ∧
    ((∀ p, L A f p = LU A U f p) ↔ OutsideConstant A U f) ∧
    ((∀ p, LU A U f p = B A U f p) ↔ OnCubes A U f) ∧
    ((∀ p, B A U f p = K A U f p) ↔ OnOrbits A U f) ∧
    (form f (L A f) = form f (LU A U f) ↔ OutsideConstant A U f) ∧
    (form f (LU A U f) = form f (B A U f) ↔ OnCubes A U f) ∧
    (form f (B A U f) = form f (K A U f) ↔ OnOrbits A U f) := by
  obtain ⟨le₁, eq₁, ker₁⟩ := omitted A U f
  obtain ⟨le₂, eq₂, ker₂⟩ := cubes A U f
  obtain ⟨le₃, eq₃, ker₃⟩ := orbits A U f hk
  exact ⟨le₁,le₂,le₃,ker₁,ker₂,ker₃,eq₁,eq₂,eq₃⟩

#print axioms KempeComparison.lemma_2_1
end KempeComparison
