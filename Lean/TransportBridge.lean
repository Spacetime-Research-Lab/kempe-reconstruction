module

public import TransportKernels

@[expose] public section

/-!
The antipode reverses a cube edge difference. On the cell span this forces
a one-coordinate potential. Three permutations then certify integrality.
-/
open Equiv Finset KempePilot KempeModel KempeComparison
open scoped Classical
noncomputable section
namespace KempeTransport
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
variable (A : (graph G k).ConnectedComponent) (U : Region G)
variable (h : State G k A → ℝ)
variable {a b : Fin k} {S : Set V} {p q : State G k A}

lemma opposite_ordered (hc : OnCubes A U h) (hab : a < b) (S : Set V)
    (p : State G k A) :
    h (palette A U (swap a b) p) - h (palette A U (swap a b) (dir A U a b S p)) =
      -(h p - h (dir A U a b S p)) := by
  have ha := (affine_blocks A U a b h).mpr
    (hc (a,b) (mem_filter.mpr ⟨mem_univ _,hab⟩))
  let t := (univ : Finset (Set V)).erase S
  have hs : S ∉ t := notMem_erase _ _
  have ht : insert S t = univ := insert_erase (mem_univ _)
  have he : flips A U a b univ (dir A U a b S p) = flips A U a b t p := by
    have hm := KempeCube.commute_total (dir A U a b) (flips A U a b)
      (dir_comm A U a b) (flips_empty A U a b) (flips_insert A U a b) S t p
    rw [← ht, flips_insert A U a b S t hs, ← hm, dir_inv]
  rw [← flips_all, he]
  have hi := ha (insert S t) (subset_univ _) p
  rw [sum_insert hs, ht] at hi
  rw [ha t (subset_univ _) p]
  linarith only [hi]

lemma opposite (hc : OnCubes A U h) (hab : a ≠ b) (hs : Active A U a b S p)
    (hq : ∀ v, q.val v = KempePilot.flip p.val a b S v) :
    h (palette A U (swap a b) p) - h (palette A U (swap a b) q) = -(h p - h q) := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have eq : dir A U a b S p = q :=
      Subtype.ext (DFunLike.ext _ _ fun v => (dir_apply A U a b S p hs v).trans (hq v).symm)
    rw [← eq]
    exact opposite_ordered A U h hc hlt S p
  · have pair : pairSet p.val b a = pairSet p.val a b := by ext; simp [pairSet, or_comm]
    have hs' : Active A U b a S p := ⟨pair.symm ▸ hs.1, hs.2⟩
    have eq : dir A U b a S p = q := by
      refine Subtype.ext (DFunLike.ext _ _ fun v => ?_)
      rw [dir_apply A U b a S p hs', hq]
      simp [KempePilot.flip,swap_comm b a]
    rw [← eq,swap_comm a b]
    exact opposite_ordered A U h hc hgt S p

lemma transport_coeff (D : Perm (Fin k) → ℝ) (a b : Fin k)
    (hl : KempeSlice.InCells D) (ho : ∀ g, D (g * swap a b) = -D g) :
    ∃ t : Fin k → ℝ, ∀ g, D g = t (g a) - t (g b) := by
  obtain ⟨u, hu⟩ := hl
  refine ⟨fun j => (u a j - u b j) / 2, fun g => ?_⟩
  have he := KempeSlice.transposition_diff u g a b
  rw [← hu g, ← hu (g * swap a b), ho] at he
  linarith only [he]

lemma integral (hk : 3 ≤ k) (hab : a ≠ b) (r : ℝ) (t : Fin k → ℝ)
    (hh : ∀ g : Perm (Fin k), ∃ z : ℤ, r + t (g a) - t (g b) = (z : ℝ)) :
    ∃ z : ℤ, r = (z : ℝ) := by
  have third : ∃ c : Fin k, a ≠ c ∧ b ≠ c := by
    by_contra! hc
    have sub : (univ : Finset (Fin k)) ⊆ {a,b} := by
      intro i _
      by_cases ha : a = i
      · exact mem_insert.mpr (Or.inl ha.symm)
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (hc i ha).symm))
    have bound : k ≤ 2 := by simpa [hab] using card_le_card sub
    omega
  obtain ⟨c,hac,hbc⟩ := third
  obtain ⟨x,hx⟩ := hh (swap b c)
  obtain ⟨y,hy⟩ := hh (swap a c)
  obtain ⟨z,hz⟩ := hh 1
  rw [swap_apply_of_ne_of_ne hab hac, swap_apply_left] at hx
  rw [swap_apply_left, swap_apply_of_ne_of_ne hab.symm hbc] at hy
  simp only [Perm.one_apply] at hz
  refine ⟨x + y - z, ?_⟩
  rw [Int.cast_sub, Int.cast_add]
  linarith only [hx,hy,hz]

variable (f : State G k A → ℝ)

theorem bridge (hc : OnCubes A U (residual A U f)) (hl : OnOrbits A U (residual A U f))
    (hab : a ≠ b) (hs : Active A U a b S p)
    (hq : ∀ v, q.val v = KempePilot.flip p.val a b S v) :
    ∃ t : Fin k → ℝ, ∀ g : Perm (Fin k),
      f (palette A U g p) - f (palette A U g q) =
        P A U f p - P A U f q + t (g a) - t (g b) := by
  let F := fun g => residual A U f (palette A U g p)
  let H := fun g => residual A U f (palette A U g q)
  have hf : KempeSlice.InCells F := hl p
  have hh : KempeSlice.InCells H := hl q
  have hD : KempeSlice.InCells (F - H) := by
    simpa only [neg_one_smul, ← sub_eq_add_neg] using KempeSlice.combine hf hh (-1)
  have ho (g : Perm (Fin k)) : (F - H) (g * swap a b) = -(F - H) g := by
    have hconj : g * swap a b = swap (g a) (g b) * g :=
      Equiv.ext fun i => g.injective.map_swap a b i
    simp only [F, H, Pi.sub_apply, hconj, map_mul, Perm.mul_apply]
    exact opposite A U _ hc (g.injective.ne hab) (active_map A U g hs) (map_flip A U g hs.2 hq)
  obtain ⟨t,ht⟩ := transport_coeff _ a b hD ho
  refine ⟨t,fun g => ?_⟩
  have he := ht g
  simp only [Pi.sub_apply, F, H, residual, mean_fixed] at he
  linarith only [he]

#print axioms KempeTransport.opposite
#print axioms KempeTransport.bridge
#print axioms KempeTransport.integral
end KempeTransport
