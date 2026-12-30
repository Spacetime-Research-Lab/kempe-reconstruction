module

public import KempeComparison

@[expose] public section

/-!
Surface statement for Hexagon 2612.11655v1, Lemma 2.1.
The three inequalities use the counting inner product and unordered colour
pairs. The statement spells out the set of neighbours, the support condition,
the three kernel predicates, and the action of both types of permutations.
The proof connects these definitions to the checked implementation.
-/
open Equiv Finset KempePilot KempeModel
open scoped Classical
noncomputable section
namespace Hexagon

/-- Use the same classical decision procedure for every predicate. -/
def select {X : Type*} [Fintype X] (r : X → Prop) : Finset X :=
  univ.filter r

theorem lemma_2_1 {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k)
    (A : (graph G k).ConnectedComponent) (U : Region G)
    (h : A.supp → ℝ) :
    let D := (univ : Finset (Fin k × Fin k)).filter (fun i => i.1 < i.2)
    let inside := fun p q : A.supp => Move p.val q.val ∧ ∀ v, v ∉ U.carrier → p.val v = q.val v
    let L := fun p : A.supp =>
      ∑ q ∈ select (fun q : A.supp => Move p.val q.val), (h p - h q)
    let LU := fun p : A.supp => ∑ q ∈ select (inside p), (h p - h q)
    let B := fun p : A.supp =>
      ∑ i ∈ D, (h p - h (palette A U (swap i.1 i.2) p))
    let P := fun p : A.supp =>
      (∑ g : Perm (Fin k), h (palette A U g p)) / (Fintype.card (Perm (Fin k)) : ℝ)
    let K := fun p : A.supp => (k : ℝ) * (h p - P p)
    let Q := fun w : A.supp → ℝ => ∑ p, h p * w p
    let omitted := ∀ p q : A.supp, Move p.val q.val → ¬ inside p q → h p = h q
    let affine := ∀ i ∈ D, ∀ p : A.supp,
      let J := select (fun S : Set V =>
        Block G (pairSet p.val i.1 i.2) S ∧ S ⊆ U.carrier)
      ∃ c : ℝ, ∃ w : Set V → ℝ, ∀ t ⊆ J,
        h (flips A U i.1 i.2 t p) = c + ∑ S ∈ J, (if S ∈ t then -w S else w S)
    let linear := ∀ p : A.supp, ∃ u : Fin k → Fin k → ℝ,
      ∀ g : Perm (Fin k), h (palette A U g p) = ∑ s, u s (g s)
    (∀ g p v, (palette A U g p).val v = if v ∈ U.carrier then g (p.val v) else p.val v) ∧
    (∀ a b t p v, (flips A U a b t p).val v =
      if ∃ S ∈ t, (Block G (pairSet p.val a b) S ∧ S ⊆ U.carrier) ∧ v ∈ S
      then swap a b (p.val v) else p.val v) ∧
    Q LU ≤ Q L ∧ Q B ≤ Q LU ∧ Q K ≤ Q B ∧
    ((∀ p, L p = LU p) ↔ omitted) ∧
    ((∀ p, LU p = B p) ↔ affine) ∧
    ((∀ p, B p = K p) ↔ linear) ∧
    (Q L = Q LU ↔ omitted) ∧ (Q LU = Q B ↔ affine) ∧ (Q B = Q K ↔ linear) := by
  have hb : KempeComparison.B A U h = fun p =>
      ∑ i ∈ KempeComparison.pairs k, (h p - h (palette A U (swap i.1 i.2) p)) := by
    funext p
    rw [KempeComparison.B_pairs]
    simp only [flips_all]
  have checked := KempeComparison.lemma_2_1 A U h hk
  rw [hb] at checked
  refine ⟨palette_apply A U, ?_, checked⟩
  intro a b t p v
  exact (act_apply A U a b t p v).trans (by
    simp only [KempePilot.flip, marked, Active, Set.mem_ofPred_eq]
    congr 1)

#print axioms Hexagon.lemma_2_1
end Hexagon
