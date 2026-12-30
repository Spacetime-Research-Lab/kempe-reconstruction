module

public import TransportStatement

@[expose] public section

/-!
Fix a colouring on a closed region and project a Kempe walk to its
complement. A move inside the region disappears. A move outside is
still legal with exactly the original two-colour block.
-/
open SimpleGraph Equiv KempePilot KempeModel KempeComparison KempeTransport
open scoped Classical
noncomputable section
namespace KempeDichotomy
variable {V : Type*} {G : SimpleGraph V} {k : ℕ}
variable (A : (graph G k).ConnectedComponent) (U : Region G)

def Patch (base src dst : G.Coloring (Fin k)) : Prop :=
  ∀ x, dst x = if x ∈ U.carrier then base x else src x

def DependsOnly (f : State G k A → ℝ) : Prop :=
  ∀ p q : State G k A, (∀ x ∈ U.carrier, p.val x = q.val x) → f p = f q

variable (h : State G k A → ℝ) (ho : OutsideConstant A U h)

include ho in
lemma patch_step (base : G.Coloring (Fin k)) {p q : G.Coloring (Fin k)}
    (e : Move p q) (r : State G k A) (hr : Patch U base p r.val) :
    ∃ r' : State G k A, Patch U base q r'.val ∧ h r' = h r := by
  obtain ⟨a,b,hab,S,hs,hq⟩ := e
  obtain ⟨x,hx⟩ := hs.inhabited
  by_cases hu : x ∈ U.carrier
  · have hsub := U.contains hs hx hu
    refine ⟨r, ?_, rfl⟩
    intro v
    by_cases hv : v ∈ U.carrier
    · simp [hr v,hv]
    · have hn : v ∉ S := fun h => hv (hsub h)
      simp [hr v,hv,hq v,KempePilot.flip,hn]
  · have hsub : S ⊆ (outside U).carrier := (outside U).contains hs hx hu
    have ha : Active A (outside U) a b S r := by
      refine ⟨block_transfer (outside U) hs hsub ?_,hsub⟩
      intro v hv
      have hn : v ∉ U.carrier := hv
      simp [pairSet,hr v,hn]
    let r' := dir A (outside U) a b S r
    have he (v : V) : r'.val v = KempePilot.flip r.val a b S v :=
      dir_apply A (outside U) a b S r ha v
    refine ⟨r',?_,?_⟩
    · intro v
      by_cases hv : v ∈ U.carrier
      · have hn : v ∉ S := fun h => (show v ∉ U.carrier from hsub h) hv
        simp [he v,KempePilot.flip,hn,hr v,hv]
      · simp [he v,hq v,KempePilot.flip,hr v,hv]
    · have hadj : Edge A r r' := ⟨a,b,hab,S,ha.1,he⟩
      have hn : ¬ Inside A U r r' := by
        intro hin
        have bad := (hin.2 x hu).trans (he x)
        rcases ha.1.subset hx with hx'|hx' <;>
          simp [KempePilot.flip,hx,hx',hab,hab.symm] at bad
      exact (ho r r' hadj hn).symm

include ho in
lemma patch_walk (base : G.Coloring (Fin k)) {p q : G.Coloring (Fin k)}
    (w : (graph G k).Walk p q) (r : State G k A) (hr : Patch U base p r.val) :
    ∃ r' : State G k A, Patch U base q r'.val ∧ h r' = h r := by
  induction w generalizing r with
  | nil => exact ⟨r, hr, rfl⟩
  | cons e _ ih =>
    obtain ⟨s,hs,he⟩ := patch_step A U h ho base e r hr
    obtain ⟨s',hs',he'⟩ := ih s hs
    exact ⟨s',hs',he'.trans he⟩

include ho in
/-- Constancy outside a region implies dependence on its restriction.
This does not assume a product decomposition of the state graph. -/
theorem depends_of_outside : DependsOnly A U h := by
  intro p q hagree
  have hh : Patch U p.val p.val p.val := fun x => by simp
  obtain ⟨s,hs,he⟩ := patch_walk A U h ho p.val
    (A.reachable_of_mem_supp p.property q.property).some p hh
  have eq : s = q := by
    refine Subtype.ext (DFunLike.ext _ _ fun v => ?_)
    rw [hs v]
    by_cases hv : v ∈ U.carrier
    · rw [ite_eq_left hv, hagree v hv]
    · rw [ite_eq_right hv]
  exact he.symm.trans (congrArg h eq)

#print axioms KempeDichotomy.patch_step
#print axioms KempeDichotomy.depends_of_outside
end KempeDichotomy
