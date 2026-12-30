module

public import FinishCertificate
public import MixedStatement
public import MixedSpec

@[expose] public section

/-! Check the whole criterion against the external exchange relation. -/
open SimpleGraph KempePilot HexagonSpec
noncomputable section
namespace Hexagon
universe u v

theorem same_swaps_iff {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) :
    SameSwaps G H k ↔ Nonempty (graph G k ≃g graph H k) := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨{ toEquiv := f, map_rel_iff' := ?_ }⟩
    intro p q
    exact (exchange_iff (f p) (f q)).trans ((hf p q).symm.trans (exchange_iff p q).symm)
  · rintro ⟨e⟩
    refine ⟨e.toEquiv,fun p q => ?_⟩
    exact (exchange_iff p q).symm.trans (e.map_adj_iff.symm.trans (exchange_iff (e p) (e q)))

theorem certificate_7_1 : HexagonSpec.MixedStatement.{u,v} := by
  intro V _ _ G k hk hg
  simp only [same_swaps_iff]
  refine ⟨theorem_7_1 G k hk hg,fun n => theorem_7_1_orders G k n hk hg,?_⟩
  intro W _ _ H hh e
  obtain ⟨hc,hb,hlt⟩ := theorem_7_1_bound G H k hk hg hh e
  exact ⟨hc,Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hb),hlt⟩

#print axioms Hexagon.same_swaps_iff
#print axioms Hexagon.certificate_7_1
end Hexagon
