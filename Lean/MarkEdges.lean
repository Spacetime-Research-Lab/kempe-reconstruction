module

public import MarkClasses

@[expose] public section

/-! A non-root completion on two marked edges would force the
marked colour at both endpoints of an original edge. -/
open SimpleGraph KempePilot KempePair KempeModel
open scoped Classical
noncomputable section
namespace KempeMark
variable {V : Type*} {G : SimpleGraph V} {k : ℕ}
variable {p q r : G.Coloring (Fin k)} {u v : V} {d : Fin k}
variable {z : G.Coloring (Fin k)}

lemma force_colour (e : G.Adj u v) (hq : Mark d p q) (hr : Mark d p r)
    (hu : Index d p q u) (hv : Index d p r v) (hne : q ≠ r)
    (hx : Mark d q z) (hy : Mark d r z) (hz : z ≠ p) : z u = d := by
  by_contra hn
  by_cases hp : p u = d
  · have hpv : p v ≠ d := fun he => p.valid e (hp.trans he.symm)
    have hrv := (hr.touch hv.1).resolve_left hpv
    have hru : r u ≠ d := fun he => r.valid e (he.trans hrv.symm)
    have hqu : q u ≠ d := fun he => hu.1 (he.trans hp.symm)
    have same : r u = q u := (hy.keep hru hn).symm.trans (hx.keep hqu hn)
    exact hne ((unique_neighbor p u (q u) hu.1).unique ⟨hq.move,rfl⟩ ⟨hr.move,same⟩)
  · have hqu := (hq.touch hu.1).resolve_left hp
    have hru := other_fixed hq hr hne hp hqu
    have hzu := (hy.keep (hru.symm ▸ hp : r u ≠ d) hn).trans hru
    exact hz (return_root hq.move hx.move hu.1 hzu)

theorem only_root (e : G.Adj u v) (hq : Mark d p q) (hr : Mark d p r)
    (hu : Index d p q u) (hv : Index d p r v) (hne : q ≠ r)
    (hx : Mark d q z) (hy : Mark d r z) : z = p := by
  by_contra hz
  have hu' := force_colour e hq hr hu hv hne hx hy hz
  have hv' := force_colour e.symm hr hq hv hu hne.symm hy hx hz
  exact z.valid e (hu'.trans hv'.symm)

variable (A : (graph G k).ConnectedComponent) (p₀ : State G k A) (d₀ : Fin k)

theorem edge_of_original {C D : Classes A p₀ d₀}
    (e : G.Adj (label A p₀ d₀ C) (label A p₀ d₀ D)) : (F A p₀ d₀).Adj C D := by
  have hne : C ≠ D := fun he => e.ne (congrArg (label A p₀ d₀) he)
  obtain ⟨x,hx⟩ := representative A p₀ d₀ C
  obtain ⟨y,hy⟩ := representative A p₀ d₀ D
  have hxy : x.val.val ≠ y.val.val := by
    intro he
    have h : x = y := Subtype.ext (Subtype.ext he)
    exact hne (hx.symm.trans ((congrArg (cls A p₀ d₀) h).trans hy))
  refine ⟨hne,x,y,hx,hy,?_⟩
  intro t h₁ h₂
  exact Subtype.ext (only_root e x.property y.property (label_spec A p₀ d₀ C x hx)
    (label_spec A p₀ d₀ D y hy) hxy h₁ h₂)

theorem edge_to_original (hp : ∀ x, p₀.val x ≠ d₀) {C D : Classes A p₀ d₀}
    (e : (F A p₀ d₀).Adj C D) : G.Adj (label A p₀ d₀ C) (label A p₀ d₀ D) := by
  obtain ⟨hne,x,y,hx,hy,h⟩ := e
  have hn := (label_inj A p₀ d₀).ne hne
  obtain ⟨hu,hq⟩ := spare_single hp x.property (label_spec A p₀ d₀ C x hx)
  obtain ⟨hv,hr⟩ := spare_single hp y.property (label_spec A p₀ d₀ D y hy)
  by_contra hbad
  obtain ⟨s,hs,hsx,hsy⟩ := square hp hu hv hq hr hn hbad
  have mx : Mark d₀ x.val.val s := ⟨_,hsx⟩
  have my : Mark d₀ y.val.val s := ⟨_,hsy⟩
  let t : State G k A := ⟨s,A.mem_supp_of_adj_mem_supp x.val.property mx.move⟩
  exact hs (congrArg Subtype.val (h t mx my))

#print axioms KempeMark.force_colour
#print axioms KempeMark.only_root
#print axioms KempeMark.edge_of_original
#print axioms KempeMark.edge_to_original
end KempeMark
