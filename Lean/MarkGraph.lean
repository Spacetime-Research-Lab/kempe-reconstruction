module

public import KempePilot

@[expose] public section

/-! The reconstruction uses only a graph, a root and a binary edge mark.
The adjacency inside the neighbourhood is the original adjacency. -/
open SimpleGraph
open scoped Classical
noncomputable section
namespace KempeMark
variable {X Y : Type*}

abbrev Node (M : X → X → Prop) (p : X) := {q : X // M p q}

abbrev near (R : SimpleGraph X) (M : X → X → Prop) (p : X) :
    SimpleGraph (Node M p) := R.induce {q | M p q}

abbrev Class (R : SimpleGraph X) (M : X → X → Prop) (p : X) :=
  (near R M p).ConnectedComponent

def recover (R : SimpleGraph X) (M : X → X → Prop) (p : X) : SimpleGraph (Class R M p) where
  Adj C D := C ≠ D ∧ ∃ x y : Node M p,
    (near R M p).connectedComponentMk x = C ∧
    (near R M p).connectedComponentMk y = D ∧
    ∀ z, M x.val z → M y.val z → z = p
  symm := by
    constructor
    rintro C D ⟨hne,x,y,hx,hy,h⟩
    exact ⟨hne.symm,y,x,hy,hx,fun z hy' hx' => h z hx' hy'⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {R : SimpleGraph X} {T : SimpleGraph Y} {M : X → X → Prop} {N : Y → Y → Prop}
variable (f : R ≃g T) (hf : ∀ x y, M x y ↔ N (f x) (f y)) (p : X)

def nodeIso (f : R ≃g T) (hf : ∀ x y, M x y ↔ N (f x) (f y)) (p : X) : near R M p ≃g near T N (f p) where
  toEquiv := {
    toFun := fun q => ⟨f q.val,(hf p q.val).mp q.property⟩
    invFun := fun q => ⟨f.symm q.val,(hf p _).mpr (by rw [RelIso.apply_symm_apply]; exact q.property)⟩
    left_inv := fun _ => Subtype.ext (f.symm_apply_apply _)
    right_inv := fun _ => Subtype.ext (f.apply_symm_apply _) }
  map_rel_iff' := by
    intro x y
    exact f.map_adj_iff

def classEquiv {U : SimpleGraph X} {B : SimpleGraph Y} (e : U ≃g B) :
    U.ConnectedComponent ≃ B.ConnectedComponent where
  toFun := ConnectedComponent.map e.toHom
  invFun := ConnectedComponent.map e.symm.toHom
  left_inv := by
    intro C
    induction C using ConnectedComponent.ind with
    | h x =>
      change U.connectedComponentMk (e.symm (e x)) = _
      rw [RelIso.symm_apply_apply]
  right_inv := by
    intro C
    induction C using ConnectedComponent.ind with
    | h x =>
      change B.connectedComponentMk (e (e.symm x)) = _
      rw [RelIso.apply_symm_apply]

include hf in
theorem transport : Nonempty (recover R M p ≃g recover T N (f p)) := by
  let e := nodeIso f hf p
  let a := classEquiv e
  have mk (x : Node M p) :
      (near T N (f p)).connectedComponentMk (e x) = a ((near R M p).connectedComponentMk x) :=
    rfl
  have test (x y : Node M p) :
      (∀ z, N (e x).val z → N (e y).val z → z = f p) ↔
      (∀ z, M x.val z → M y.val z → z = p) := by
    constructor
    · intro h z hx hy
      exact f.injective (h (f z) ((hf _ _).mp hx) ((hf _ _).mp hy))
    · intro h z hx hy
      obtain ⟨w,rfl⟩ := f.surjective z
      exact congrArg f (h w ((hf _ _).mpr hx) ((hf _ _).mpr hy))
  refine ⟨{ toEquiv := a, map_rel_iff' := ?_ }⟩
  intro C D
  constructor
  · rintro ⟨hne,x,y,hx,hy,h⟩
    obtain ⟨u,rfl⟩ := e.surjective x
    obtain ⟨v,rfl⟩ := e.surjective y
    rw [mk] at hx hy
    exact ⟨fun h' => hne (congrArg a h'),u,v,a.injective hx,a.injective hy,(test u v).mp h⟩
  · rintro ⟨hne,x,y,hx,hy,h⟩
    exact ⟨a.injective.ne hne,e x,e y,(mk x).trans (congrArg a hx),
      (mk y).trans (congrArg a hy),(test x y).mpr h⟩

#print axioms KempeMark.transport
end KempeMark
