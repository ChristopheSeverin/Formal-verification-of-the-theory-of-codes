module

public import CodeCompletion.GraphSupportConnector
public import CodeCompletion.LiftContinuationFinite

/-! # Transfer coefficients for arbitrary paths at the gate

The outer prefix may be any run ending at the outer origin. The inner
suffix may be any run starting at the inner origin. Neither run needs
to be shortest, and either may be empty.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode

open Lift Lift.Cycle ThreeWordCodes ThreeWordCodes.WordSeries
open Lift.Cycle.Numbering (Column)
open scoped ThreeWordCodes.WordSeries

variable {E I S J T : Type*} {l : Layout I S} {r : Layout J T}
  {o : Orders I S} {p : Orders J T}
  {L : Numbering l} {R : Numbering r}
  [Fintype (Vertex I S)] [Fintype (Column o)]
  {C : E → E → Prop} {P Q : Set (Word E)}

/-- The two factor tables on paths crossing the transfer edge.
The maps need not be injective outside the chosen path families. -/
structure TransferAgreement (D : Numbering.Continuation L R o p)
    (f : Vertex I S → E) (g : Vertex J T → E) (a : E)
    (C : E → E → Prop) (P Q : Set (Word E)) : Prop where
  before : ∀ t, L.next t = .origin → C (f t) a
  afterEdge : C a (g .origin)
  lossP : ∀ u v x y, L.Runs u x .origin → R.Runs .origin y v →
    (x.map f ++ a :: y.map g ∈ P ↔ 0 < D.correctP x y)
  lossQ : ∀ u v x y, L.Runs u x .origin → R.Runs .origin y v →
    (x.map f ++ a :: y.map g ∈ Q ↔ 0 < D.correctQ x y)

namespace TransferAgreement

variable {D : Numbering.Continuation L R o p} {f : Vertex I S → E} {g : Vertex J T → E}
  {a : E} (h : TransferAgreement D f g a C P Q)
  (outer : CycleAgreement L o f C P Q) (inner : CycleAgreement R p g C P Q)
  {u : Vertex I S} {v : Vertex J T} {x : Word (Vertex I S)} {y : Word (Vertex J T)}

private theorem indicator {X : Set (Word E)} {w : Word E} {c : ℕ}
    (he : w ∈ X ↔ 0 < c) (bound : c ≤ 1) : poly X w = c := by
  by_cases hw : w ∈ X
  · have := he.mp hw
    simp [poly,hw,show c = 1 by omega]
  · have := mt he.mpr hw
    simp [poly,hw,show c = 0 by omega]

include h outer inner

theorem chain (hx : L.Runs u x .origin) (hy : R.Runs .origin y v) :
    (x.map f ++ a :: y.map g).IsChain C := by
  obtain ⟨d,rfl⟩ := hx.as_arc
  have pre := outer.to_connector h.before u d
  have post := inner.chain hy.chain
  cases hy with
  | nil => exact pre
  | cons _ => exact List.isChain_append_cons_cons.mpr ⟨pre,h.afterEdge,post⟩

/-- All cuts of the actual word, with the coefficient from the
continuation table on the left of the equality. -/
theorem coefficient (hx : L.Runs u x .origin) (hy : R.Runs .origin y v) :
    D.target x y + (poly P ⋆ poly Q) (x.map f ++ a :: y.map g) =
      ((poly P ⋆ letters) ⋆ poly Q) (x.map f ++ a :: y.map g) := by
  refine connector_coefficient (left := L.P o) (right := R.Q p)
    (lossQ := fun i => D.correctQ i y) (lossP := D.correctP x)
    (fun i hi => outer.left_poly _ (hx.chain.prefix hi))
    (fun j hj => inner.right_poly _ (hy.chain.suffix hj)) ?_ ?_ (D.extract hx hy)
  · rintro i ⟨z,rfl⟩
    obtain ⟨w,_,run⟩ := hx.split
    apply indicator (h.lossQ w v i y run hy)
    have := D.binary i y
    omega
  · intro j hj
    obtain ⟨w,run⟩ := hy.of_prefix hj
    apply indicator (h.lossP u w x j hx run)
    have := D.binary x j
    omega

theorem good (hx : L.Runs u x .origin) (hy : R.Runs .origin y v) :
    Good (poly P) (poly Q) (x.map f ++ a :: y.map g) :=
  (Nat.le_add_left _ _).trans_eq (h.coefficient outer inner hx hy)

theorem support (hx : L.Runs u x .origin) (hy : R.Runs .origin y v) :
    x.map f ++ a :: y.map g ∈ positivePaths C P Q ↔ 0 < D.target x y := by
  unfold positivePaths
  simp only [Set.mem_ofPred_eq,h.chain outer inner hx hy,true_and]
  have := h.coefficient outer inner hx hy
  omega

theorem support_iff (hx : L.Runs u x .origin) (hy : R.Runs .origin y v) :
    x.map f ++ a :: y.map g ∈ positivePaths C P Q ↔
      0 < D.T u y ∧ L.arc u .origin 0 = x := by
  rw [h.support outer inner hx hy,D.target_iff]
  constructor
  · rintro ⟨w,hit,rfl⟩
    obtain rfl := hx.same_start (L.run_arc w .origin 0)
    exact ⟨(D.term_eq _ hy) ▸ hit,rfl⟩
  · rintro ⟨hit,rfl⟩
    exact ⟨u,by rw [D.term_eq _ hy]; exact hit,rfl⟩

end TransferAgreement
end CodeCompletion.GraphCode
