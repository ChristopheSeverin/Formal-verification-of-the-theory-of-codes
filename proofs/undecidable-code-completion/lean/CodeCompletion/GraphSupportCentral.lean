module

public import CodeCompletion.GraphSupportConnector
public import CodeCompletion.LiftConcreteVisibilityBridge

/-! # The central coefficient on the graph alphabet

The two cycle alphabets map into a common alphabet. The right cycle is
read in reverse. Only pairs of terminal arcs are used to compare the
ambient factors with the two correction tables.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode

open Lift Lift.Cycle ThreeWordCodes ThreeWordCodes.WordSeries
open Lift.Cycle.Numbering (Link Column)
open scoped ThreeWordCodes.WordSeries

variable {E I S J T M N : Type*} {l : Layout I S} {r : Layout J T}
  {o : Orders I S} {p : Orders J T}
  {R : E → E → Prop} {P Q : Set (Word E)}

theorem CycleAgreement.reversed_poly {B : Numbering r} {g : Vertex J T → E}
    (h : CycleAgreement B p g (revRel R) (mirror Q) (mirror P))
    (y : Word (Vertex J T)) (hy : y.reverse.IsChain B.follows) :
    poly Q (y.map g) = backwards (B.P p) y := by
  have eq := h.left_poly y.reverse hy
  rw [List.map_reverse] at eq
  have e : poly (mirror Q) (y.map g).reverse = poly Q (y.map g) := by
    by_cases hmem : y.map g ∈ Q <;> simp [poly,mirror,hmem]
  exact e.symm.trans eq

variable [Fintype M] [Fintype N] [Fintype (Column p)]

/-- Interpret the connector and its two finite correction languages
on all terminal pairs. -/
structure LinkAgreement (D : Link l r o p M N)
    (f : Vertex I S → E) (g : Vertex J T → E) (a : E)
    (R : E → E → Prop) (P Q : Set (Word E)) : Prop where
  left : CycleAgreement D.L o f R P Q
  right : CycleAgreement D.R p g (revRel R) (mirror Q) (mirror P)
  before : ∀ t, D.L.next t = .origin → R (f t) a
  afterEdge : ∀ t, D.R.next t = .origin → R a (g t)
  lossP : ∀ u v d e,
    let x := D.L.arc u .origin d
    let y := (D.R.arc v .origin e).reverse
    x.map f ++ a :: y.map g ∈ P ↔ 0 < D.correctP x y
  lossQ : ∀ u v d e,
    let x := D.L.arc u .origin d
    let y := (D.R.arc v .origin e).reverse
    x.map f ++ a :: y.map g ∈ Q ↔ 0 < D.correctQ x y

namespace LinkAgreement

variable {D : Link l r o p M N} {f : Vertex I S → E} {g : Vertex J T → E} {a : E}
  (h : LinkAgreement D f g a R P Q) (bal : D.Balanced)

private theorem indicator {X : Set (Word E)} {w : Word E} {c : ℕ}
    (he : w ∈ X ↔ 0 < c) (bound : c ≤ 1) : poly X w = c := by
  by_cases hw : w ∈ X
  · have := he.mp hw
    simp [poly,hw,show c = 1 by omega]
  · have := mt he.mpr hw
    simp [poly,hw,show c = 0 by omega]

include h

theorem chain (u : Vertex I S) (v : Vertex J T) (d e : ℕ) :
    ((D.L.arc u .origin d).map f ++ a :: (D.R.arc v .origin e).reverse.map g).IsChain R := by
  rw [List.map_reverse]
  exact connector_chain (h.left.to_connector h.before u d)
    (h.right.to_connector h.afterEdge v e)

include bal

theorem coefficient (u : Vertex I S) (v : Vertex J T) (d e : ℕ) :
    let x := D.L.arc u .origin d
    let y := (D.R.arc v .origin e).reverse
    let w := x.map f ++ a :: y.map g
    D.target x y + (poly P ⋆ poly Q) w = ((poly P ⋆ letters) ⋆ poly Q) w := by
  dsimp only
  refine connector_coefficient
    (left := D.L.P o) (right := backwards (D.R.P p))
    (lossQ := fun i => D.correctQ i (D.R.arc v .origin e).reverse)
    (lossP := D.correctP (D.L.arc u .origin d))
    (fun i hi => h.left.left_poly _ ((D.L.run_arc u .origin d).chain.prefix hi))
    ?_ ?_ ?_ (D.extract bal u v d e)
  · intro j hj
    exact h.right.reversed_poly j ((D.R.run_arc v .origin e).chain.prefix
      (by simpa using hj.reverse))
  · intro i hi
    obtain ⟨w,k,rfl⟩ := D.L.suffix_terminal u d hi
    apply indicator (h.lossQ w v k e)
    have := D.binary bal (D.L.arc w .origin k) (D.R.arc v .origin e).reverse
    omega
  · intro j hj
    obtain ⟨w,k,eq⟩ := D.R.suffix_terminal v e (x := j.reverse)
      (by simpa using hj.reverse)
    rw [← List.reverse_reverse j,eq]
    apply indicator (h.lossP u w d k)
    have := D.binary bal (D.L.arc u .origin d) (D.R.arc w .origin k).reverse
    omega

theorem good (u : Vertex I S) (v : Vertex J T) (d e : ℕ) :
    Good (poly P) (poly Q)
      ((D.L.arc u .origin d).map f ++ a :: (D.R.arc v .origin e).reverse.map g) :=
  (Nat.le_add_left _ _).trans_eq (h.coefficient bal u v d e)

theorem support (u : Vertex I S) (v : Vertex J T) (d e : ℕ) :
    let x := D.L.arc u .origin d
    let y := (D.R.arc v .origin e).reverse
    x.map f ++ a :: y.map g ∈ positivePaths R P Q ↔
      ∃ i j, 0 < D.tx i j ∧ D.leftMarker i = x ∧ (D.rightMarker j).reverse = y := by
  dsimp only
  rw [← D.target_iff]
  unfold positivePaths
  simp only [Set.mem_ofPred_eq,h.chain u v d e,true_and]
  have coeff := h.coefficient bal u v d e
  dsimp only at coeff
  omega

theorem prescribed (i : M) (j : N) (hit : 0 < D.tx i j) :
    (D.leftMarker i).map f ++ a :: (D.rightMarker j).reverse.map g ∈
      positivePaths R P Q :=
  (h.support bal (D.leftSite i) (D.rightSite j) (D.leftDelay i) (D.rightDelay j)).mpr
    ⟨i,j,hit,rfl,rfl⟩

end LinkAgreement
end CodeCompletion.GraphCode
