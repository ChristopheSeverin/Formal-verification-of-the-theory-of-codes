module

public import CodeCompletion.GraphContinuationLoss
public import CodeCompletion.LiftContinuation

/-! # The specified transfer as a concrete continuation

In the compiled graph a transfer starts with the shortest outer exit
and ends at the projection of that outer phase. The multiplicity is one
at its prescribed continuation and zero at every other inner word.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Continuation

open Reading Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes ThreeWordCodes.WordSeries
open Lift.Cycle (Numbering)
open Lift (poly)
open scoped ThreeWordCodes.WordSeries Classical

variable {I H : Type} {A : Grid.Axis I H} {v : View} {n : ℕ}
    (R : Represents A v) (d : Bool)

theorem q_base (u : Node I (Graph.Copy A)) : q R d (Numbering.base u) = q R d u := by
  rcases u with _|i|i|i|i|i|(a|i)|(a|i) <;> rfl

theorem q_nested (i : I) : (q R d (.m i)).length ≤ (q R d (.b i)).length := by
  change ((R.numbering (zone d)).arc .origin (.a i) 0).length ≤
    ((R.numbering (zone d)).arc .origin (.z i) 0).length
  simp [Numbering.length_arc,Numbering.dist,Lift.Cycle.Layout.cross,R.route_zero,
    (R.route (zone d)).az]

theorem after_run (u : Node I (Graph.Copy A)) :
    (R.numbering (zone d)).Runs .origin (after R d u) (dropCopy u) :=
  (R.numbering (zone d)).run_arc ..

variable [Fintype (Node I (Graph.Copy A))] (hn : 2 ≤ n) (hr : RigidFirst A)

/-- Instantiate the algebraic continuation by the actual two wheels. -/
def table : Numbering.Continuation (R.outer.numbering .outer) (R.numbering (zone d))
    (outerOrders A) (innerOrders A hn hr) where
  T w := poly {after R d w}
  q := q R d
  dest := endpoint
  rigid := outer_one
  run _ := (R.numbering (zone d)).run_arc ..
  constant := q_base R d
  nested := q_nested R d
  sum u y t hy := by
    have e : Numbering.allowed (outerOrders A) u = reaches (outerAxis A) u := by
      funext w
      exact propext (by simp [Numbering.allowed,outer_q_iff])
    rw [e]
    exact stable_eq R d hn hr u hy

theorem term_eq (w : Node I (Graph.Copy A)) :
    (table R d hn hr).term w = poly {after R d w} := by
  funext y
  by_cases run : ∃ t, (R.numbering (zone d)).Runs .origin y t
  · obtain ⟨_,h⟩ := run
    exact (table R d hn hr).term_eq w h
  · have ne : y ≠ after R d w := by
      rintro rfl
      exact run ⟨_,after_run R d w⟩
    simp [Numbering.Continuation.term,run,poly,ne]

theorem target_eq (x : Word (Node I (Graph.Copy A))) (y : Word (Node I H)) :
    0 < (table R d hn hr).target x y ↔
      ∃ w, (R.outer.numbering .outer).arc w .origin 0 = x ∧ after R d w = y := by
  rw [Numbering.Continuation.target,Numbering.weighted_iff]
  simp only [term_eq,id_eq]
  constructor
  · rintro ⟨w,h,e⟩
    refine ⟨w,e,?_⟩
    by_contra he
    simp [poly,Ne.symm he] at h
  · rintro ⟨w,rfl,rfl⟩
    exact ⟨w,by simp [poly],rfl⟩

theorem table_stable (u : Node I (Graph.Copy A)) (y : Word (Node I H)) :
    (table R d hn hr).stable u y = stable R d u y := by
  have e : Numbering.allowed (outerOrders A) u = reaches (outerAxis A) u := by
    funext w
    exact propext (by simp [Numbering.allowed,outer_q_iff])
  simp only [Numbering.Continuation.stable,e,term_eq]
  rfl

theorem table_actual (u : Node I (Graph.Copy A)) (k : ℕ) (y : Word (Node I H)) :
    (table R d hn hr).actual (u,k) y = actual R d u k y := by
  rw [actual_eq]
  simp only [Numbering.Continuation.actual,term_eq]
  exact Finset.sum_congr rfl fun w _ => congrArg (· * poly {after R d w} y)
    ((R.outer.numbering .outer).atom_live (outerOrders A) id (fun _ => 0) u k w).symm

/-- The right correction is exactly the missing outer contact. -/
theorem table_loss (u : Node I (Graph.Copy A)) (k : ℕ) (y : Word (Node I H)) :
    (table R d hn hr).correctQ ((R.outer.numbering .outer).arc u .origin k) y =
      loss R d u k y := by
  rw [Numbering.Continuation.correctQ,Numbering.extend_terminal,table_stable,table_actual,
    correction_eq]

end CodeCompletion.GraphCode.Continuation
