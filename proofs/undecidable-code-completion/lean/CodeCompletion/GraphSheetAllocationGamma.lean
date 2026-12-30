module

public import CodeCompletion.GraphSheetAllocationPrivate
public import CodeCompletion.GraphSupportContinuation

/-! # Early private supply on the right transfer

When the right-hand correction uses an ordinary copy at the gap e+1,
the inner wheel has stopped strictly before the prescribed continuation.
The reversed transfer thus contributes a unit to the early supply.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Sheet

open Lift Lift.Cycle.Numbering Reading.Graph Finset Grid.Replicate Grid.Replicate.Blocks
open scoped Classical

variable {J G : Type} {B : Grid.Axis J G} {n : ℕ} {w : View}
    (R : Represents B w) (hn : 2 ≤ n) (hr : RigidFirst B)

local notation "RB" => R.numbering (zone false)
local notation "OB" => R.outer.numbering Zone.outer

theorem private_strict (e : ℕ) (g : Copy B) (h : e < Grid.offset g.val.2) :
    strict (GraphCode.Continuation.q R false (.delta (.inl g)))
      ((RB).arc .origin .origin (e+1)) = 1 := by
  let t : Node J G := .signal (.inl g.val.1)
  let a := Grid.offset g.val.2
  let u := (RB).arc .origin .origin (e+1)
  let z := (RB).arc .origin t (a-(e+1))
  have ne : z ≠ [] := by
    intro eq
    have := (arc_nil eq).1
    simp [t] at this
  have E : u ++ z = GraphCode.Continuation.q R false (.delta (.inl g)) := by
    change u ++ z = (RB).arc .origin t a
    dsimp only [u,z]
    rw [concatenate]
    have zero : (R.route (zone false)).extra .origin .origin t = 0 := by
      simp [Cycle.Layout.extra,Cycle.Layout.cross,R.route_zero]
    rw [zero,Nat.zero_add,Nat.add_sub_of_le (show e+1 ≤ a from h)]
  unfold strict
  apply ite_eq_left
  refine ⟨⟨z,E⟩,?_⟩
  rw [← E,List.length_append]
  exact Nat.lt_add_of_pos_right (List.length_pos_of_ne_nil ne)

variable [Fintype (Node J (Copy B))] [Fintype (Column (outerOrders B))]

theorem private_gamma (e : ℕ) (g : Copy B) (h : e < Grid.offset g.val.2) :
    (GraphCode.Continuation.table R false hn hr).correctP
      ((OB).arc (.delta (.inl g)) .origin 0) ((RB).arc .origin .origin (e+1)) = 1 := by
  let s : Column (outerOrders B) := ⟨.delta (.inl g),0,rfl,order_pos _ _⟩
  rw [Lift.Cycle.Numbering.Continuation.correctP,weighted,sum_eq_single_of_mem s (mem_univ _)]
  · rw [show poly {(OB).arc s.site .origin s.idx}
        ((OB).arc (.delta (.inl g)) .origin 0) = 1 from by simp [s,poly],Nat.one_mul]
    exact private_strict R e g h
  · intro t _ ne
    have neq : (OB).arc (.delta (.inl g)) .origin 0 ≠ (OB).arc t.site .origin t.idx := by
      intro eq
      exact ne ((Column.eq_iff.mpr (Prod.mk.inj ((OB).terminal_inj
        (a₁ := (s.site,s.idx)) (a₂ := (t.site,t.idx)) eq))).symm)
    simp [poly,neq]

end CodeCompletion.GraphCode.Sheet
