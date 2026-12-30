module

public import CodeCompletion.GraphCycleCosts
public import CodeCompletion.LiftConcreteVisibility

/-! # From the cycle series to marker visibility

The coefficient of a single terminal marker after Q and the series of
turns is exactly its visibility indicator. This also handles the empty
marker at the origin and markers with a delay beyond the natural range.
-/

@[expose] public noncomputable section
namespace CodeCompletion.Lift.Cycle.Numbering

open ThreeWordCodes ThreeWordCodes.WordSeries
open scoped ThreeWordCodes.WordSeries Classical

variable {I S : Type*} {l : Layout I S} (B : Numbering l) (o : Orders I S)

abbrev markerWeight (u w : Vertex I S) (d k : ℕ) :=
  (B.W o ⋆ poly {B.arc w .origin k}) (B.arc u .origin d)

end CodeCompletion.Lift.Cycle.Numbering

namespace CodeCompletion.GraphCode

open Reading Grid.Replicate Grid.Replicate.Blocks Lift.Central
open Lift.Cycle (Orders Numbering Visible)
open scoped Classical

variable {I H M : Type} {A : Grid.Axis I H} {v : View} {n : ℕ}

def timing (A : Grid.Axis I H) (o : Orders I (H ⊕ I))
    (cost : Node I H → Node I H → ℕ) (target : M → Node I H) (delay : M → ℕ) :
    Timing (Node I H) M where
  allowed u m := reaches A u (target m)
  cost u m := cost u (target m)
  period m := o.order (target m)
  delay := delay
  own m := ⟨_,reaches_self A (target m)⟩

namespace Represents

variable (R : Represents A v)

/-- Exact equality of the coefficient of a terminal marker in the cycle
series with the corresponding entry of the visibility matrix. -/
theorem marker_eq {o : Orders I (H ⊕ I)} {k : I → H → ℕ}
    (h : Delays A o k) (s : Zone) (cost : Node I H → Node I H → ℕ)
    (hc : ∀ {u w : Node I H} {j : ℕ}, Lift.Cycle.Numbering.right o u w j →
      j + (R.route s).extra u w .origin = cost u w)
    (target : M → Node I H) (delay : M → ℕ) (u : Node I H) (d : ℕ) (m : M) :
    (R.numbering s).markerWeight o u (target m) d (delay m) =
      (timing A o cost target delay).live (u,d) m := by
  let B := R.numbering s
  refine (B.atom_coefficient o u (target m) (delay m) d).trans ?_
  have eq : Lift.Cycle.Numbering.allowed o u (target m) ↔ reaches A u (target m) := by
    simp [Lift.Cycle.Numbering.allowed,h.right_iff]
  unfold Timing.live
  simp only [timing,eq]
  by_cases hm : reaches A u (target m)
  · obtain ⟨j,hj⟩ := eq.mpr hm
    rw [Lift.Cycle.Numbering.charge,Lift.Cycle.Numbering.right_fee o hj,hc hj]
    congr 1
  · simp [hm]

theorem inner_marker (b : Bool) (hn : 2 ≤ n) (hr : RigidFirst A)
    (target : M → Node I H) (delay : M → ℕ) (u : Node I H) (d : ℕ) (m : M) :
    (R.numbering (zone b)).markerWeight (innerOrders A hn hr) u (target m) d (delay m) =
      (timing A (innerOrders A hn hr) (innerCost b A n) target delay).live (u,d) m :=
  R.marker_eq (inner_delays hn hr) (zone b) _ (R.inner_cost b hn hr) target delay u d m

theorem outer_marker (target : M → Node I (Graph.Copy A)) (delay : M → ℕ)
    (u : Node I (Graph.Copy A)) (d : ℕ) (m : M) :
    (R.outer.numbering .outer).markerWeight (outerOrders A) u (target m) d (delay m) =
      (timing (outerAxis A) (outerOrders A) outerCost target delay).live (u,d) m :=
  R.outer.marker_eq (outer_delays A) .outer _ R.outer_cost target delay u d m

/-- On the outer cycle the only unavailable contacts are precisely the
three types of backward step at delay zero. -/
theorem outer_visible (u w : Node I (Graph.Copy A)) (d : ℕ) :
    (R.outer.numbering .outer).markerWeight (outerOrders A) u w d 0 =
      if reaches (outerAxis A) u w ∧ outerCost u w ≤ d then 1 else 0 := by
  refine (R.outer_marker id (fun _ => 0) u d w).trans ?_
  simp [Timing.live,timing,outer_one,Visible.criterion,Nat.ModEq,Nat.mod_one]

end Represents
end CodeCompletion.GraphCode
