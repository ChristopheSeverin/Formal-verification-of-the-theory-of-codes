module

public import CodeCompletion.GraphNetworkRealize
public import CodeCompletion.LiftMultipleLeft
public import CodeCompletion.LiftMultipleRight
public import CodeCompletion.LiftMultipleProbe

/-! # The finite path-factor construction on the compiled graph

For each orientation the inner exit is either a valid probe or the
central edge. In the latter case the opposite wing has one terminal arc
or a second transfer. Reversal accounts for this last case just once.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Network

open Reading Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes Continuation
open Lift.Cycle.Numbering (Column)
open scoped Classical

variable {I H J G : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {v w : View} {n : ℕ}

variable [Nonempty I] [Nonempty J] (D : Sheet A B n)
    (L : Represents A v) (R : Represents B w)
    (hn : 2 ≤ n) (hl : RigidFirst A) (hr : RigidFirst B)


variable [Fintype (Node J G)] [Fintype (Node I H)]
    [Fintype (Column (innerOrders B hn hr))]

variable [Fintype (Node I (Graph.Copy A))] [Fintype (Column (outerOrders A))]
    [Fintype (Node J (Graph.Copy B))] [Fintype (Column (outerOrders B))]

theorem complete :
    ∃ F : Lift.Factors (Alphabet A B), Tables D L R hn hl hr F.compose F.P F.Q := by
  let _ : Finite I := Finite.of_injective
    (Lift.Cycle.Vertex.m : I → Node I H) (fun _ _ h => by cases h; rfl)
  let _ : Finite J := Finite.of_injective
    (Lift.Cycle.Vertex.m : J → Node J G) (fun _ _ h => by cases h; rfl)
  let _ : Finite (Graph.Copy A ⊕ I) := Finite.of_injective
    (Lift.Cycle.Vertex.delta : Graph.Copy A ⊕ I → Node I (Graph.Copy A))
    (fun _ _ h => by cases h; rfl)
  let _ : Finite (Graph.Copy B ⊕ J) := Finite.of_injective
    (Lift.Cycle.Vertex.delta : Graph.Copy B ⊕ J → Node J (Graph.Copy B))
    (fun _ _ h => by cases h; rfl)
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite J
  let _ := Fintype.ofFinite (Graph.Copy A ⊕ I)
  let _ := Fintype.ofFinite (Graph.Copy B ⊕ J)
  have s := extras_separate D L R hn hl hr
  have r := coeff_read D L R hn hl hr
  apply realize D L R hn hl hr
  · rintro z ⟨u,k,t,a,y,h,rfl⟩
    cases h with
    | probe hD => exact probe_left D L R hn hl hr s r u k t hD
    | center a j => exact center_left D L R hn hl hr s r u k t a j
    | both a j m => exact center_both D L R hn hl hr s r u k t a j m
  · intro u k t a y h no
    cases h with
    | probe hD => exact probe_right D L R hn hl hr s r u k t hD
    | center a j => exact center_right D L R hn hl hr s r u k t a j
    | both a j m => exact (no (by simp)).elim

end CodeCompletion.GraphCode.Network
