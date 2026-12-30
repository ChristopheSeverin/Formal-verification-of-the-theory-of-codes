module

public import CodeCompletion.LiftMultipleSuffix
public import CodeCompletion.GraphSupportContinuation
public import CodeCompletion.GraphSheetAllocationTails
public import CodeCompletion.GraphSheetAllocationPrivate
public import CodeCompletion.GraphSheetAllocationProbes

/-!
# Attachment hypotheses of the compiled graph

For positive gaps, linear allocation resolves every unsatisfied row.
The hypotheses below involve only coefficients on actual arcs, and are
verified for both inner probes and tails stopping at the central edge.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Attached

open Reading ThreeWordCodes ThreeWordCodes.WordSeries
open Lift.Cycle.Numbering (Column incident)
open Lift (poly)
open scoped ThreeWordCodes.WordSeries Classical

variable {E I H : Type} {A : Grid.Axis I H} {v : View} {n : ℕ}
    (L : Represents A v) (b : Bool) (hn : 2 ≤ n) (hl : RigidFirst A)

theorem outer : Lift.Cycle.Numbering.Outer (L.outer.route .outer) (outerOrders A) := by
  refine ⟨outer_one,?_⟩
  rintro i s ⟨k,hk⟩
  rw [Lift.Cycle.Numbering.charge,Lift.Cycle.Numbering.right_fee (outerOrders A) hk,
    L.outer_cost hk]
  rfl

theorem incidents (i : I) : incident (outerOrders A) i = hits (outerAxis A) i := by
  funext s
  apply propext
  simp [incident,Lift.Cycle.Numbering.allowed,outer_q_iff,reaches]

def lag (s : Graph.Copy A ⊕ I) := Continuation.delay b (A := A) (.signal s)

theorem routes [Fintype (Node I (Graph.Copy A))] :
    (Continuation.table L b hn hl).Routes id Continuation.forget (lag (A := A) b) where
  neutral := rfl
  ordinary _ := rfl
  twin _ := rfl
  rigid _ := rfl
  privateRow s := by rcases s with a|i <;> rfl

variable [Fintype (Graph.Copy A ⊕ I)]

structure AttachmentData (A : Grid.Axis I H) [Fintype (Graph.Copy A ⊕ I)] (b : Bool)
    (d gamma : ℕ) (G : Node I H → ℕ → ℕ) (share : Graph.Copy A ⊕ I → ℕ) : Prop where
  quiet : ∀ a k, a = .origin ∨ (∃ i, a = .z i ∨ a = .c i) → G a k = 0
  dispatch : ∀ i, G (.a i) d = ∑ s with incident (outerOrders A) i s, share s
  cap : ∀ s, share s ≤ if d < lag b (A := A) s then gamma else
    G (.signal (Continuation.forget s)) (d-lag b (A := A) s)


theorem probe {D : Set (Phase I H)} (hD : Phase.Probe (Graph.inc A) D) (d : ℕ) :
    let sel := Delays.probe (inner_delays hn hl) hD
    let B := L.numbering (zone b)
    AttachmentData A b d 1 (fun u k => poly (sel.Q B) (B.arc u .origin k))
      (probeShare A b D d) := by
  refine ⟨fun a k h => probe_zero L b hn hl hD k a h,?_,?_⟩
  · intro i
    rw [incidents]
    exact (probeShare_sum L b hn hl hD d i).symm
  · intro s
    exact probeShare_le b D d s _

variable {J G : Type} {B : Grid.Axis J G} {w : View} (D : Sheet A B n)
    (R : Represents B w) (hr : RigidFirst B)

theorem central [Nonempty I] [Nonempty J] [Fintype (Node I H)] [Fintype (Node J G)]
    [Fintype (Column (innerOrders B hn hr))] (d : ℕ) (y : Word (Node J G)) :
    let RB := R.numbering (zone false)
    let LB := L.numbering (zone true)
    AttachmentData A true d (RB.P (innerOrders B hn hr) y.reverse)
      (fun u k => (D.link L R hn hl hr).correctQ (LB.arc u .origin k) y)
      (D.tailShare R hn hr d y) := by
  refine ⟨fun a k h => D.correctQ_zero L R hn hl hr k y a h,?_,?_⟩
  · intro i
    rw [incidents]
    exact (D.tailShare_sum L R hn hl hr d y i).symm
  · exact D.tailShare_le L R hn hl hr d y

end CodeCompletion.GraphCode.Attached

namespace CodeCompletion.GraphCode.Network
open Reading

variable {I H J G : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {n : ℕ}

def bothShare [Nonempty J] (D : Sheet A B n) (hn : 2 ≤ n) (hr : RigidFirst B) (d : ℕ) :
    Node J (Graph.Copy B) → ℕ → ℕ → Graph.Copy A ⊕ I → ℕ
  | .delta (.inl g), 0, e+1 =>
      if e < Grid.offset g.val.2 then D.share hn hr d (Sheet.copyColumn hn hr e g)
      else fun _ => 0
  | _, _, _ => fun _ => 0

end CodeCompletion.GraphCode.Network
