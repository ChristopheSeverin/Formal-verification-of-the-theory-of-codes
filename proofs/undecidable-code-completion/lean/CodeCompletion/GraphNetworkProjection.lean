module

public import CodeCompletion.GraphNetworkSides

/-! # Reading off a wing in a larger graph

It suffices to reflect membership on words with at most one connector.
No condition on the number of cycles traversed by such a word is needed.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Network

open Reading Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes Continuation
open Lift.Cycle.Numbering (Column)
open scoped Classical

variable {I H J G : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {v w : View} {n : ℕ}

variable {E : Type} {L : Represents A v} {d : Bool} {hn : 2 ≤ n} {hl : RigidFirst A}
    {f : Tags A → E} {C : E → E → Prop} {U : Bool → Set (Word E)}

structure Projection (L : Represents A v) (d : Bool) (hn : 2 ≤ n) (hl : RigidFirst A)
    (f : Tags A → E) (C : E → E → Prop) (U : Bool → Set (Word E)) : Prop where
  adj : ∀ a b, follows d L a b → C (f a) (f b)
  omitEntry : ∀ p k i z, f (entryTag A k i) :: z ∉ U p
  read : ∀ p x, (envelope x).length ≤ 1 → (x.map f ∈ U p ↔ x ∈ localPart L d hn hl p)

namespace Projection
variable (M : Projection L d hn hl f C U)

include M

theorem core (p : Bool) (x : Word (Node I H)) :
    x.map (f ∘ coreLetter) ∈ U p ↔ x ∈ ins L d hn hl p := by
  rw [← List.map_map,M.read _ _ (by rw [in_empty]; simp),in_local]

theorem rim (p : Bool) (x : Word (Node I (Graph.Copy A))) :
    x.map (f ∘ rimLetter) ∈ U p ↔ x ∈ outs L p := by
  rw [← List.map_map,M.read _ _ (by rw [out_empty]; simp),out_local]

theorem side : SideAgreement d L hn hl f C (U true) (U false) := by
  refine ⟨⟨?_,fun x _ => M.core true x,fun x _ => M.core false x⟩,
    ⟨?_,fun x _ => M.rim true x,fun x _ => M.rim false x⟩,?_,M.omitEntry true,M.omitEntry false⟩
  · intro a b h
    apply M.adj
    change (L.numbering (zone d)).next a = b at h
    simp [follows,ends,join,h]
  · intro a b h
    apply M.adj
    change (L.outer.numbering .outer).next a = b at h
    simp [follows,ends,join,h]
  · intro k i
    apply M.adj
    exact ⟨_,rfl,rfl⟩

theorem probeIn_read (p : Bool) (x : Word (Node I H)) (D) :
    x.map (f ∘ coreLetter) ++ [f (innerExit A D)] ∈ U p ↔
      p = false ∧ ∃ h, x ∈ probeIn L d hn hl D h := by
  have a := M.read p (markIn A x ++ [innerExit A D]) (by rw [in_trace]; simp)
  rw [List.map_append,markIn,List.map_map] at a
  exact a.trans (exitIn_local _ _ _ _ _ _ _)

theorem probeOut_read (p : Bool) (x : Word (Node I (Graph.Copy A))) (D) :
    x.map (f ∘ rimLetter) ++ [f (outerExit A D)] ∈ U p ↔
      p = false ∧ ∃ h, x ∈ probeOut L D h := by
  have a := M.read p (markOut A x ++ [outerExit A D]) (by rw [out_trace]; simp)
  rw [List.map_append,markOut,List.map_map] at a
  exact a.trans (exitOut_local _ _ _ _ _ _ _)

theorem probes : ProbeTables d L hn hl f C (U true) (U false) := by
  constructor
  · intro D hD
    refine ⟨?_,fun u k ha => Bool.noConfusion ((M.probeIn_read true _ D).mp ha).1,?_⟩
    · intro t h
      apply M.adj
      simp [follows,ends,join,hD,h]
    · intro u k
      exact (M.probeIn_read false _ D).trans
        ⟨fun ⟨_,_,hx⟩ => hx,fun hx => ⟨rfl,hD,hx⟩⟩
  · intro D hD
    refine ⟨?_,fun u k ha => Bool.noConfusion ((M.probeOut_read true _ D).mp ha).1,?_⟩
    · intro t h
      apply M.adj
      simp [follows,ends,join,hD,h]
    · intro u k
      exact (M.probeOut_read false _ D).trans
        ⟨fun ⟨_,_,hx⟩ => hx,fun hx => ⟨rfl,hD,hx⟩⟩

theorem gate_read (p : Bool) (x : Word (Node I (Graph.Copy A))) (y : Word (Node I H)) :
    gateWord f x y ∈ U p ↔ gateAt A x y ∈ gates L d p := by
  have a := M.read p (gateAt A x y) (by rw [gate_trace]; simp)
  have e : (gateAt A x y).map f = gateWord f x y := by
    change (markOut A x ++ transferTag A :: markIn A y).map f = _
    rw [List.map_append,List.map_cons,markOut,markIn,List.map_map,List.map_map]
    rfl
  rw [e] at a
  exact a.trans (gate_local _ _ _ _ _ _ _)

variable [Fintype (Node I (Graph.Copy A))] [Fintype (Column (outerOrders A))]

theorem transfer : TransferTables d L hn hl f C (U true) (U false) := by
  refine ⟨?_,M.adj _ _ ?_,?_,?_⟩
  · intro t h
    apply M.adj
    simp [follows,ends,transferTag,join,h]
  · exact ⟨_,rfl,rfl⟩
  · intro u v x y _ _
    exact (M.gate_read true x y).trans
      (mem_leftPart L d id hn hl Function.injective_id x y)
  · intro u v x y _ _
    exact (M.gate_read false x y).trans
      (mem_rightPart L d id hn hl Function.injective_id x y)

end Projection
end CodeCompletion.GraphCode.Network
