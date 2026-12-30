module

public import CodeCompletion.GraphNetworkUnion
public import CodeCompletion.GraphNetworkPathsAll

/-! # The finite base and simultaneous realization of the local tables -/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Network

open Reading Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes Continuation
open Lift.Cycle.Numbering (Column)
open scoped Classical

variable {I H J G : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {v w : View} {n : ℕ}

variable [Nonempty I] [Nonempty J] (D : Sheet A B n)
    (L : Represents A v) (R : Represents B w)
    (hn : 2 ≤ n) (hl : RigidFirst A) (hr : RigidFirst B)

local notation "linkD" => D.link L R hn hl hr

variable [Fintype (Node J G)] [Fintype (Node I H)]
    [Fintype (Column (innerOrders B hn hr))]

local notation "U" => base D L R hn hl hr
local notation "V" => extend D L R hn hl hr

theorem center_finite (p : Bool) : (center D L R hn hl hr p).Finite := by
  have h : Set.Finite {z : Word (Node I H) × Word (Node J G) |
      0 < middle D L R hn hl hr p z.1 z.2} := by
    cases p
    · exact (linkD).finiteQ (D.balanced L R hn hl hr)
    · exact (linkD).finiteP
  refine (h.image (Function.uncurry (bridge A B))).subset ?_
  rintro z ⟨x,y,h,rfl⟩
  exact ⟨(x,y),h,rfl⟩

section
variable [Fintype (Node I (Graph.Copy A))] [Fintype (Column (outerOrders A))]
    [Fintype (Node J (Graph.Copy B))] [Fintype (Column (outerOrders B))]

theorem base_finite (p : Bool) : (U p).Finite :=
  (((local_finite L true hn hl p).image _).union
    ((local_finite R false hn hr (!p)).image _)).union (center_finite D L R hn hl hr p)

end

variable {X : Family A B} (hX : Separate X)

include hX

theorem projectWest :
    Projection L true hn hl (west A B) (compose L R) (V X) where
  adj a b := (west_iff L R a b).mpr
  omitEntry p k i z h := (extend_clean D L R hn hl hr hX p h).1 k i (by simp)
  read p x h := (extend_small D L R hn hl hr hX p (by rw [west_deg]; exact h)).trans
    (readWest D L R hn hl hr p x)

theorem projectEast :
    Projection R false hn hr (east A B) (Lift.revRel (compose L R))
      (fun p => Lift.mirror (V X (!p))) where
  adj a b := (east_iff L R b a).mpr
  omitEntry p k i z h := (extend_clean D L R hn hl hr hX (!p)
    (z := (east A B (entryTag B k i) :: z).reverse) h).2 k i (by simp)
  read p x h := by
    change orient A B x ∈ V X (!p) ↔ _
    rw [extend_small D L R hn hl hr hX _ (by rw [east_deg]; exact h),
      readEast,Bool.not_not]

theorem extend_bridge (p : Bool) (x : Word (Node I H)) (y : Word (Node J G)) :
    bridge A B x y ∈ V X p ↔ 0 < middle D L R hn hl hr p x y := by
  rw [extend_small D L R hn hl hr hX p (bridge_deg x y).le,readBridge]

section
variable [Fintype (Node I (Graph.Copy A))] [Fintype (Column (outerOrders A))]
    [Fintype (Node J (Graph.Copy B))] [Fintype (Column (outerOrders B))]

theorem tables : Tables D L R hn hl hr (compose L R) (V X true) (V X false) := by
  have a := projectWest D L R hn hl hr hX
  have b := projectEast D L R hn hl hr hX
  refine ⟨a.side,b.side,a.probes,b.probes,a.transfer,b.transfer,
    a.side.core,b.side.core,?_,?_,?_,?_⟩
  · intro t h
    apply (to_center L R _).mpr
    change (L.numbering (zone true)).next t = _ at h
    simp [ends,h]
  · intro t h
    apply (from_center L R _).mpr
    change (R.numbering (zone false)).next t = _ at h
    simp [ends,h]
  · intro u v k r
    exact extend_bridge D L R hn hl hr hX true _ _
  · intro u v k r
    exact extend_bridge D L R hn hl hr hX false _ _

end

theorem separated : Separated L R (V X true) (V X false) :=
  separated_of_projections (projectWest D L R hn hl hr hX)
    (projectEast D L R hn hl hr hX) rfl

end CodeCompletion.GraphCode.Network
