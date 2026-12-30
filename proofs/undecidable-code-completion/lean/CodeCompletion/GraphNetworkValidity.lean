module

public import CodeCompletion.GraphNetworkValidityLabels
public import CodeCompletion.GraphNetworkTables

/-! # Path and label conditions on the full base

The two oriented local factors and the patches at the central edge are
combined by union. No disjointness between components is required.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Network

open Reading Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes
open Lift (Labels rk tk mirror)
open Lift.Cycle.Numbering (Column)

variable {I H J G : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {v w : View} {n : ℕ}

theorem orient_image (U : Set (Word (Tags B))) :
    orient A B '' U = List.map (east A B) '' mirror U := by
  ext z
  constructor
  · rintro ⟨x,h,rfl⟩
    exact ⟨x.reverse,by simp [mirror,h],List.map_reverse⟩
  · rintro ⟨x,h,rfl⟩
    exact ⟨x.reverse,h,by simp [orient]⟩

variable [Nonempty I] [Nonempty J] (D : Sheet A B n)
    (L : Represents A v) (R : Represents B w)
    (hn : 2 ≤ n) (hl : RigidFirst A) (hr : RigidFirst B)

local notation "linkD" => D.link L R hn hl hr

variable [Fintype (Node J G)] [Fintype (Node I H)]
    [Fintype (Column (innerOrders B hn hr))]
    [Fintype (Node I (Graph.Copy A))] [Fintype (Column (outerOrders A))]
    [Fintype (Node J (Graph.Copy B))] [Fintype (Column (outerOrders B))]

theorem base_paths (p : Bool) {z} (h : z ∈ base D L R hn hl hr p) :
    z.IsChain (compose L R) := by
  rcases h with ((⟨x,h,rfl⟩ | ⟨y,h,rfl⟩) | ⟨x,y,h,rfl⟩)
  · apply (List.isChain_map _).mpr
    exact (local_chain L true hn hl p h).imp (fun {a b} => (west_iff L R a b).mpr)
  · apply List.isChain_reverse.mpr
    apply (List.isChain_map _).mpr
    exact (local_chain R false hn hr (!p) h).imp (fun {a b} => (east_iff L R b a).mpr)
  · have T := tables D L R hn hl hr (X := fun _ => ∅) (by intro _ _ hx; cases hx)
    cases p
    · obtain ⟨⟨u,k⟩,s,_,rfl,rfl⟩ := ((linkD).correctQ_iff x y).mp h
      exact T.central.chain u s.site k s.idx
    · obtain ⟨s,⟨u,k⟩,_,rfl,rfl⟩ := ((linkD).correctP_iff x y).mp h
      exact T.central.chain ((linkD).leftSite s) u ((linkD).leftDelay s) k

theorem base_labels :
    Labels (base D L R hn hl hr true) (base D L R hn hl hr false)
      (rk ∘ Prod.fst ∘ Defects.endpoints L R) (tk ∘ Prod.snd ∘ Defects.endpoints L R) := by
  unfold base
  rw [orient_image,orient_image]
  refine Labels.union (Labels.union ?_ ?_) (D.typed_labels L R hn hl hr)
  · apply Labels.image
    exact local_forward L hn hl
  · apply Labels.image
    exact local_backward R hn hr

end CodeCompletion.GraphCode.Network
