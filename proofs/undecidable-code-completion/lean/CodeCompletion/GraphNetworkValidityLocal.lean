module

public import CodeCompletion.GraphNetworkProjection

/-! # Composability in each of the two local factors

The identity projection lets the single-connector tables apply directly
on one side. In particular every correction at a gate is a pair of runs
with the correct common endpoint.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Network

open Reading Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes Continuation
open Lift.Cycle.Numbering (Column mem_chain)
open scoped Classical

variable {I H : Type} {A : Grid.Axis I H} {v : View} {n : ℕ}
    (L : Represents A v) (d : Bool) (hn : 2 ≤ n) (hl : RigidFirst A)

theorem identity_projection : Projection L d hn hl id (follows d L) (localPart L d hn hl) where
  adj _ _ h := h
  omitEntry p k i z h := excludes L d hn hl h k i (.head _)
  read p x _ := by simp

variable [Fintype (Node I (Graph.Copy A))] [Fintype (Column (outerOrders A))]

include hn hl in
theorem gate_runs {p : Bool} {z : Word (Tags A)} (h : z ∈ gates L d p) :
    ∃ x y u t, (L.outer.numbering .outer).Runs u x .origin ∧
      (L.numbering (zone d)).Runs .origin y t ∧ gateAt A x y = z := by
  let T := table L d hn hl
  have runs (x y) (m : 0 < T.correctP x y ∨ 0 < T.correctQ x y) :
      ∃ u t, (L.outer.numbering .outer).Runs u x .origin ∧
        (L.numbering (zone d)).Runs .origin y t := by
    obtain ⟨⟨u,hx⟩,⟨t,hy⟩⟩ := T.supported x y (by omega)
    exact ⟨u,t,hx,hy⟩
  cases p
  · change z ∈ rightPart L d id at h
    rw [rightPart_eq L d id hn hl] at h
    obtain ⟨⟨x,y⟩,m,rfl⟩ := h
    obtain ⟨u,t,hx,hy⟩ := runs x y (.inr m)
    exact ⟨x,y,u,t,hx,hy,rfl⟩
  · change z ∈ leftPart L d id at h
    rw [leftPart_eq L d id hn hl] at h
    obtain ⟨⟨x,y⟩,m,rfl⟩ := h
    obtain ⟨u,t,hx,hy⟩ := runs x y (.inl m)
    exact ⟨x,y,u,t,hx,hy,rfl⟩

theorem local_chain (p : Bool) {z : Word (Tags A)} (h : z ∈ localPart L d hn hl p) :
    z.IsChain (follows d L) := by
  have M := identity_projection L d hn hl
  rcases h with ((((⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)|g)|⟨_,D,hD,x,hx,rfl⟩)|⟨_,D,hD,x,hx,rfl⟩)
  · exact M.side.core.chain (mem_chain hx)
  · exact M.side.rim.chain (mem_chain hx)
  · obtain ⟨x,y,u,t,pre,post,rfl⟩ := gate_runs L d hn hl g
    exact M.transfer.chain M.side.rim M.side.core pre post
  · obtain ⟨u,k,_,rfl⟩ := hx
    exact M.side.core.to_connector (M.probes.inner D hD).adj u k
  · obtain ⟨u,k,_,rfl⟩ := hx
    exact M.side.rim.to_connector (M.probes.outer D hD).adj u k

end CodeCompletion.GraphCode.Network
