module

public import CodeCompletion.GraphCycleCosts
public import CodeCompletion.GraphGenerators
public import CodeCompletion.LiftProbe

/-! # Probe generators and finite corrections for the four numbered cycles -/

@[expose] public noncomputable section

namespace CodeCompletion.GraphCode

open Reading Reading.Phase Grid.Replicate Grid.Replicate.Blocks
open Lift.Cycle.Numbering (Selector allowed charge)
open Lift.Cycle (Orders Numbering)
open scoped Classical

variable {I H : Type} {A : Grid.Axis I H} {v : View} {n : ℕ}

private theorem lift_unique {D : Set (Phase I H)} {f : Phase I H → Prop}
    {g : Node I H → Prop} (hp : ∃! a, f a ∧ a ∈ D)
    (ht : ∀ a, g a ↔ f (vertexPhase a)) :
    ∃! a, g a ∧ vertexPhase a ∈ D := by
  obtain ⟨r,⟨hf,hr⟩,hu⟩ := hp
  refine ⟨vertexPhase.symm r,⟨(ht _).mpr (by simpa),by simpa⟩,?_⟩
  intro b hb
  apply vertexPhase.injective
  rw [Equiv.apply_symm_apply]
  exact hu _ ⟨(ht b).mp hb.1,hb.2⟩

theorem reach_selected {D : Set (Phase I H)} (hD : Probe (Graph.inc A) D) (u : Node I H) :
    ∃! a, reaches A u a ∧ vertexPhase a ∈ D := by
  have meet (k : Kind) (i : I) := lift_unique (hD.meet k i) (reaches_entry A k i)
  cases u with
  | origin => exact ⟨.origin,⟨rfl,hD.origin_mem⟩,fun _ h => h.1⟩
  | m i | a i => exact meet .ordinary i
  | z i | b i => exact meet .triple i
  | c i => exact meet .complement i
  | signal t | delta t =>
    rcases t with h|i
    · apply lift_unique (hD.pair h)
      intro a
      change a = .delta (.inl h) ∨ a = .signal (.inl h) ↔
        vertexPhase a = vertexPhase (.signal (.inl h)) ∨
        vertexPhase a = vertexPhase (.delta (.inl h))
      simp [or_comm]
    · exact meet .auxiliary i

variable {o : Orders I (H ⊕ I)} {k : I → H → ℕ}

def Delays.probe {D : Set (Phase I H)} (h : Delays A o k) (hD : Probe (Graph.inc A) D) :
    Selector o where
  selected := vertexPhase ⁻¹' D
  meet u := by
    have e : ∀ a, allowed o u a ↔ reaches A u a := by
      intro a
      simp only [allowed,h.right_iff]
      exact ⟨fun ⟨_,hr,_⟩ => hr,fun hr => ⟨_,hr,rfl⟩⟩
    simp only [e,Set.mem_preimage]
    exact reach_selected hD u

theorem probe_generators {D : Set (Phase I H)} (h : Delays A o k)
    (hD : Probe (Graph.inc A) D) {l : Lift.Cycle.Layout I (H ⊕ I)}
    (B : Numbering l) {r : Phase I H} (hr : r ∈ D) :
    B.arc (vertexPhase.symm r) .origin 0 ∈ (h.probe hD).C B := by
  rw [Selector.memC]
  exact ⟨show vertexPhase (vertexPhase.symm r) ∈ D by simpa,
    Numbering.order_pos o _⟩

namespace Represents
variable (R : Represents A v)

theorem inner_probe_loss (b : Bool) (hn : 2 ≤ n) (hr : RigidFirst A)
    {D : Set (Phase I H)} (hD : Probe (Graph.inc A) D)
    (u : Node I H) (d : ℕ) :
    let S := (inner_delays hn hr).probe hD
    let B := R.numbering (zone b)
    B.arc u .origin d ∈ S.Q B ↔ d < innerCost b A n u (S.target u) := by
  dsimp only
  rw [Selector.memQ,Selector.cost,charge]
  obtain ⟨j,hj⟩ := (((inner_delays hn hr).probe hD).hit u).1
  rw [Numbering.right_fee _ hj,R.inner_cost b hn hr hj]

theorem outer_probe_loss {D : Set (Phase I (Graph.Copy A))}
    (hD : Probe (Graph.inc (outerAxis A)) D) (u : Node I (Graph.Copy A)) (d : ℕ) :
    let S := (outer_delays A).probe hD
    let B := R.outer.numbering .outer
    B.arc u .origin d ∈ S.Q B ↔ d < outerCost u (S.target u) := by
  dsimp only
  rw [Selector.memQ,Selector.cost,charge]
  obtain ⟨j,hj⟩ := (((outer_delays A).probe hD).hit u).1
  rw [Numbering.right_fee _ hj,R.outer_cost hj]

end Represents
end CodeCompletion.GraphCode
