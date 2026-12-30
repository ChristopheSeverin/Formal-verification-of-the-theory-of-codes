module

public import CodeCompletion.GraphCycleOrders
public import CodeCompletion.GraphCyclePos

/-! # Exact Q contacts for inner and outer cycles

For each source and target the incidence table determines whether a
contact exists. If so its delay is uniquely determined. The cost at the
origin includes the wrap in the shortest arc to the target.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode

open Reading Grid.Replicate Grid.Replicate.Blocks
open Lift.Cycle (Orders Numbering)
open scoped Classical

abbrev Node (I H : Type) := Lift.Cycle.Vertex I (H ⊕ I)

variable {I H : Type} {A : Grid.Axis I H} {n : ℕ}

def hits (A : Grid.Axis I H) (i : I) : H ⊕ I → Prop
  | .inl a => a ∈ A.row i
  | .inr j => i = j

def reaches (A : Grid.Axis I H) (u w : Node I H) : Prop :=
  match u with
  | .origin => w = .origin
  | .m i | .a i => w = .m i ∨ w = .a i ∨ ∃ t, hits A i t ∧ w = .signal t
  | .c i => w = .c i ∨ w = .a i
  | .b i | .z i => w = .m i ∨ w = .b i ∨ w = .z i
  | .delta t | .signal t => w = .delta t ∨ w = .signal t

def qDelay (o : Orders I (H ⊕ I)) (k : I → H → ℕ) : Node I H → Node I H → ℕ
  | .m i, .signal (.inl h) | .a i, .signal (.inl h) => k i h
  | .delta t, .signal _ => o.period t - 1
  | _, _ => 0

def Delays (A : Grid.Axis I H) (o : Orders I (H ⊕ I)) (k : I → H → ℕ) : Prop :=
  ∀ i t j, o.delay i t = some j ↔ hits A i t ∧ Sum.elim (k i) (fun _ => 0) t = j

def kappa (A : Grid.Axis I H) (i : I) (h : H) := (A.variant i h).toNat

theorem inner_delays (hn : 2 ≤ n) (hr : RigidFirst A) :
    Delays A (innerOrders A hn hr) (kappa A) := by
  rintro i (a|l) j
  · exact inner_delay hn hr i a j
  · simp [innerOrders,hits,controlDelay,ite_eq_iff]

theorem outer_delays (A : Grid.Axis I H) :
    Delays (outerAxis A) (outerOrders A) (fun _ _ => 0) := by
  rintro i (a|l) j
  · rw [outer_delay,hits,mem_outerAxis]
    rfl
  · simp [outerOrders,hits,controlDelay,ite_eq_iff]

variable {o : Orders I (H ⊕ I)} {k : I → H → ℕ}

theorem Delays.right_iff (h : Delays A o k) (u w : Node I H) (j : ℕ) :
    Lift.Cycle.Numbering.right o u w j ↔ reaches A u w ∧ qDelay o k u w = j := by
  unfold Lift.Cycle.Numbering.right
  cases u with
  | m i | a i =>
    simp only [Lift.Cycle.Numbering.choices,reaches,h _ _ _]
    constructor
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨t,_,⟨ht,rfl⟩,rfl,rfl⟩)
      · exact ⟨.inl rfl,rfl⟩
      · exact ⟨.inr (.inl rfl),rfl⟩
      · exact ⟨.inr (.inr ⟨t,ht,rfl⟩),by cases t <;> rfl⟩
    · rintro ⟨(rfl|rfl|⟨t,ht,rfl⟩),rfl⟩
      · exact .inl ⟨rfl,rfl⟩
      · exact .inr (.inl ⟨rfl,rfl⟩)
      · exact .inr (.inr ⟨t,_,⟨ht,rfl⟩,rfl,by cases t <;> rfl⟩)
  | delta t =>
    simp only [Lift.Cycle.Numbering.choices,reaches]
    constructor
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact ⟨.inl rfl,rfl⟩
      · exact ⟨.inr rfl,rfl⟩
    · rintro ⟨(rfl|rfl),rfl⟩
      · exact .inl ⟨rfl,rfl⟩
      · exact .inr ⟨rfl,rfl⟩
  | origin | b _ | z _ | c _ | signal _ =>
    simp only [Lift.Cycle.Numbering.choices,reaches,qDelay]
    grind

theorem reaches_self (A : Grid.Axis I H) (u : Node I H) : reaches A u u := by
  cases u <;> simp [reaches]

theorem inner_q_iff (hn : 2 ≤ n) (hr : RigidFirst A) (u w : Node I H) (j : ℕ) :
    Lift.Cycle.Numbering.right (innerOrders A hn hr) u w j ↔
      reaches A u w ∧ qDelay (innerOrders A hn hr) (kappa A) u w = j :=
  (inner_delays hn hr).right_iff u w j

theorem outer_q_iff (u w : Node I (Graph.Copy A)) (j : ℕ) :
    Lift.Cycle.Numbering.right (outerOrders A) u w j ↔
      reaches (outerAxis A) u w ∧ 0 = j := by
  rw [(outer_delays A).right_iff]
  suffices qDelay (outerOrders A) (fun _ _ => 0) u w = 0 by rw [this]
  unfold qDelay
  split <;> rfl

theorem reaches_m (A : Grid.Axis I H) (i : I) (w : Node I H) :
    reaches A (.m i) w ↔ Phase.On (Graph.inc A) .ordinary i (vertexPhase w) := by
  simp only [reaches,Phase.On]
  constructor
  · rintro (rfl|rfl|⟨(a|j),h,rfl⟩)
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inr ⟨a,rfl,h⟩))
    · exact .inr (.inr (.inl (congrArg Phase.beta (show i = j from h).symm)))
  · rintro (hm|ha|hb|⟨t,ht,hi⟩)
    · exact .inl (vertexPhase.injective hm)
    · exact .inr (.inl (vertexPhase.injective ha))
    · exact .inr (.inr ⟨.inr i,rfl,vertexPhase.injective hb⟩)
    · exact .inr (.inr ⟨.inl t,hi,vertexPhase.injective ht⟩)

theorem reaches_entry (A : Grid.Axis I H) (kind : Kind) (i : I) (w : Node I H) :
    reaches A (vertexPhase.symm (Graph.start kind i)) w ↔
      Phase.On (Graph.inc A) kind i (vertexPhase w) := by
  cases kind with
  | ordinary => exact reaches_m A i w
  | triple =>
    change w = .m i ∨ w = .b i ∨ w = .z i ↔
      vertexPhase w = vertexPhase (.m i) ∨ vertexPhase w = vertexPhase (.b i) ∨
      vertexPhase w = vertexPhase (.z i)
    simp
  | complement =>
    change w = .c i ∨ w = .a i ↔
      vertexPhase w = vertexPhase (.c i) ∨ vertexPhase w = vertexPhase (.a i)
    simp
  | auxiliary =>
    change w = .delta (.inr i) ∨ w = .signal (.inr i) ↔
      vertexPhase w = vertexPhase (.signal (.inr i)) ∨
      vertexPhase w = vertexPhase (.delta (.inr i))
    simp [or_comm]

end CodeCompletion.GraphCode
