module

public import CodeCompletion.GraphCycleVisibility
public import CodeCompletion.GraphGenerators

/-! # The row of inner continuations at a transfer

At a fixed outer source, the visible destinations after stabilization
project bijectively to the Q row of a single inner endpoint.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Continuation

open Reading Grid.Replicate Grid.Replicate.Blocks
open Lift.Cycle (Numbering)

variable {I H : Type} {A : Grid.Axis I H} {v : View} {n : ℕ}

def forget : Graph.Copy A ⊕ I → H ⊕ I
  | .inl a => .inl a.val.1
  | .inr i => .inr i

def dropCopy : Node I (Graph.Copy A) → Node I H
  | .origin => .origin
  | .a i => .a i
  | .b i => .b i
  | .c i => .c i
  | .m i => .m i
  | .z i => .z i
  | .signal t => .signal (forget t)
  | .delta t => .delta (forget t)

def endpoint : Node I (Graph.Copy A) → Node I H
  | .origin => .origin
  | .a i | .m i => .a i
  | .b i | .z i => .z i
  | .c i => .c i
  | .signal t | .delta t => .signal (forget t)

def delay (d : Bool) (u : Node I (Graph.Copy A)) : ℕ :=
  Represents.fee d (vertexPhase u)

theorem proj_drop (u : Node I (Graph.Copy A)) :
    Phase.project (fun x : Graph.Copy A => x.val.1) (vertexPhase u) = vertexPhase (dropCopy u) := by
  rcases u with _|i|i|i|i|i|(a|i)|(a|i) <;> rfl

theorem hits_iff (i : I) (t : H ⊕ I) :
    hits A i t ↔ ∃ s, hits (outerAxis A) i s ∧ forget s = t := by
  constructor
  · rcases t with a|j
    · intro ha
      exact ⟨.inl (exposeAt A i ⟨a,ha⟩),(mem_outerAxis _ _ _).mpr ⟨ha,rfl⟩,rfl⟩
    · exact fun h => ⟨.inr j,h,rfl⟩
  · rintro ⟨(a|j),h,rfl⟩
    · exact ((mem_outerAxis A i a).mp h).1
    · exact h

theorem hits_inj (i : I) {s t : Graph.Copy A ⊕ I}
    (hs : hits (outerAxis A) i s) (ht : hits (outerAxis A) i t)
    (e : forget s = forget t) : s = t := by
  rcases s with a|j <;> rcases t with b|k <;> simp [forget] at e ⊢
  · have x := ((mem_outerAxis A i a).mp hs).2
    have y := ((mem_outerAxis A i b).mp ht).2
    exact Subtype.ext (Prod.ext e (x.symm.trans ((congrArg (A.variant i) e).trans y)))
  · exact e

theorem project_iff (u : Node I (Graph.Copy A)) (w : Node I H) :
    reaches A (endpoint u) w ↔
      ∃ y, reaches (outerAxis A) u y ∧ dropCopy y = w := by
  cases u with
  | m i | a i =>
    simp only [endpoint,reaches]
    constructor
    · rintro (rfl|rfl|⟨t,ht,rfl⟩)
      · exact ⟨.m i,.inl rfl,rfl⟩
      · exact ⟨.a i,.inr (.inl rfl),rfl⟩
      · obtain ⟨s,hs,rfl⟩ := (hits_iff i t).mp ht
        exact ⟨.signal s,.inr (.inr ⟨s,hs,rfl⟩),rfl⟩
    · rintro ⟨y,(rfl|rfl|⟨s,hs,rfl⟩),rfl⟩
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr ⟨_,(hits_iff i _).mpr ⟨s,hs,rfl⟩,rfl⟩)
  | _ => simp [endpoint,reaches,or_and_right,exists_or,dropCopy,eq_comm]

theorem project_inj (u : Node I (Graph.Copy A)) :
    Set.InjOn dropCopy {y | reaches (outerAxis A) u y} := by
  intro x hx y hy he
  change reaches _ _ _ at hx hy
  cases u with
  | m i | a i =>
    rcases hx with rfl|rfl|⟨s,hs,rfl⟩ <;> rcases hy with rfl|rfl|⟨t,ht,rfl⟩ <;>
      simp [dropCopy] at he ⊢
    exact hits_inj i hs ht he
  | _ => simp only [reaches] at hx hy; grind [dropCopy]

variable (R : Represents A v) (d : Bool)

/-- Initial path of the lifted inner row. -/
def q (u : Node I (Graph.Copy A)) :=
  (R.numbering (zone d)).arc .origin (endpoint u) (delay d u)

/-- The continuation prescribed after the transfer edge. -/
def after (w : Node I (Graph.Copy A)) :=
  (R.numbering (zone d)).arc .origin (dropCopy w) (delay d w)

def coreLetter (x : Node I H) : Tags A := Sum.inl (vertexPhase x)

theorem transfer_eq (w : Node I (Graph.Copy A)) :
    R.transferPath d (vertexPhase w) =
      R.rimPath (vertexPhase w) .origin 0 ++ [.inr (.inr (.inr (.inr (.inr ()))))] ++
        (after R d w).map (coreLetter (A := A)) := by
  rw [Represents.transferPath,proj_drop,Represents.corePath,Represents.walk,
    Equiv.symm_apply_apply,List.map_map]
  rfl

theorem cost {u w : Node I (Graph.Copy A)} (h : reaches (outerAxis A) u w) (n : ℕ) :
    delay d u + innerCost d A n (endpoint u) (dropCopy w) = delay d w := by
  cases u with
  | origin =>
    change w = .origin at h
    subst w
    rfl
  | m i | a i =>
    rcases h with rfl|rfl|⟨(a|j),ha,rfl⟩
    · rfl
    · rfl
    · have eq := ((mem_outerAxis A i a).mp ha).2
      change 0 + Grid.offset (A.variant i a.val.1) = Grid.offset a.val.2
      rw [eq,Nat.zero_add]
    · exact Nat.zero_add _
  | b i | z i => rcases h with rfl|rfl|rfl <;> rfl
  | c i => rcases h with rfl|rfl <;> rfl
  | signal t | delta t => cases t <;> rcases h with rfl|rfl <;> rfl

theorem extra_front (u w : Node I H) :
    (R.route (zone d)).extra .origin u w = (R.route (zone d)).cross u w := by
  simp [Lift.Cycle.Layout.extra,Lift.Cycle.Layout.cross,R.route_zero]

theorem continuation_eq (hn : 2 ≤ n) (hr : RigidFirst A)
    {u w : Node I (Graph.Copy A)} (hw : reaches (outerAxis A) u w) {j : ℕ}
    (hj : Lift.Cycle.Numbering.right (innerOrders A hn hr) (endpoint u) (dropCopy w) j) :
    after R d w = q R d u ++
      (R.numbering (zone d)).arc (endpoint u) (dropCopy w) j := by
  have he := R.inner_cost d hn hr hj
  have ha := ((inner_q_iff hn hr _ _ _).mp hj).1
  rw [R.extra_to_origin _ ha] at he
  rw [after,q,Lift.Cycle.Numbering.concatenate,extra_front]
  exact congrArg ((R.numbering (zone d)).arc .origin (dropCopy w)) (by
    have := cost d hw n
    omega)

theorem after_inj (u : Node I (Graph.Copy A)) :
    Set.InjOn (after R d) {w | reaches (outerAxis A) u w} := by
  intro x hx y hy he
  have a : (R.numbering (zone d)).Runs .origin (after R d x) (dropCopy x) :=
    (R.numbering _).run_arc ..
  have b : (R.numbering (zone d)).Runs .origin (after R d y) (dropCopy y) :=
    (R.numbering _).run_arc ..
  rw [he] at a
  exact project_inj u hx hy (a.finish b)

end CodeCompletion.GraphCode.Continuation
