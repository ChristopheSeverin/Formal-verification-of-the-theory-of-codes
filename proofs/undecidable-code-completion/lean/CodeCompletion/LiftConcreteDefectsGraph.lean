module

public import CodeCompletion.LiftConcreteDefectsMap
public import CodeCompletion.GraphArcsWalk
public import CodeCompletion.GraphCycleOrders

/-! # Defect bounds on all four compiled cycles

Assign the two endpoint classes to each actual edge number. On the right
the successor is the source. The factors here contain only paths confined
to one cycle, before adjoining any path that traverses a connector.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Defects

open Lift Lift.Cycle Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes
open Reading.Graph (Copy)

variable {I H J G : Type} {A : Grid.Axis I H} {D : Grid.Axis J G} {v w : View}

def endpointsOnSide (d : Bool) (R : Represents A v) : Tags A → Place × Place
  | .inl r =>
    let a := vertexPhase.symm r
    let b := (R.numbering (zone d)).next a
    if d then (.left a.phase,.left b.phase) else (.right b.phase,.right a.phase)
  | .inr (.inl r) =>
    let a := vertexPhase.symm r
    let b := (R.outer.numbering .outer).next a
    if d then (.left a.phase,.left b.phase) else (.right b.phase,.right a.phase)
  | .inr (.inr (.inl (k,i))) =>
    let a := vertexPhase.symm (Reading.Graph.start (V := Copy A) k i)
    if d then (.source,.left a.phase) else (.right a.phase,.sink)
  | .inr (.inr (.inr (.inl _))) | .inr (.inr (.inr (.inr (.inl _)))) =>
    if d then (.left .origin,.sink) else (.source,.right .origin)
  | .inr (.inr (.inr (.inr (.inr _)))) =>
    if d then (.left .origin,.left .origin) else (.right .origin,.right .origin)

variable (L : Represents A v) (R : Represents D w)

def endpoints : Alphabet A D → Place × Place
  | .inl a => endpointsOnSide true L a
  | .inr (.inl a) => endpointsOnSide false R a
  | .inr (.inr _) => (.left .origin,.right .origin)

def numbered (i : ℕ) : Place × Place :=
  endpoints L R (Function.invFun (alphabetId L R) i)

theorem numbered_id (a : Alphabet A D) :
    numbered L R (alphabetId L R a) = endpoints L R a := by
  rw [numbered,Function.leftInverse_invFun (alphabetId_inj L R)]

def src (i : ℕ) := (numbered L R i).1
def dst (i : ℕ) := (numbered L R i).2

def orientation {S : Type} {l : Layout I S} (B : Numbering l) (o : Orders I S)
    (d p : Bool) : Set (Word (Vertex I S)) :=
  if d then B.language (if p then Numbering.left o else Numbering.right o)
  else mirror (B.language (if p then Numbering.right o else Numbering.left o))

def component (d p : Bool) (o : Orders I (H ⊕ I)) : Set (Word ℕ) :=
  (List.map (L.cycleLabel d 0) '' orientation (L.numbering (zone d)) o d p) ∪
  (List.map (L.outer.cycleLabel d 1) ''
    orientation (L.outer.numbering .outer) (outerOrders A) d p)

theorem inner_left (x : Vertex I (H ⊕ I)) :
    numbered L R (L.cycleLabel true 0 x) =
      (.left x.phase,.left ((L.numbering .left).next x).phase) := by
  rw [show L.cycleLabel true 0 x = alphabetId L R (.inl (.inl (vertexPhase x))) from rfl,
    numbered_id]
  simp [endpoints,endpointsOnSide,zone]

theorem outer_left (x : Vertex I (Copy A ⊕ I)) :
    numbered L R (L.outer.cycleLabel true 1 x) =
      (.left x.phase,.left ((L.outer.numbering .outer).next x).phase) := by
  rw [show L.outer.cycleLabel true 1 x =
    alphabetId L R (.inl (.inr (.inl (vertexPhase x)))) from rfl,numbered_id]
  simp [endpoints,endpointsOnSide]

theorem inner_right (x : Vertex J (G ⊕ J)) :
    numbered L R (R.cycleLabel false 0 x) =
      (.right ((R.numbering .right).next x).phase,.right x.phase) := by
  rw [show R.cycleLabel false 0 x =
    alphabetId L R (.inr (.inl (.inl (vertexPhase x)))) from rfl,numbered_id]
  simp [endpoints,endpointsOnSide,zone]

theorem outer_right (x : Vertex J (Copy D ⊕ J)) :
    numbered L R (R.outer.cycleLabel false 1 x) =
      (.right ((R.outer.numbering .outer).next x).phase,.right x.phase) := by
  rw [show R.outer.cycleLabel false 1 x =
    alphabetId L R (.inr (.inl (.inr (.inl (vertexPhase x))))) from rfl,numbered_id]
  simp [endpoints,endpointsOnSide]

theorem left_component (o : Orders I (H ⊕ I)) :
    Labels (component L true true o) (component L true false o)
      (rk ∘ src L R) (tk ∘ dst L R) := by
  refine Labels.union ?_ ?_
  · exact (L.numbering .left).forward_image o (L.cycleLabel true 0)
      (fun a => congrArg Prod.fst (inner_left L R a))
      (fun a => congrArg Prod.snd (inner_left L R a))
  · exact (L.outer.numbering .outer).forward_image (outerOrders A) (L.outer.cycleLabel true 1)
      (fun a => congrArg Prod.fst (outer_left L R a))
      (fun a => congrArg Prod.snd (outer_left L R a))

theorem right_component (o : Orders J (G ⊕ J)) :
    Labels (component R false true o) (component R false false o)
      (rk ∘ src L R) (tk ∘ dst L R) := by
  refine Labels.union ?_ ?_
  · exact (R.numbering .right).backward_image o (R.cycleLabel false 0)
      (fun a => congrArg Prod.fst (inner_right L R a))
      (fun a => congrArg Prod.snd (inner_right L R a))
  · exact (R.outer.numbering .outer).backward_image (outerOrders D) (R.outer.cycleLabel false 1)
      (fun a => congrArg Prod.fst (outer_right L R a))
      (fun a => congrArg Prod.snd (outer_right L R a))

variable {n : ℕ} (hn : 2 ≤ n) (hl : RigidFirst A) (hr : RigidFirst D)

def cycles (p : Bool) : Set (Word ℕ) :=
  component L true p (innerOrders A hn hl) ∪ component R false p (innerOrders D hn hr)

/-- The label inequalities for both factors restricted to all four
actual wheels, for any common master order at least two. -/
theorem four_cycles :
    Labels (cycles L R hn hl hr true) (cycles L R hn hl hr false)
      (rk ∘ src L R) (tk ∘ dst L R) :=
  (left_component L R _).union (right_component L R _)

end CodeCompletion.GraphCode.Defects
