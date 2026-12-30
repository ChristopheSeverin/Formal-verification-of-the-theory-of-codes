module

public import CodeCompletion.GraphNetwork
public import CodeCompletion.GraphSupportGateParts

/-! # The finite languages on one side of the central edge

A path here stays on one cycle or uses exactly one gate or probe. The
projections below recover the coefficients of each part separately.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Network

open Reading Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes Continuation
open Lift.Cycle.Numbering (Column)
open scoped Classical

variable {I H : Type} {A : Grid.Axis I H} {v : View} {n : ℕ}

def innerExit (A : Grid.Axis I H) (D : Set (Phase I H)) : Tags A :=
  .inr (.inr (.inr (.inl D)))

def outerExit (A : Grid.Axis I H) (D : Set (Phase I (Graph.Copy A))) : Tags A :=
  .inr (.inr (.inr (.inr (.inl D))))

abbrev markIn (A : Grid.Axis I H) (x : Word (Node I H)) : Word (Tags A) :=
  x.map coreLetter

abbrev markOut (A : Grid.Axis I H) (x : Word (Node I (Graph.Copy A))) : Word (Tags A) :=
  x.map rimLetter

def gateAt (A : Grid.Axis I H) := gateWord (id : Tags A → Tags A)

def envelope (w : Word (Tags A)) := w.filter (fun a => countSide A a == 1)

theorem in_empty (x : Word (Node I H)) : envelope (markIn A x) = [] := by
  induction x <;> simp_all [markIn,envelope,coreLetter,countSide]

theorem out_empty (x : Word (Node I (Graph.Copy A))) : envelope (markOut A x) = [] := by
  induction x <;> simp_all [markOut,envelope,rimLetter,countSide]

theorem append_trace (x y : Word (Tags A)) :
    envelope (x ++ y) = envelope x ++ envelope y := List.filter_append x y

theorem in_trace (x : Word (Node I H)) (D) :
    envelope (markIn A x ++ [innerExit A D]) = [innerExit A D] := by
  rw [append_trace,in_empty]
  rfl

theorem out_trace (x : Word (Node I (Graph.Copy A))) (D) :
    envelope (markOut A x ++ [outerExit A D]) = [outerExit A D] := by
  rw [append_trace,out_empty]
  rfl

theorem gate_trace (x : Word (Node I (Graph.Copy A))) (y : Word (Node I H)) :
    envelope (gateAt A x y) = [transferTag A] := by
  change envelope (markOut A x ++ transferTag A :: markIn A y) = _
  rw [append_trace,out_empty,List.nil_append]
  change transferTag A :: envelope (markIn A y) = _
  rw [in_empty]

theorem in_inj : Function.Injective (markIn A) :=
  List.map_injective_iff.mpr (fun _ _ h => vertexPhase.injective (Sum.inl.inj h))

theorem out_inj : Function.Injective (markOut A) :=
  List.map_injective_iff.mpr (fun _ _ h => vertexPhase.injective (Sum.inl.inj (Sum.inr.inj h)))

theorem apart {x : Word (Node I H)} {y : Word (Node I (Graph.Copy A))}
    (e : markIn A x = markOut A y) : x = [] ∧ y = [] := by
  cases x <;> cases y <;> first | exact ⟨rfl,rfl⟩ | cases e

variable (L : Represents A v) (d : Bool) (hn : 2 ≤ n) (hl : RigidFirst A)

local notation "cb" => L.numbering (zone d)
local notation "rb" => L.outer.numbering Zone.outer

def ins (p : Bool) :=
  (cb).language (if p then Lift.Cycle.Numbering.left (innerOrders A hn hl)
    else Lift.Cycle.Numbering.right (innerOrders A hn hl))

def outs (p : Bool) :=
  (rb).language (if p then Lift.Cycle.Numbering.left (outerOrders A)
    else Lift.Cycle.Numbering.right (outerOrders A))

def gates (p : Bool) :=
  if p then leftPart L d (id : Tags A → Tags A) else rightPart L d id

def probeIn (D : Set (Phase I H)) (h : Phase.Probe (Graph.inc A) D) :=
  ((inner_delays hn hl).probe h).Q (cb)

def probeOut (D : Set (Phase I (Graph.Copy A))) (h : Phase.Probe (Graph.inc (outerAxis A)) D) :=
  ((outer_delays A).probe h).Q (rb)

def localPart (p : Bool) : Set (Word (Tags A)) :=
  (markIn A '' ins L d hn hl p) ∪ (markOut A '' outs L p) ∪ gates L d p ∪
  {z | p = false ∧ ∃ D h x, x ∈ probeIn L d hn hl D h ∧ markIn A x ++ [innerExit A D] = z} ∪
  {z | p = false ∧ ∃ D h x, x ∈ probeOut L D h ∧ markOut A x ++ [outerExit A D] = z}

theorem gates_trace (p : Bool) {x : Word (Tags A)}
    (h : x ∈ gates L d p) : envelope x = [transferTag A] := by
  cases p
  · obtain ⟨u,w,_,rfl⟩ := h
    exact gate_trace _ _
  · obtain ⟨u,y,_,rfl⟩ := h
    exact gate_trace _ _

theorem local_empty (p : Bool) : [] ∈ localPart L d hn hl p := by
  refine Or.inl (Or.inl (Or.inl (Or.inl ⟨[],?_,rfl⟩)))
  cases p
  · exact (cb).right_empty _
  · exact (cb).left_empty _

theorem pure_local (p : Bool) {z : Word (Tags A)} (e : envelope z = []) :
    z ∈ localPart L d hn hl p ↔
      z ∈ markIn A '' ins L d hn hl p ∪ markOut A '' outs L p := by
  refine ⟨?_,fun h => Or.inl (Or.inl (Or.inl h))⟩
  rintro (((h|g)|⟨_,D,_,x,_,rfl⟩)|⟨_,D,_,x,_,rfl⟩)
  · exact h
  · rw [gates_trace L d p g] at e; cases e
  · rw [in_trace] at e; cases e
  · rw [out_trace] at e; cases e

theorem in_local (p : Bool) (x : Word (Node I H)) :
    markIn A x ∈ localPart L d hn hl p ↔ x ∈ ins L d hn hl p := by
  rw [pure_local L d hn hl p (in_empty x)]
  constructor
  · rintro (⟨u,h,e⟩ | ⟨y,_,e⟩)
    · exact in_inj e ▸ h
    · obtain ⟨rfl,_⟩ := apart e.symm
      cases p
      · exact (cb).right_empty _
      · exact (cb).left_empty _
  · exact fun h => Or.inl ⟨x,h,rfl⟩

theorem out_local (p : Bool) (x : Word (Node I (Graph.Copy A))) :
    markOut A x ∈ localPart L d hn hl p ↔ x ∈ outs L p := by
  rw [pure_local L d hn hl p (out_empty x)]
  constructor
  · rintro (⟨u,_,e⟩ | ⟨y,h,e⟩)
    · obtain ⟨_,rfl⟩ := apart e
      cases p
      · exact (rb).right_empty _
      · exact (rb).left_empty _
    · exact out_inj e ▸ h
  · exact fun h => Or.inr ⟨x,h,rfl⟩

theorem gate_local (p : Bool) (x : Word (Node I (Graph.Copy A))) (y : Word (Node I H)) :
    gateAt A x y ∈ localPart L d hn hl p ↔ gateAt A x y ∈ gates L d p := by
  refine ⟨?_,fun h => Or.inl (Or.inl (Or.inr h))⟩
  rintro ((((⟨u,_,e⟩|⟨u,_,e⟩)|g)|⟨_,_,_,_,_,e⟩)|⟨_,_,_,_,_,e⟩)
  · have a := congrArg envelope e; rw [in_empty,gate_trace] at a; cases a
  · have a := congrArg envelope e; rw [out_empty,gate_trace] at a; cases a
  · exact g
  · have a := congrArg envelope e; rw [in_trace,gate_trace] at a; cases a
  · have a := congrArg envelope e; rw [out_trace,gate_trace] at a; cases a

theorem exitIn_local (p : Bool) (x : Word (Node I H)) (D) :
    markIn A x ++ [innerExit A D] ∈ localPart L d hn hl p ↔
      p = false ∧ ∃ h, x ∈ probeIn L d hn hl D h := by
  refine ⟨?_,fun ⟨hp,h,hx⟩ => Or.inl (Or.inr ⟨hp,D,h,x,hx,rfl⟩)⟩
  rintro ((((⟨u,_,e⟩|⟨u,_,e⟩)|g)|⟨hp,T,h,u,hu,e⟩)|⟨hp,T,h,u,hu,e⟩)
  · have a := congrArg envelope e; rw [in_empty,in_trace] at a; cases a
  · have a := congrArg envelope e; rw [out_empty,in_trace] at a; cases a
  · have a := gates_trace L d p g; rw [in_trace] at a; cases a
  · have a := congrArg envelope e
    rw [in_trace,in_trace] at a
    have et : T = D := by simpa [innerExit,outerExit] using a
    subst T
    have ex := in_inj (List.append_cancel_right e)
    exact ⟨hp,h,ex ▸ hu⟩
  · have a := congrArg envelope e; rw [out_trace,in_trace] at a; cases a

theorem exitOut_local (p : Bool) (x : Word (Node I (Graph.Copy A))) (D) :
    markOut A x ++ [outerExit A D] ∈ localPart L d hn hl p ↔
      p = false ∧ ∃ h, x ∈ probeOut L D h := by
  refine ⟨?_,fun ⟨hp,h,hx⟩ => Or.inr ⟨hp,D,h,x,hx,rfl⟩⟩
  rintro ((((⟨u,_,e⟩|⟨u,_,e⟩)|g)|⟨hp,T,h,u,hu,e⟩)|⟨hp,T,h,u,hu,e⟩)
  · have a := congrArg envelope e; rw [in_empty,out_trace] at a; cases a
  · have a := congrArg envelope e; rw [out_empty,out_trace] at a; cases a
  · have a := gates_trace L d p g; rw [out_trace] at a; cases a
  · have a := congrArg envelope e; rw [in_trace,out_trace] at a; cases a
  · have a := congrArg envelope e
    rw [out_trace,out_trace] at a
    have et : T = D := by simpa [innerExit,outerExit] using a
    subst T
    have ex := out_inj (List.append_cancel_right e)
    exact ⟨hp,h,ex ▸ hu⟩

theorem envelope_size (z : Word (Tags A)) :
    (envelope z).length = (z.map (countSide A)).sum := by
  induction z with
  | nil => rfl
  | cons a z ih =>
    change (List.filter _ _).length = _ at ih
    rcases a with (a|a|a|a|a|a) <;> simp [envelope,countSide,Nat.add_comm] at * <;> exact ih

theorem shape {z : Word (Tags A)} {p : Bool} (h : z ∈ localPart L d hn hl p) :
    envelope z = [] ∨ envelope z = [transferTag A] ∨
    (∃ D, envelope z = [innerExit A D]) ∨ ∃ D, envelope z = [outerExit A D] := by
  rcases h with ((((⟨u,_,rfl⟩|⟨u,_,rfl⟩)|g)|⟨_,D,_,_,_,rfl⟩)|⟨_,D,_,_,_,rfl⟩)
  · exact .inl (in_empty _)
  · exact .inl (out_empty _)
  · exact .inr (.inl (gates_trace L d p g))
  · exact .inr (.inr (.inl ⟨D,in_trace _ _⟩))
  · exact .inr (.inr (.inr ⟨D,out_trace _ _⟩))

theorem excludes {z : Word (Tags A)} {p : Bool} (h : z ∈ localPart L d hn hl p)
    (k i) : entryTag A k i ∉ z := by
  intro hi
  have he : entryTag A k i ∈ envelope z := List.mem_filter.mpr ⟨hi,rfl⟩
  rcases shape L d hn hl h with e|e|⟨D,e⟩|⟨D,e⟩ <;>
    simp [e,entryTag,transferTag,innerExit,outerExit] at he

theorem small {z : Word (Tags A)} {p : Bool} (h : z ∈ localPart L d hn hl p) :
    (z.map (countSide A)).sum ≤ 1 := by
  rw [← envelope_size]
  rcases shape L d hn hl h with e|e|⟨D,e⟩|⟨D,e⟩ <;> simp [e]

private theorem exits_finite {X Y E : Type} [Finite X] (g : Y → Word E) (t : X → E)
    {V : X → Prop} (f : ∀ x, V x → Set Y) (hf : ∀ x h, (f x h).Finite)
    (p : Bool) :
    Set.Finite {z | p = false ∧ ∃ x h y, y ∈ f x h ∧ g y ++ [t x] = z} := by
  refine (Set.finite_iUnion (fun x : {x // V x} =>
    (hf x.1 x.2).image (fun y => g y ++ [t x.1]))).subset ?_
  rintro z ⟨_,x,h,y,hy,rfl⟩
  exact Set.mem_iUnion.mpr ⟨⟨x,h⟩,y,hy,rfl⟩

variable [Fintype (Node I (Graph.Copy A))] [Fintype (Column (outerOrders A))]

theorem local_finite (p : Bool) : (localPart L d hn hl p).Finite := by
  let _ : Finite (Node I H) := (cb).vertex_finite
  let _ : Finite (Phase I H) := Finite.of_surjective _ vertexPhase.surjective
  let _ : Finite (Phase I (Graph.Copy A)) := Finite.of_surjective _ vertexPhase.surjective
  refine Set.Finite.union (Set.Finite.union (Set.Finite.union (Set.Finite.union
    (Set.Finite.image _ ?_) (Set.Finite.image _ ?_)) ?_)
    (exits_finite _ _ (probeIn L d hn hl) (fun D h =>
      ((inner_delays hn hl).probe h).finiteQ _) p))
    (exits_finite _ _ (probeOut L) (fun D h => ((outer_delays A).probe h).finiteQ _) p)
  · cases p
    · exact (cb).right_finite _
    · exact (cb).left_finite _
  · cases p
    · exact (rb).right_finite _
    · exact (rb).left_finite _
  · cases p
    · exact (finite_parts L d id hn hl).2
    · exact (finite_parts L d id hn hl).1

end CodeCompletion.GraphCode.Network
