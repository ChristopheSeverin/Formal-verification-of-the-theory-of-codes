module

public import CodeCompletion.GraphNetworkPaths

/-! # Paths containing at least two connectors

In one of the two orientations they start on an outer cycle and leave
it through a transfer. The whole inner gap consists of complete turns.
The second connector is either an exit probe or the central edge. In
the latter case at most one more transfer can occur.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Network

open Reading Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes
open Continuation (coreLetter rimLetter)
open Lift (Good poly mirror)
open Lift.Cycle.Numbering (Column)

variable {I H J G E : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {v w : View}
    {L : Represents A v} {R : Represents B w} {n : ℕ}

abbrev toOrigin (L : Represents A v) (f : Tags A → E) (u : Node I (Graph.Copy A)) (k : ℕ) :=
  ((L.outer.numbering .outer).arc u .origin k).map (f ∘ rimLetter)

abbrev through (d : Bool) (L : Represents A v) (f : Tags A → E) (k : ℕ) :=
  ((L.numbering (zone d)).arc .origin .origin k).map (f ∘ coreLetter)

inductive Exit (f : Tags A → E) (d : Bool) (R : Represents B w)
    (g : Tags B → E) (c : E) : E → Word E → Prop
  | probe {D} (valid : Phase.Probe (Graph.inc A) D) :
      Exit f d R g c (f (coreEnd A D)) []
  | center (u : Node J G) (k : ℕ) :
      Exit f d R g c c (((R.numbering (zone d)).arc u .origin k).map (g ∘ coreLetter)).reverse
  | both (u : Node J (Graph.Copy B)) (k t : ℕ) :
      Exit f d R g c c
        (toOrigin R g u k ++ g (transferTag B) :: through d R g t).reverse

def Many (d : Bool) (L : Represents A v) (f : Tags A → E) (b : Bool) (R : Represents B w)
    (g : Tags B → E) (c : E) (s : Word E) : Prop :=
  ∃ u k t z y, Exit f b R g c z y ∧
    s = toOrigin L f u k ++ f (transferTag A) :: (through d L f t ++ z :: y)

variable {p q : Option (Port A)} {x : Word (Tags A)} {f : Tags A → E} {g : Tags B → E}
    {d b : Bool} {c : E}

private theorem of_leg (h : Leg d L p q x) (le : 2 ≤ sideCost A x) :
    Many d L f b R g c (x.map f) := by
  cases h with
  | core _ | rim _ | probe _ _ | rimProbe _ _ | gate _ _ => simp at le
  | isolated a _ _ =>
    rcases a with _|_|_|_|_|_ <;> simp [countSide] at le
  | @gateProbe u i j D pre post valid =>
    obtain ⟨k,rfl⟩ := pre.as_arc
    obtain ⟨t,rfl⟩ := post.as_arc
    refine ⟨u,k,t,_,_,.probe valid,?_⟩
    rw [List.map_append,List.map_cons,List.map_append,List.map_singleton,outerWord,
      innerWord,List.map_map,List.map_map]

private theorem at_center {r : Option (Port B)} {y : Word (Tags B)}
    (right : Leg b R r (some (.inl .origin)) y) :
    Exit f b R g c c (y.map g).reverse := by
  cases right with
  | @core u _ x run =>
    obtain ⟨k,rfl⟩ := run.as_arc
    rw [innerWord,List.map_map]
    exact .center u k
  | @gate u x _ t pre post =>
    obtain ⟨k,rfl⟩ := pre.as_arc
    obtain ⟨j,rfl⟩ := post.as_arc
    rw [List.map_append,List.map_cons,outerWord,innerWord,List.map_map,List.map_map]
    exact .both u k j

private theorem of_middle {r : Option (Port B)} {y : Word (Tags B)}
    {u : Node I (Graph.Copy A)} {i : Word (Node I (Graph.Copy A))} {j : Word (Node I H)}
    (pre : (L.outer.numbering .outer).Runs u i .origin)
    (post : (L.numbering (zone d)).Runs .origin j .origin)
    (right : Leg b R r (some (.inl .origin)) y) :
    Many d L f b R g c
      ((outerWord A i ++ transferTag A :: innerWord A j).map f ++ c :: (y.map g).reverse) := by
  obtain ⟨k,rfl⟩ := pre.as_arc
  obtain ⟨t,rfl⟩ := post.as_arc
  refine ⟨u,k,t,_,_,at_center right,?_⟩
  rw [List.map_append,List.map_cons,outerWord,innerWord,List.map_map,List.map_map,
    List.append_assoc,List.cons_append]

theorem high {z : Word (Alphabet A B)} (path : z.IsChain (compose L R)) (no : noEntry z)
    (le : 2 ≤ degree z) :
    Many true L (west A B) false R (east A B) (cross A B) z ∨
    Many false R (east A B) true L (west A B) (cross A B) z.reverse := by
  cases classify path no with
  | left leg =>
    rw [degree_west] at le
    exact .inl (of_leg leg le)
  | right leg =>
    rw [degree_east] at le
    rw [List.reverse_reverse]
    exact .inr (of_leg leg le)
  | middle left right =>
    rw [degree_middle] at le
    cases left with
    | gate pre post => exact .inl (of_middle pre post right)
    | core run =>
      cases right with
      | core _ => simp at le
      | gate pre post =>
        right
        rw [List.reverse_append,List.reverse_cons,List.reverse_reverse,List.append_assoc,
          List.singleton_append]
        exact of_middle pre post (.core run)

end CodeCompletion.GraphCode.Network
