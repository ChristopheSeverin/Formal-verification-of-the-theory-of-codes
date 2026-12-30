module

public import CodeCompletion.GraphNetworkValidityForms

/-! # The initial and final places of a spanning word

The opposite wing can supply an arbitrary tail, since the assumed
connector always supplies a first letter when the wing itself is empty.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Network

open Reading Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes Continuation
open Lift (Place)
open Lift.Cycle.Numbering (arc_nil)

variable {I H J G E : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {v w : View}

def Wing.phase : Wing A → Lift.Phase
  | .plain u _ => u.phase
  | .turn u _ _ => u.phase

def Form.src : Form A B → Place
  | .probeL x _ | .both x _ => .left x.phase
  | .probeR _ _ => .source

def Form.dst : Form A B → Place
  | .probeR y _ | .both _ y => .right y.phase
  | .probeL _ _ => .sink

private theorem leg_initial (L : Represents A v) (d : Bool) (x : Wing A)
    (f : Tags A → E) (loc : E → Place)
    (hf : ∀ a, loc (f a) = initial L d a)
    (e : E) (he : loc e = located d .origin) (tail : Word E)
    {i : E} (h : ((leg L d x).map f ++ e :: tail).head? = some i) :
    loc i = located d x.phase := by
  cases x with
  | plain u k =>
    have run := (L.numbering (zone d)).run_arc u .origin k
    rw [leg,markIn] at h
    cases ex : (L.numbering (zone d)).arc u .origin k with
    | nil =>
      obtain ⟨rfl,_⟩ := arc_nil ex
      rw [ex] at h
      have ei : e = i := Option.some.inj h
      subst i
      exact he
    | cons a xs =>
      rw [ex] at h run
      obtain rfl := (run.head (i := a) rfl).symm
      have ei : f (coreLetter a) = i := Option.some.inj h
      rw [← ei,hf]
      cases d <;> simp [initial,Defects.endpointsOnSide,coreLetter,located,Wing.phase]
  | turn u k t =>
    have run := (L.outer.numbering .outer).run_arc u .origin k
    rw [leg,gateAt,gateWord] at h
    cases ex : (L.outer.numbering .outer).arc u .origin k with
    | nil =>
      obtain ⟨rfl,_⟩ := arc_nil ex
      rw [ex] at h
      have ei : f (transferTag A) = i := Option.some.inj h
      rw [← ei,hf]
      cases d <;> rfl
    | cons a xs =>
      rw [ex] at h run
      obtain rfl := (run.head (i := a) rfl).symm
      have ei : f (rimLetter a) = i := Option.some.inj h
      rw [← ei,hf]
      cases d <;> simp [initial,Defects.endpointsOnSide,rimLetter,located,Wing.phase]

variable (L : Represents A v) (R : Represents B w)

theorem spell_src {s : Form A B} {i : Alphabet A B}
    (h : (spell L R s).head? = some i) : (Defects.endpoints L R i).1 = s.src := by
  cases s with
  | probeL x D =>
    rw [spell,tipped,List.map_append,List.map_singleton] at h
    exact leg_initial L true x (west A B) (Prod.fst ∘ Defects.endpoints L R)
      (fun _ => rfl) _ rfl [] h
  | probeR y D =>
    rw [spell,orient,tipped,List.map_append,List.map_singleton,List.reverse_append] at h
    have e : east A B (innerExit B D) = i := Option.some.inj h
    subst i
    rfl
  | both x y =>
    exact leg_initial L true x (west A B) (Prod.fst ∘ Defects.endpoints L R)
      (fun _ => rfl) (cross A B) rfl (orient A B (leg R false y)) h

theorem spell_dst {s : Form A B} {i : Alphabet A B}
    (h : (spell L R s).getLast? = some i) : (Defects.endpoints L R i).2 = s.dst := by
  cases s with
  | probeL x D =>
    rw [spell,tipped,List.map_append,List.map_singleton] at h
    have e : west A B (innerExit A D) = i := by simpa using h
    subst i
    rfl
  | probeR y D =>
    rw [spell,orient,tipped,List.map_append,List.map_singleton,List.getLast?_reverse] at h
    exact leg_initial R false y (east A B) (Prod.snd ∘ Defects.endpoints L R)
      (fun _ => rfl) _ rfl [] h
  | both x y =>
    rw [← List.head?_reverse,spell,passage,orient,List.reverse_append,List.reverse_cons,
      List.reverse_reverse,List.append_assoc,List.singleton_append] at h
    exact leg_initial R false y (east A B) (Prod.snd ∘ Defects.endpoints L R)
      (fun _ => rfl) (cross A B) rfl _ h

end CodeCompletion.GraphCode.Network
