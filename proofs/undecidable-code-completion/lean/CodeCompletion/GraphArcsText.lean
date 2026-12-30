module

public import CodeCompletion.GraphArcs
public import CodeCompletion.GraphNames

/-! # Spelling the paths of an effective phase table

The packed plan records zero-based names. The wheel used by the reading
argument takes their positive successors. Each phase boundary commutes
with this change of alphabet, including the cut in a shortest arc.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode

open Reading Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes

variable {I H J G : Type} {A : Grid.Axis I H} {v : View}

theorem Represents.listing (h : Represents A v) (s : Zone) :
    Listing (point h) (phases s v) :=
  ⟨phases_nodup h s,mem_phases h s,point_inj h,rfl,rfl⟩

namespace Listing

variable {name : Phase I H → Point} {ps : List Point} (L : Listing name ps)
  (es : List ℕ) (len : es.length = ps.length)

/-- Wheel obtained by the zero-based numbering convention for packed plans. -/
def textWheel : Graph.Wheel I H :=
  L.wheel (es.map Nat.succ) (by rw [List.length_map,len])

theorem textWheel_edges : (L.textWheel es len).edges = es.map Nat.succ := rfl

theorem textWheel_pos (r : Phase I H) :
    ((L.textWheel es len).pos r).val = ps.idxOf (name r) := rfl

/-- Recover the name assigned to a phase from its outgoing edge. -/
theorem textWheel_get (label : Point → ℕ) (r : Phase I H) :
    let W := L.textWheel (ps.map label) (List.length_map label)
    W.edges.get (W.pos r) = (label (name r)).succ := by
  dsimp only
  simp only [List.get_eq_getElem,textWheel_edges,List.getElem_map]
  change (label (ps[ps.idxOf (name r)]'(L.index_lt r))).succ = _
  rw [List.getElem_idxOf (L.index_lt r)]

theorem text_word : text es = (L.textWheel es len).spelled.word := rfl

theorem text_front (r : Phase I H) :
    text (front ps es (name r)) = (L.textWheel es len).spelled.first r := by
  simp only [text,front,List.map_take]
  rfl

theorem text_back (r : Phase I H) :
    text (back ps es (name r)) = (L.textWheel es len).spelled.last r := by
  simp only [text,back,List.map_drop]
  rfl

theorem text_exit (r : Phase I H) :
    text (exit ps es (name r)) = Graph.exitArc (L.textWheel es len).spelled r := by
  unfold textWheel text
  rw [← L.encode_exit]
  unfold exit
  split <;> simp [back]

theorem text_arc (s r : Phase I H) :
    text (arc ps es (name s) (name r)) =
      Graph.arc (L.textWheel es len).spelled s r := by
  unfold textWheel text
  rw [← L.encode_arc]
  unfold arc
  split <;> simp [front,back]

theorem text_fullturn (r : Phase I H) :
    text (fullturn ps es (name r)) = (L.textWheel es len).spelled.atPhase r := by
  rw [fullturn,text_append,L.text_front es len,L.text_back es len]
  rfl

theorem text_enter (r : Phase I H) (d : ℕ) (x : List ℕ) :
    text (enter ps es (name r) d x) =
      (L.textWheel es len).spelled.enter r d (text x) := by
  rw [enter,text_append,text_append,text_power,L.text_front es len]
  rfl

theorem text_tail (r : Phase I H) (d : ℕ) :
    text (tail ps es (name r) d) = (L.textWheel es len).spelled.tail r d := by
  rw [tail,text_append,text_power,L.text_back es len]
  rfl

theorem text_leave (r : Phase I H) (d : ℕ) (x : List ℕ) :
    text (leave ps es (name r) d x) =
      (L.textWheel es len).spelled.leave r d (text x) := by
  rw [leave,text_append,L.text_tail es len]
  rfl

theorem text_contact {name' : Phase J G → Point} {qs : List Point}
    (R : Listing name' qs) (fs : List ℕ) (len' : fs.length = qs.length)
    (r : Phase I H) (d : ℕ) (s : Phase J G) (e : ℕ) (x : List ℕ) :
    text (contact ps es qs fs (name r) d (name' s) e x) =
      (L.textWheel es len).spelled.contact (R.textWheel fs len').spelled
        r d s e (text x) := by
  rw [contact,text_append,text_append,text_rev,L.text_tail es len,R.text_tail fs len']
  rfl

end Listing

end CodeCompletion.GraphCode
