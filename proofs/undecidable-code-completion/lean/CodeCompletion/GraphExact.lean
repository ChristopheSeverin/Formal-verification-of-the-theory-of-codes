module

public import CodeCompletion.GraphLocal

/-! # Exact agreement with the binary graph prescriptions -/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode

open Reading Phase Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes

variable {I H J G : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {v w : View}
  {p : H → G → Prop} {ps : PinList}
  (L : Represents A v) (R : Represents B w) (a : Separated A) (b : Separated B)

def center := text [0]

theorem text_contact (r : Phase I H) (d : ℕ) (s : Phase J G) :
    text (contact (inner true v) (core true v) (inner false w) (core false w)
      (point L r) d (point R s) 0 [0]) =
    (layout true L a).inner.spelled.contact (layout false R b).inner.spelled r d s 0 center :=
  (L.listing (zone true)).text_contact _ (core_length true v) (R.listing (zone false))
    _ (core_length false w) r d s 0 [0]

theorem text_pin (h : H) (g : G) :
    text (contact (inner true v) (core true v) (inner false w) (core false w)
      (point L (.signal h)) 0 (point R (.signal g)) 0 [0]) =
    (layout true L a).inner.spelled.last (.signal h) ++ center ++
      ((layout false R b).inner.spelled.last (.signal g)).reverse := by
  rw [text_contact L R a b]
  simp [Turn.contact,Turn.tail]

theorem prescriptions (hp : Describes L R p ps) (u : List Bool) :
    Occurs (both (localPaths true v) (localPaths false w) (middle v w ps)) u ↔
      Graph.Required (layout true L a).labels (layout false R b).labels center p u := by
  rw [both,occurs_append,occurs_append,local_iff true L a]
  have rev : Occurs ((localPaths false w).map List.reverse) u ↔
      (layout false R b).labels.Local u.reverse := by
    rw [← local_iff false R b, occurs_map]
    simp only [Occurs,text_rev,List.reverse_eq_iff]
  rw [rev,middle,occurs_map]
  constructor
  · rintro ((h|h)|⟨t,ht,rfl⟩)
    · exact .left _ h
    · simpa using (show Graph.Required (layout true L a).labels
        (layout false R b).labels center p u.reverse.reverse from .right _ h)
    · rcases (crosses hp t).mp ht with ⟨i,j,r,d,s,h,rfl⟩ | ⟨h,g,hp',rfl⟩
      · dsimp only
        rw [text_contact L R a b]
        exact .contact i j r d s h
      · dsimp only
        rw [text_pin L R a b]
        exact .pin h g hp'
  · intro hm
    cases hm with
    | left u h => exact .inl (.inl h)
    | right u h => exact .inl (.inr (by simpa using h))
    | contact i j r d s h =>
      exact .inr ⟨_,(crosses hp _).mpr (.inl ⟨i,j,r,d,s,h,rfl⟩),text_contact L R a b r d s⟩
    | pin h g h' =>
      exact .inr ⟨_,(crosses hp _).mpr (.inr ⟨h,g,h',rfl⟩),text_pin L R a b h g⟩

end CodeCompletion.GraphCode
