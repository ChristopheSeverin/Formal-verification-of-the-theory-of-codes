module

public import CodeCompletion.GraphNames
public import CodeCompletion.GraphArcs

/-! # Compiling contacts and pinned origins -/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode

open Reading Phase Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes

variable {I H J G : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {v w : View}

abbrev Crossing := Point × ℕ × Point
abbrev PinList := List (ℕ × ℕ)

def nine : List (ℕ × ℕ × ℕ) :=
  [(7,0,4),(6,0,5),(8,0,4),(5,0,7),(4,0,6),(5,1,8),(7,0,8),(8,0,6),(8,0,8)]

def contacts (x y : ℕ) : List Crossing :=
  nine.map fun t => ((t.1,x),t.2.1,(t.2.2,y))

def crossList (v w : View) (pins : PinList) : List Crossing :=
  (v.1.flatMap fun i => w.1.flatMap fun j => contacts i j) ++
    pins.map fun p => ((1,p.1),0,(1,p.2))

theorem contacts_prim : Primrec₂ contacts :=
  Primrec.list_map (.const _)
    (((Primrec.fst.comp .snd).pair (Primrec.fst.comp .fst)).pair
      ((Primrec.fst.comp (Primrec.snd.comp .snd)).pair
        ((Primrec.snd.comp (Primrec.snd.comp .snd)).pair (Primrec.snd.comp .fst)))).to₂

theorem crossing_prim {X : Type} [Primcodable X] {u v : X → View} {ps : X → PinList}
    (hu : Primrec u) (hv : Primrec v) (hp : Primrec ps) :
    Primrec fun i => crossList (u i) (v i) (ps i) :=
  Primrec.list_append.comp
    (Primrec.list_flatMap (Primrec.fst.comp hu)
      (Primrec.list_flatMap (Primrec.fst.comp (hv.comp .fst))
        (contacts_prim.comp (Primrec.snd.comp .fst) .snd).to₂).to₂)
    (Primrec.list_map hp (((Primrec.const 1).pair (Primrec.fst.comp .snd)).pair
      ((Primrec.const 0).pair ((Primrec.const 1).pair (Primrec.snd.comp .snd)))).to₂)

theorem contact_iff (L : Represents A v) (R : Represents B w) (i : I) (j : J) (p : Crossing) :
    p ∈ contacts (L.row i) (R.row j) ↔
      ∃ (r : Phase I H) (d : ℕ) (s : Phase J G), Contact i j r d s ∧
        (point L r,d,point R s) = p := by
  constructor
  · intro h
    simp [contacts,nine] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,_,_,.ca,rfl⟩
    · exact ⟨_,_,_,.fb,rfl⟩
    · exact ⟨_,_,_,.za,rfl⟩
    · exact ⟨_,_,_,.bc,rfl⟩
    · exact ⟨_,_,_,.af,rfl⟩
    · exact ⟨_,_,_,.bz,rfl⟩
    · exact ⟨_,_,_,.cz,rfl⟩
    · exact ⟨_,_,_,.zf,rfl⟩
    · exact ⟨_,_,_,.zz,rfl⟩
  · rintro ⟨r,d,s,h,rfl⟩
    cases h <;> simp [point,contacts,nine]

def Describes (L : Represents A v) (R : Represents B w) (p : H → G → Prop)
    (pins : PinList) : Prop :=
  ∀ t, t ∈ pins ↔ ∃ h g, p h g ∧ (L.sig h,R.sig g) = t

theorem crosses {L : Represents A v} {R : Represents B w} {p : H → G → Prop}
    {pins : PinList} (hp : Describes L R p pins) (t : Crossing) :
    t ∈ crossList v w pins ↔
      (∃ i j r d s, Contact i j r d s ∧ (point L r,d,point R s) = t) ∨
      ∃ h g, p h g ∧ (point L (.signal h),0,point R (.signal g)) = t := by
  simp only [crossList,List.mem_append,List.mem_flatMap,List.mem_map]
  apply or_congr
  · constructor
    · rintro ⟨x,hx,y,hy,ht⟩
      obtain ⟨i,rfl⟩ := (L.rows _).mp hx
      obtain ⟨j,rfl⟩ := (R.rows _).mp hy
      exact ⟨i,j,(contact_iff L R i j t).mp ht⟩
    · rintro ⟨i,j,h⟩
      exact ⟨_,(L.rows _).mpr ⟨i,rfl⟩,_,(R.rows _).mpr ⟨j,rfl⟩,(contact_iff L R i j t).mpr h⟩
  · constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨b,c,h,rfl⟩ := (hp _).mp ha
      exact ⟨b,c,h,rfl⟩
    · rintro ⟨b,c,h,rfl⟩
      exact ⟨_,(hp _).mpr ⟨b,c,h,rfl⟩,rfl⟩

end CodeCompletion.GraphCode
