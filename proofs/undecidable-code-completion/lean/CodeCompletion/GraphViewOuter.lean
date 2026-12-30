module

public import CodeCompletion.GraphView
public import CodeCompletion.ReadingGraphWords
public import CodeCompletion.Compiler

/-! # The exposed copies of an axis

An outer signal is named by the pair of its inner signal and its variant.
Taking these pairs directly from the incidence list omits unused variants
without testing for their existence separately.
-/

@[expose] public section
namespace CodeCompletion.GraphCode

open Reading.Graph

variable {I H : Type} {A : Grid.Axis I H} {v : View}

/-- Each incident signal determines a single exposed copy. -/
def exposeAt (A : Grid.Axis I H) (i : I) : ↥(A.row i) ↪ Copy A where
  toFun h := ⟨(h.val,A.variant i h.val), i,h.property,rfl⟩
  inj' _ _ e := Subtype.ext (congrArg (fun w : Copy A => w.val.1) e)

def outerAxis (A : Grid.Axis I H) : Grid.Axis I (Copy A) where
  row i := (A.row i).attach.map (exposeAt A i)
  variant _ w := w.val.2
  rigid _ := True

theorem mem_outerAxis (A : Grid.Axis I H) (i : I) (w : Copy A) :
    w ∈ (outerAxis A).row i ↔ exposed A i w := by
  constructor
  · intro hm
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hm
    exact ⟨a.property,rfl⟩
  · rintro ⟨ha,he⟩
    exact Finset.mem_map.mpr ⟨⟨w.val.1,ha⟩, Finset.mem_attach _ _,Subtype.ext (Prod.ext rfl he)⟩

def copyId (h : ℕ) (s : Bool) := Encodable.encode (h,s)

def copyIds (v : View) := v.2.2.1.map fun p => copyId p.2.1 p.2.2

def outerView (v : View) : View :=
  (v.1,copyIds v,
    v.2.2.1.map (fun p => (p.1,copyId p.2.1 p.2.2,p.2.2)), copyIds v)

theorem copyId_prim : Primrec₂ copyId := Primrec.encode

theorem copyIds_prim : Primrec copyIds := by
  have he : Primrec (fun v : View => v.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp .snd)
  exact Primrec.list_map he (Primrec.encode.comp (Primrec.snd.comp .snd)).to₂

theorem outerView_prim : Primrec outerView := by
  have he : Primrec (fun v : View => v.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp .snd)
  have f : Primrec (fun p : ℕ × ℕ × Bool => (p.1,copyId p.2.1 p.2.2,p.2.2)) :=
    Primrec.fst.pair ((Primrec.encode.comp .snd).pair (Primrec.snd.comp .snd))
  exact Primrec.fst.pair (copyIds_prim.pair
    ((Primrec.list_map he (f.comp .snd).to₂).pair copyIds_prim))

namespace Represents

variable (R : Represents A v)

def copy (w : Copy A) := copyId (R.sig w.val.1) w.val.2

theorem copy_inj : Function.Injective R.copy := by
  intro w z e
  obtain ⟨a,b⟩ := Prod.mk.inj (Encodable.encode_injective e)
  exact Subtype.ext (Prod.ext (R.sig_inj a) b)

theorem copies (x : ℕ) : x ∈ copyIds v ↔ ∃ w : Copy A, R.copy w = x := by
  rw [copyIds,List.mem_map]
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨i,h,ha,rfl⟩ := (R.inc p).mp hp
    exact ⟨exposeAt A i ⟨h,ha⟩,rfl⟩
  · rintro ⟨⟨⟨h,s⟩,i,ha,hv⟩,rfl⟩
    change A.variant i h = s at hv
    subst s
    exact ⟨_,(R.inc _).mpr ⟨i,h,ha,rfl⟩,rfl⟩

def outer : Represents (outerAxis A) (outerView v) where
  row := R.row
  sig := R.copy
  row_inj := R.row_inj
  sig_inj := R.copy_inj
  rows := R.rows
  signals := R.copies
  inc p := by
    change p ∈ v.2.2.1.map (fun t => (t.1,copyId t.2.1 t.2.2,t.2.2)) ↔ _
    rw [List.mem_map]
    constructor
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨i,h,ha,rfl⟩ := (R.inc t).mp ht
      exact ⟨i,exposeAt A i ⟨h,ha⟩,(mem_outerAxis _ _ _).mpr ⟨ha,rfl⟩,rfl⟩
    · rintro ⟨i,w,hw,rfl⟩
      obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hw
      exact ⟨_,(R.inc _).mpr ⟨i,a.val,a.property,rfl⟩,rfl⟩
  rigid x := by
    change x ∈ copyIds v ↔ ∃ w, True ∧ R.copy w = x
    simp only [true_and,R.copies]

@[simp] theorem outer_row (i : I) : R.outer.row i = R.row i := rfl
@[simp] theorem outer_sig (w : Copy A) :
    R.outer.sig w = Encodable.encode (R.sig w.val.1,w.val.2) := rfl

end Represents
end CodeCompletion.GraphCode
