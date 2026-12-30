module

public import CodeCompletion.ReadingGraphWords
public import Mathlib.Computability.Primrec.List

/-! # Constructing paths from a numbered list of phases

The functions on lists are total, even for malformed inputs. Primitivity
therefore requires no test for the validity of the numbering. When the
points enumerate the phases without repetition and the origin is first,
the spelling agrees with the cyclic graph used in the reading argument.
-/

@[expose] public section
namespace CodeCompletion.GraphCode

open Reading ThreeWordCodes

def front (ps : List (ℕ × ℕ)) (es : List ℕ) (r : ℕ × ℕ) : List ℕ :=
  es.take (ps.idxOf r)

def back (ps : List (ℕ × ℕ)) (es : List ℕ) (r : ℕ × ℕ) : List ℕ :=
  es.drop (ps.idxOf r)

/-- The shortest local path from a phase to the origin. -/
def exit (ps : List (ℕ × ℕ)) (es : List ℕ) (r : ℕ × ℕ) : List ℕ :=
  if r = (0,0) then [] else back ps es r

/-- The shortest path from s to r, with the empty path at equal endpoints. -/
def arc (ps : List (ℕ × ℕ)) (es : List ℕ) (s r : ℕ × ℕ) : List ℕ :=
  if ps.idxOf s ≤ ps.idxOf r then (front ps es r).drop (ps.idxOf s)
  else back ps es s ++ front ps es r

def fullturn (ps : List (ℕ × ℕ)) (es : List ℕ) (r : ℕ × ℕ) : List ℕ :=
  back ps es r ++ front ps es r

def enter (ps : List (ℕ × ℕ)) (es : List ℕ) (r : ℕ × ℕ) (d : ℕ)
    (x : List ℕ) : List ℕ :=
  x ++ wordPow es d ++ front ps es r

def tail (ps : List (ℕ × ℕ)) (es : List ℕ) (r : ℕ × ℕ) (d : ℕ) : List ℕ :=
  back ps es r ++ wordPow es d

def leave (ps : List (ℕ × ℕ)) (es : List ℕ) (r : ℕ × ℕ) (d : ℕ)
    (y : List ℕ) : List ℕ :=
  tail ps es r d ++ y

/-- The right half of a central path is reversed after computing its
tail in the right cycle's local orientation. -/
def contact (ps : List (ℕ × ℕ)) (es : List ℕ) (qs : List (ℕ × ℕ)) (fs : List ℕ)
    (r : ℕ × ℕ) (d : ℕ) (s : ℕ × ℕ) (e : ℕ) (x : List ℕ) : List ℕ :=
  tail ps es r d ++ x ++ (tail qs fs s e).reverse

section Effective

variable {X : Type} [Primcodable X]
  {ps qs : X → List (ℕ × ℕ)} {es fs x : X → List ℕ} {r s : X → ℕ × ℕ} {d e : X → ℕ}

theorem wordPow_prim {A : Type} [Primcodable A] :
    Primrec₂ (wordPow : List A → ℕ → List A) := by
  have rep : Primrec (fun z : List A × ℕ => List.replicate z.2 z.1) :=
    (Primrec.list_map (Primrec.list_range.comp .snd) (Primrec.fst.comp .fst).to₂).of_eq
      (fun z => by simp)
  exact (Primrec.list_flatten.comp rep).of_eq (fun z => pow_flatten z.1 z.2)

theorem front_prim (hp : Primrec ps) (he : Primrec es) (hr : Primrec r) :
    Primrec fun i => front (ps i) (es i) (r i) :=
  Primrec.list_take.comp (Primrec.list_idxOf.comp hr hp) he

theorem back_prim (hp : Primrec ps) (he : Primrec es) (hr : Primrec r) :
    Primrec fun i => back (ps i) (es i) (r i) :=
  Primrec.list_drop.comp (Primrec.list_idxOf.comp hr hp) he

theorem exit_prim (hp : Primrec ps) (he : Primrec es) (hr : Primrec r) :
    Primrec fun i => exit (ps i) (es i) (r i) :=
  Primrec.ite (Primrec.eq.comp hr (.const (0,0))) (.const []) (back_prim hp he hr)

theorem arc_prim (hp : Primrec ps) (he : Primrec es) (hs : Primrec s) (hr : Primrec r) :
    Primrec fun i => arc (ps i) (es i) (s i) (r i) :=
  Primrec.ite (Primrec.nat_le.comp (Primrec.list_idxOf.comp hs hp)
      (Primrec.list_idxOf.comp hr hp))
    (Primrec.list_drop.comp (Primrec.list_idxOf.comp hs hp) (front_prim hp he hr))
    (Primrec.list_append.comp (back_prim hp he hs) (front_prim hp he hr))

theorem fullturn_prim (hp : Primrec ps) (he : Primrec es) (hr : Primrec r) :
    Primrec fun i => fullturn (ps i) (es i) (r i) :=
  Primrec.list_append.comp (back_prim hp he hr) (front_prim hp he hr)

theorem enter_prim (hp : Primrec ps) (he : Primrec es) (hr : Primrec r) (hd : Primrec d)
    (hx : Primrec x) : Primrec fun i => enter (ps i) (es i) (r i) (d i) (x i) :=
  Primrec.list_append.comp (Primrec.list_append.comp hx (wordPow_prim.comp he hd))
    (front_prim hp he hr)

theorem tail_prim (hp : Primrec ps) (he : Primrec es) (hr : Primrec r) (hd : Primrec d) :
    Primrec fun i => tail (ps i) (es i) (r i) (d i) :=
  Primrec.list_append.comp (back_prim hp he hr) (wordPow_prim.comp he hd)

theorem leave_prim (hp : Primrec ps) (he : Primrec es) (hr : Primrec r) (hd : Primrec d)
    (hx : Primrec x) : Primrec fun i => leave (ps i) (es i) (r i) (d i) (x i) :=
  Primrec.list_append.comp (tail_prim hp he hr hd) hx

theorem contact_prim (hp : Primrec ps) (he : Primrec es) (hq : Primrec qs) (hf : Primrec fs)
    (hr : Primrec r) (hd : Primrec d) (hs : Primrec s) (h : Primrec e) (hx : Primrec x) :
    Primrec fun i => contact (ps i) (es i) (qs i) (fs i) (r i) (d i) (s i) (e i) (x i) :=
  Primrec.list_append.comp (Primrec.list_append.comp (tail_prim hp he hr hd) hx)
    (Primrec.list_reverse.comp (tail_prim hq hf hs h))

end Effective


variable {I H J G : Type}

/-- An enumeration of all the named phases with the origin first. -/
structure Listing (point : Phase I H → ℕ × ℕ) (ps : List (ℕ × ℕ)) : Prop where
  nodup : ps.Nodup
  mem : ∀ p, p ∈ ps ↔ ∃ r, point r = p
  inj : Function.Injective point
  origin : point .origin = (0,0)
  first : ps.head? = some (0,0)

theorem encode_power (a b : Bool) (x : List ℕ) (d : ℕ) :
    encode a b (wordPow x d) = wordPow (encode a b x) d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [wordPow_succ,wordPow_succ,encode_append,ih]

private theorem prefix_split (es : List ℕ) {n m : ℕ} (h : n ≤ m) :
    es.take n ++ (es.take m).drop n = es.take m := by
  have eq := List.take_append_drop n (es.take m)
  rwa [List.take_take,min_eq_left h] at eq

namespace Listing

variable {point : Phase I H → ℕ × ℕ} {ps : List (ℕ × ℕ)}
  (L : Listing point ps) (es : List ℕ) (len : es.length = ps.length)

include L in
theorem listed (r : Phase I H) : point r ∈ ps := (L.mem _).mpr ⟨r,rfl⟩

include L in
theorem index_lt (r : Phase I H) : ps.idxOf (point r) < ps.length :=
  List.idxOf_lt_length_iff.mpr (L.listed r)

/-- Pair each phase with the edge at the same index in the list. -/
noncomputable def position : Phase I H ≃ Fin es.length :=
  Equiv.ofBijective
    (fun r => ⟨ps.idxOf (point r),len.symm ▸ L.index_lt r⟩) (by
      constructor
      · intro r s e
        exact L.inj ((List.idxOf_inj (L.listed r)).mp (congrArg Fin.val e))
      · intro i
        have hi : i.val < ps.length := len ▸ i.isLt
        obtain ⟨r,hr⟩ := (L.mem _).mp (List.getElem_mem hi)
        exact ⟨r,Fin.ext (by
          change ps.idxOf (point r) = i.val
          rw [hr,L.nodup.idxOf_getElem _ hi])⟩)

include L in
theorem index_origin : ps.idxOf (point .origin) = 0 := by
  obtain ⟨tail,he⟩ := List.head?_eq_some_iff.mp L.first
  rw [L.origin,he,List.idxOf_cons_self]

/-- A wheel on the given edge numbers. Their uniqueness is unnecessary
for spelling paths, since every edge spelling has positive length. -/
noncomputable def wheel : Graph.Wheel I H where
  edges := es
  pos := L.position es len
  zero := L.index_origin

theorem wheel_edges : (L.wheel es len).edges = es := rfl

theorem wheel_pos (r : Phase I H) :
    ((L.wheel es len).pos r).val = ps.idxOf (point r) := rfl

theorem raw_front (r : Phase I H) :
    front ps es (point r) = (L.wheel es len).raw.first r := rfl

theorem raw_back (r : Phase I H) :
    back ps es (point r) = (L.wheel es len).raw.last r := rfl

theorem encode_front (r : Phase I H) :
    encode false true (front ps es (point r)) = (L.wheel es len).spelled.first r := rfl

theorem encode_back (r : Phase I H) :
    encode false true (back ps es (point r)) = (L.wheel es len).spelled.last r := rfl

theorem encode_exit (r : Phase I H) :
    encode false true (exit ps es (point r)) =
      Graph.exitArc (L.wheel es len).spelled r := by
  by_cases h : r = .origin
  · subst r
    rw [exit,L.origin,ite_eq_left rfl]
    rfl
  · have ne : point r ≠ (0,0) := fun e => h (L.inj (e.trans L.origin.symm))
    rw [exit,ite_eq_right ne,Graph.exitArc_of_ne h]
    rfl

theorem encode_fullturn (r : Phase I H) :
    encode false true (fullturn ps es (point r)) =
      (L.wheel es len).spelled.atPhase r := by
  rw [fullturn,encode_append]
  rfl

theorem encode_enter (r : Phase I H) (d : ℕ) (x : List ℕ) :
    encode false true (enter ps es (point r) d x) =
      (L.wheel es len).spelled.enter r d (encode false true x) := by
  rw [enter,encode_append,encode_append,encode_power]
  rfl

theorem encode_tail (r : Phase I H) (d : ℕ) :
    encode false true (tail ps es (point r) d) =
      (L.wheel es len).spelled.tail r d := by
  rw [tail,encode_append,encode_power]
  rfl

theorem encode_leave (r : Phase I H) (d : ℕ) (x : List ℕ) :
    encode false true (leave ps es (point r) d x) =
      (L.wheel es len).spelled.leave r d (encode false true x) := by
  rw [leave,encode_append,L.encode_tail es len]
  rfl


theorem front_split (s r : Phase I H) (h : ps.idxOf (point s) ≤ ps.idxOf (point r)) :
    (L.wheel es len).spelled.first s ++
        encode false true ((front ps es (point r)).drop (ps.idxOf (point s))) =
      (L.wheel es len).spelled.first r := by
  rw [← L.encode_front,← L.encode_front,← encode_append]
  exact congrArg (encode false true) (prefix_split es h)

theorem index_le (s r : Phase I H) :
    ps.idxOf (point s) ≤ ps.idxOf (point r) ↔
      ((L.wheel es len).spelled.first s).length ≤ ((L.wheel es len).spelled.first r).length := by
  have mono (x y : Phase I H) (h : ps.idxOf (point x) ≤ ps.idxOf (point y)) :
      ((L.wheel es len).spelled.first x).length ≤
        ((L.wheel es len).spelled.first y).length :=
    List.IsPrefix.length_le ⟨_,L.front_split es len x y h⟩
  refine ⟨mono _ _,fun h => ?_⟩
  rcases le_total (ps.idxOf (point s)) (ps.idxOf (point r)) with he | he
  · exact he
  · have eq := (L.wheel es len).spelled.distinct (Nat.le_antisymm h (mono _ _ he))
    exact eq ▸ le_rfl

/-- Prefix cancellation takes place after spelling. The cut on the
right always falls at a boundary between complete edge names. -/
theorem encode_arc (s r : Phase I H) :
    encode false true (arc ps es (point s) (point r)) =
      Graph.arc (L.wheel es len).spelled s r := by
  simp only [arc,Graph.arc,← L.index_le]
  split
  next h =>
    rw [← L.front_split es len s r h,List.drop_left]
  next => rw [encode_append]; rfl

theorem encode_contact {point' : Phase J G → ℕ × ℕ} {qs : List (ℕ × ℕ)}
    (R : Listing point' qs) (fs : List ℕ) (len' : fs.length = qs.length)
    (r : Phase I H) (d : ℕ) (s : Phase J G) (e : ℕ) (x : List ℕ) :
    encode false true (contact ps es qs fs (point r) d (point' s) e x) =
      (L.wheel es len).spelled.contact (R.wheel fs len').spelled
        r d s e (encode false true x) := by
  rw [contact,encode_append,encode_append,encode_reverse,L.encode_tail es len,
    R.encode_tail fs len']
  rfl

end Listing

end CodeCompletion.GraphCode
