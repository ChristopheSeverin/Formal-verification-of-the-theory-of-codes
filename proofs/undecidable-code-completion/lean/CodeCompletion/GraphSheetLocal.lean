module

public import CodeCompletion.GraphSheet
public import CodeCompletion.GraphCycleMarkerCost

/-! # The row seen from a marker and the row seen from a starting phase

A master of an ordinary or a twin row determines a whole period of
coordinates. A private marker only has to determine its own coordinate.
The two tests suffice for every nonconstant entry of the central table.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode

open Lift.Central Finset
open scoped Classical

variable {I J H G : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {n : ℕ}

theorem period_dvd (A : Grid.Axis I H) (n : ℕ) (h : H) :
    (A.period n h : ℤ) ∣ (n : ℤ) := by
  unfold Grid.Axis.period
  split <;> simp

variable [Nonempty I] [Nonempty J]

def sameAt (A : Grid.Axis I H) (n : ℕ) (u : Node I H) (d : ℕ) (v : Node I H) (k : ℕ)
    (h : Option H) : Prop :=
  ∀ a, h = some a → Int.ModEq (A.period n a)
    (index A (row v) v k a) (index A (row u) u d a)

def agrees (A : Grid.Axis I H) (n : ℕ) (u : Node I H) (d : ℕ) (v : Node I H) (k : ℕ) :
    Marker (Option H) → Prop
  | .m | .b => row v = row u ∧ ∀ h, sameAt A n u d v k h
  | .delta h | .signal h => sameAt A n u d v k h
  | _ => True

theorem agrees_of_reaches (b : Bool) (hn : 2 ≤ n) (hr : RigidFirst A)
    {u v : Node I H} {k d : ℕ} (h : reaches A u v)
    (e : Int.ModEq ((innerOrders A hn hr).order v) k ((d : ℤ) - innerCost b A n u v)) :
    agrees A n u d v k (mark v) := by
  have full (he : Int.ModEq (n : ℤ) k d) (a : H) :
      Int.ModEq (A.period n a) k d := he.of_dvd (period_dvd A n a)
  have both (i : I) (he : Int.ModEq (n : ℤ) k d) (a : H) :=
    (full he a).sub_right (Grid.offset (A.variant i a))
  have back (a : H) (he : Int.ModEq (A.period n a) k ((d : ℤ) - A.period n a)) :
      Int.ModEq (A.period n a) k d :=
    he.trans (by rw [Int.modEq_iff_dvd]; simp)
  have blank : ∀ a : H, (none : Option H) = some a → False := by simp
  cases u with
  | origin =>
    change v = .origin at h
    subst v
    intro a ha
    exact (blank a ha).elim
  | m i | a i =>
    rcases h with rfl|rfl|⟨(a|j),_,rfl⟩
    · refine ⟨rfl,fun _ a _ => both i ?_ a⟩
      change Int.ModEq (n : ℤ) k ((d : ℤ) - (0 : ℕ)) at e
      simpa using e
    · trivial
    · rintro a' eq
      obtain rfl := Option.some.inj eq
      simpa only [index,anchor,row,add_sub_cancel_right] using
        (show Int.ModEq (A.period n a) k ((d : ℤ) - Grid.offset (A.variant i a)) from e)
    · trivial
  | c i => rcases h with rfl|rfl <;> trivial
  | b i | z i =>
    rcases h with rfl|rfl|rfl
    · refine ⟨rfl,fun _ a _ => both i ?_ a⟩
      change Int.ModEq (n : ℤ) k ((d : ℤ) - (0 : ℕ)) at e
      simpa using e
    · refine ⟨rfl,fun _ a _ => both i ?_ a⟩
      change Int.ModEq (n : ℤ) k ((d : ℤ) - (0 : ℕ)) at e
      simpa using e
    · trivial
  | signal t | delta t =>
    rcases t with a|i
    · rcases h with rfl|rfl
      · rintro a' eq
        obtain rfl := Option.some.inj eq
        change Int.ModEq (n : ℤ) k ((d : ℤ) - (0 : ℕ)) at e
        simp only [index,anchor,add_sub_cancel_right]
        exact full (by simpa using e) _
      · rintro a' eq
        obtain rfl := Option.some.inj eq
        simp only [index,anchor,add_sub_cancel_right]
        first
        | exact back a e
        | change Int.ModEq (A.period n a) k ((d : ℤ) - (0 : ℕ)) at e
          simpa using e
    · rcases h with rfl|rfl <;> trivial

theorem left_price {u v : Node I H} (h : reaches A u v) (n : ℕ)
    (y : Marker (Option G)) :
    innerCost true A n u v + (if delayed (mark v) y then penalty A n v else 0) =
      leftCost (waitTime A (row u)) (width A n) (mark u) (mark v) y := by
  rw [← mark_left (n := n) h y (fun _ _ => rfl) (fun _ => rfl)]
  congr 1
  rcases v with _|i|i|i|i|i|(a|i)|(a|i) <;> cases y <;> rfl

namespace Sheet

variable (D : Sheet A B n)

def atRow (u : Node I H) (d : ℕ) (v : Node J G) (e : ℕ) :=
  D.window (row u) (row v) u d v e

theorem atRow_left (u : Node I H) (d : ℕ) (v : Node J G) (e : ℕ) :
    (D.atRow u d v e).left = (A.row (row u)).image some := by
  simp only [atRow,window,pad,Rectangle.slice,D.left]

theorem atRow_right (u : Node I H) (d : ℕ) (v : Node J G) (e : ℕ) :
    (D.atRow u d v e).right = (B.row (row v)).image some := by
  simp only [atRow,window,pad,Rectangle.slice,D.right]

variable {u x : Node I H} {v y : Node J G} {d e r s : ℕ}

theorem bit_eq {h g} (l : sameAt A n u d x r h) (t : sameAt B n v e y s g) :
    (D.atRow x r y s).X h g = (D.atRow u d v e).X h g := by
  rcases h with _|h
  · rfl
  rcases g with _|g
  · rfl
  rw [atRow,atRow,D.window_X,D.window_X]
  exact D.congruent _ _ (l _ rfl) (t _ rfl)

theorem row_eq {h} (l : sameAt A n u d x r h)
    (t : row y = row v ∧ ∀ g, sameAt B n v e y s g) :
    (D.atRow x r y s).C h = (D.atRow u d v e).C h := by
  rw [Slice.C,Slice.C,atRow_right,atRow_right,t.1]
  exact sum_congr rfl fun g _ => D.bit_eq l (t.2 g)

theorem col_eq {g} (l : row x = row u ∧ ∀ h, sameAt A n u d x r h)
    (t : sameAt B n v e y s g) :
    (D.atRow x r y s).C' g = (D.atRow u d v e).C' g := by
  rw [Slice.C',Slice.C',atRow_left,atRow_left,l.1]
  exact sum_congr rfl fun h _ => D.bit_eq (l.2 h) t

theorem entry_eq {mx my} (l : agrees A n u d x r mx) (t : agrees B n v e y s my) :
    (D.atRow x r y s).entry mx my = (D.atRow u d v e).entry mx my := by
  cases mx <;> cases my <;> simp only [agrees,Slice.entry] at l t ⊢
  all_goals first
    | exact D.bit_eq l t
    | exact D.row_eq l t
    | exact D.col_eq l t
    | exact congrArg (1 - ·) (D.bit_eq l t)
    | exact congrArg (1 - ·) (D.row_eq l t)
    | exact congrArg (1 - ·) (D.col_eq l t)

theorem row_twin (u : Node I H) (d : ℕ) (j : J) (e : ℕ) :
    D.atRow u d (.b j) e = D.atRow u d (.m j) e := rfl

theorem no_left (u : Node I H) (d : ℕ) (v : Node J G) (e : ℕ) (my : Marker (Option G)) :
    (D.atRow u d v e).entry (.signal none) my = 0 := by cases my <;> rfl

theorem no_right (u : Node I H) (d : ℕ) (v : Node J G) (e : ℕ) (mx : Marker (Option H)) :
    (D.atRow u d v e).entry mx (.signal none) = 0 := by
  cases mx <;> try rfl
  rename_i h
  cases h <;> rfl

end Sheet
end CodeCompletion.GraphCode
