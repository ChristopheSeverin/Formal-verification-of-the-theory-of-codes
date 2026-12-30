module

public import CodeCompletion.GraphSheetDefects

/-! # The correction in the natural basis

The two starts with zero left label require an actual suffix, rather
than an endpoint inequality. At b and at the control signal we compare
the two natural coefficients with those at the immediate successor.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Sheet

open Lift Lift.Cycle.Numbering Lift.Central Finset
open scoped Classical

variable {I J H G : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {n : ℕ}
    {v w : View}

theorem first_ordinary (S : Slice (Option H) (Option G)) (A : Grid.Axis I H) (i : I) :
    S.Drow (waitTime A i) 0 = 1 := by
  obtain ⟨h,_,_,_,eq⟩ := S.active (waitTime A i)
  rw [eq]
  cases h with
  | none => rfl
  | some a => cases e : A.variant i a <;> simp [early,waitTime,Grid.offset,e]

variable [Nonempty I] [Nonempty J] (D : Sheet A B n)
    (L : Represents A v) (R : Represents B w)
    (hn : 2 ≤ n) (hl : RigidFirst A) (hr : RigidFirst B)

local notation "lo" => innerOrders A hn hl
local notation "ro" => innerOrders B hn hr
local notation "LB" => L.numbering (zone true)
local notation "RB" => R.numbering (zone false)
local notation "linkD" => D.link L R hn hl hr

variable [Fintype (Node J G)] [Fintype (Node I H)]

abbrev correction (x : Node I H) (k : ℕ) (s : Column ro) :=
  Qx (linkD).leftTable (linkD).rightTable (linkD).tx (Lift.Cycle.Numbering.virtual ro) (x,k) s

theorem gap_val (x : Node I H) (k : ℕ) (s : Column ro) :
    Lift.Central.G (linkD).leftTable (linkD).rightTable (linkD).tx (x,k) s =
    (D.atRow x k s.site s.idx).table (waitTime A (row x)) (width A n)
      k (mark x) (classOf (mark s.site)) :=
  ((D.evaluation L R hn hl hr).deficit (x,k) s).trans (Slice.exact_delays ..)

theorem gap_pos (x : Node I H) (k : ℕ) (s : Column ro)
    (h : 0 < D.correction L R hn hl hr x k s) :
    0 < (D.atRow x k s.site s.idx).table (waitTime A (row x)) (width A n)
      k (mark x) (classOf (mark s.site)) := by
  rw [← D.gap_val L R hn hl hr]
  exact h.trans_le (Nat.sub_le ..)

theorem correction_b (i : I) (k : ℕ) (s : Column ro)
    (h : 0 < D.correction L R hn hl hr (.b i) k s) :
    k = 0 ∧ 0 < D.correction L R hn hl hr (.m i) 0 s := by
  obtain ⟨y,d,hy,hd⟩ := s
  rcases y with _|j|j|j|j|j|(g|j)|(g|j) <;> simp [base] at hy
  all_goals
    simp [correction,Qx,Virtual.expand,Lift.Cycle.Numbering.virtual,Column.parent,
      D.gap_val L R hn hl hr,mark,classOf,Slice.table,early,first_ordinary] at h ⊢
  all_goals by_cases hk : k = 0 <;> simp [hk] at h ⊢

theorem correction_beta (i : I) (k : ℕ) (s : Column ro)
    (h : 0 < D.correction L R hn hl hr (.signal (.inr i)) k s) :
    k = 0 ∧ 0 < D.correction L R hn hl hr (.delta (.inr i)) 0 s := by
  obtain ⟨y,d,hy,hd⟩ := s
  rcases y with _|j|j|j|j|j|(g|j)|(g|j) <;> simp [base] at hy
  all_goals
    simp [correction,Qx,Virtual.expand,Lift.Cycle.Numbering.virtual,Column.parent,
      D.gap_val L R hn hl hr,mark,classOf,Slice.table,early] at h ⊢
  by_cases hk : k = 0 <;> simp [hk] at h ⊢

theorem origin_gap (k : ℕ) (s : Column ro) :
    ¬ 0 < D.correction L R hn hl hr .origin k s := by
  intro h
  have g := D.gap_pos L R hn hl hr _ _ _ h
  generalize classOf (mark s.site) = tt at g; cases tt <;> simp only [mark,Slice.table] at g
  all_goals try exact Nat.lt_irrefl _ g
  all_goals simp [Slice.C,atRow,window,pad,zeroPad] at g

theorem low_gap {x : Node I H} {k : ℕ} {s : Column ro}
    (h : 0 < D.correction L R hn hl hr x k s)
    (low : x.phase ∈ [Phase.f,Phase.h]) :
    AcrossQ x.phase s.site.phase := by
  refine AcrossQ.low low ?_
  have g := D.gap_pos L R hn hl hr _ _ _ h
  obtain ⟨y,d,hy,hd⟩ := s
  rcases x with _|i|i|i|i|i|(a|i)|(a|i) <;> simp [Cycle.Vertex.phase] at low
  all_goals rcases y with _|j|j|j|j|j|(b|j)|(b|j) <;> simp [base] at hy
  all_goals simp [mark,classOf,Slice.table,Cycle.Vertex.phase] at g ⊢

theorem correction_cases (x : Node I H) (k : ℕ) (s : Column ro)
    (h : 0 < D.correction L R hn hl hr x k s) :
    AcrossQ x.phase s.site.phase ∨
      k = 0 ∧ x ≠ .origin ∧ 0 < D.correction L R hn hl hr ((LB).next x) 0 s := by
  cases x with
  | origin => exact False.elim (D.origin_gap L R hn hl hr k s h)
  | m _ | a _ => exact .inl (.high (by simp [Cycle.Vertex.phase]))
  | b i =>
    obtain ⟨e,h'⟩ := D.correction_b L R hn hl hr i k s h
    exact .inr ⟨e,by simp,by rw [next_b]; exact h'⟩
  | c _ | z _ =>
    have g := D.gap_pos L R hn hl hr _ _ _ h
    generalize classOf (mark s.site) = tt at g; cases tt <;> simp [mark,Slice.table] at g
  | signal t =>
    rcases t with a|i
    · exact .inl (D.low_gap L R hn hl hr h (by simp [Cycle.Vertex.phase]))
    · obtain ⟨e,h'⟩ := D.correction_beta L R hn hl hr i k s h
      exact .inr ⟨e,by simp,by rw [next_signal]; exact h'⟩
  | delta t =>
    rcases t with a|i
    · exact .inl (.high (by simp [Cycle.Vertex.phase]))
    · exact .inl (D.low_gap L R hn hl hr h (by simp [Cycle.Vertex.phase]))

end CodeCompletion.GraphCode.Sheet
