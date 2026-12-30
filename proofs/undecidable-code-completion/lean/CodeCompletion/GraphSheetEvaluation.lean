module

public import CodeCompletion.GraphSheetLocal
public import CodeCompletion.LiftResidues

/-! # Evaluation of the concrete central marker table

The left markers use two possible literal delays for each residue.
Exactly one flag contributes for each pair of phases. Removing the
residue sums leaves precisely the entry sum of the shifted slice.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode

open Lift.Central Lift.Cycle.Numbering Finset
open scoped Classical

variable {I J H G : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {n : ℕ}
    {v w : View}

namespace Represents
variable (L : Represents A v) (b : Bool) (hn : 2 ≤ n) (hl : RigidFirst A)

theorem inner_allowed (u x : Node I H) :
    allowed (innerOrders A hn hl) u x ↔ reaches A u x := by
  simp only [allowed,inner_q_iff]
  exact ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨_,h,rfl⟩⟩

theorem inner_charge {u x : Node I H} (h : reaches A u x) :
    charge (innerOrders A hn hl) (L.route (zone b)) u x = innerCost b A n u x := by
  obtain ⟨j,hj⟩ := (inner_allowed hn hl _ _).mpr h
  rw [charge,right_fee _ hj,L.inner_cost b hn hl hj]

variable [Nonempty I]

theorem local_index {u x : Node I H} (d : ℕ) (h : reaches A u x) :
    agrees A n u d x (residue (innerOrders A hn hl) (L.route (zone b)) u d x).val (mark x) := by
  apply agrees_of_reaches b hn hl h
  rw [residue_cast,L.inner_charge b hn hl h]
  exact Int.emod_emod _ _

end Represents

namespace Sheet

variable [Nonempty I] [Nonempty J] (D : Sheet A B n) (L : Represents A v) (R : Represents B w)
    (hn : 2 ≤ n) (hl : RigidFirst A) (hr : RigidFirst B)

local notation "lo" => innerOrders A hn hl
local notation "ro" => innerOrders B hn hr

def matrix (i : LateIndex lo) (j : NaturalIndex ro) :=
  if i.2 = delayed (mark i.1.1) (mark j.1) then
    (D.atRow i.1.1 i.1.2.val j.1 j.2.val).entry (mark i.1.1) (mark j.1)
  else 0

def link : Link (L.route (zone true)) (R.route (zone false)) lo ro (LateIndex lo)
    (NaturalIndex ro) where
  L := L.numbering (zone true)
  R := R.numbering (zone false)
  leftSite i := i.1.1
  leftDelay := stored lo (penalty A n)
  rightSite j := j.1
  rightDelay j := j.2.val
  tx := D.matrix hn hl hr

theorem collapse (i : NaturalIndex lo) (j : NaturalIndex ro)
    (f : Marker (Option H) → Marker (Option G) → ℕ) :
    (∑ flag : Bool, D.matrix hn hl hr (i,flag) j * f (mark i.1) (mark j.1)) =
      (D.atRow i.1 i.2.val j.1 j.2.val).entry (mark i.1) (mark j.1) * f (mark i.1) (mark j.1) := by
  simp only [matrix,Fintype.sum_bool]
  cases delayed (mark i.1) (mark j.1) <;> simp

variable [Fintype (Node I H)] [Fintype (Node J G)]

theorem group_rows (u : Node I H) (d : ℕ) (t : Node J G) (e : ℕ)
    (f : Marker (Option H) → Marker (Option G) → ℕ) :
    let S := D.atRow u d t e
    (∑ x with reaches A u x, ∑ y with reaches B t y,
      S.entry (mark x) (mark y) * f (mark x) (mark y)) =
    S.count (classOf (mark u)) (classOf (mark t)) (fun mx my => S.entry mx my * f mx my) := by
  dsimp only [Slice.count]
  rw [D.atRow_left,D.atRow_right]
  rw [← sum_reaches A]
  · refine sum_congr rfl fun x _ => ?_
    refine sum_reaches B t (fun my => (D.atRow u d t e).entry (mark x) my * f (mark x) my) ?_
    simp [no_right]
  · simp only [no_left,Nat.zero_mul]
    cases classOf (mark t) <;> simp [see]

local notation "LB" => L.numbering (zone true)
local notation "RB" => R.numbering (zone false)

theorem collect (u : Node I H) (d : ℕ) (s : Column ro)
    (f : Marker (Option H) → Marker (Option G) → ℕ) :
    (∑ i, ((LB).lateColumns lo (penalty A n)).stable (classify lo (u,d)) i *
      ∑ j, D.matrix hn hl hr i j * ((RB).naturalColumns ro).stable s j *
        f (mark i.1.1) (mark j.1)) =
    (D.atRow u d s.site s.idx).count (classOf (mark u)) (classOf (mark s.site))
      (fun mx my => (D.atRow u d s.site s.idx).entry mx my * f mx my) := by
  rw [← D.group_rows]
  rw [collect_stable lo (LB) (RB) ro (penalty A n) u d s (D.matrix hn hl hr)
    (fun i j => f (mark i.1.1) (mark j.1))]
  simp only [Represents.inner_allowed hn hl,Represents.inner_allowed hn hr]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  let i : NaturalIndex lo := ⟨x,residue lo (L.route (zone true)) u d x⟩
  let j : NaturalIndex ro := ⟨y,residue ro (R.route (zone false)) s.site s.idx y⟩
  refine (D.collapse hn hl hr i j f).trans ?_
  rw [D.entry_eq (L.local_index true hn hl d (mem_filter.mp hx).2)
    (R.local_index false hn hr s.idx (mem_filter.mp hy).2)]

omit [Fintype (Node J G)] in
theorem cost (u : Node I H) (d : ℕ) (i : LateIndex lo) (j : NaturalIndex ro)
    (h : 0 < D.matrix hn hl hr i j) :
    ((LB).lateColumns lo (penalty A n)).actual (u,d) i =
      ((LB).lateColumns lo (penalty A n)).stable (classify lo (u,d)) i *
      (1 - early d (leftCost (waitTime A (row u)) (width A n)
        (mark u) (mark i.1.1) (mark j.1))) := by
  rw [late_actual]
  by_cases a : allowed lo u i.1.1
  · have eq : i.2 = delayed (mark i.1.1) (mark j.1) := by
      by_contra he
      simp [matrix,he] at h
    have r := (Represents.inner_allowed hn hl _ _).mp a
    rw [L.inner_charge true hn hl r,eq,left_price r]
  · simp [late_stable,a]

def evaluation : Evaluation (Option H) (Option G)
    (D.link L R hn hl hr).leftTable (D.link L R hn hl hr).rightTable
    (D.link L R hn hl hr).tx (Lift.Cycle.Numbering.virtual ro) where
  onto := classify_onto lo
  phase i := mark i.1.1
  phase' j := mark j.1
  start u := mark u.1
  turns u := u.2
  col s := classOf (mark s.site)
  slice u s := D.atRow u.1 u.2 s.site s.idx
  eta u := waitTime A (row u.1)
  period := width A n
  bound u _ h _ := waitBound A (row u.1) h
  paired s t h := by
    obtain ⟨⟨j,es,et⟩,eq⟩ := (Column.parent_iff s t).mp h
    rw [es,et,eq]
    exact ⟨rfl,fun _ => rfl⟩
  collect u s f := D.collect L R hn hl hr u.1 u.2 s f
  cost u _ i j h _ := D.cost L hn hl hr u.1 u.2 i j h

theorem balanced : (D.link L R hn hl hr).Balanced :=
  Link.balanced_of_evaluation _ (D.evaluation L R hn hl hr)

end Sheet
end CodeCompletion.GraphCode
