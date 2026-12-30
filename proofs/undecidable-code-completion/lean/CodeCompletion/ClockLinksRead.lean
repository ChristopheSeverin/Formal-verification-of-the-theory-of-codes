module

public import CodeCompletion.ClockLinks

/-! # Reading the exact-one equations on arbitrary common cycles

The chosen pairs can have different secondary signals and orders. Their
equality to the observed weights supplies the real convolution terms.
-/

@[expose] public noncomputable section
namespace CodeCompletion.Clock.Post.Effective.Links
open Grid

def Used (ps : List (ℕ × ℕ)) (p : PairName) : Prop :=
  p.1 = none ∨ ∃ a ∈ ps, p.1 = some a

variable {n m : ℕ} [NeZero n] [NeZero m]
    {I J H G : Type} {A : Axis I H} {B : Axis J G}

def Observed (C : Channel n G) (d : Bool) (y : Fin n → Term → ℕ)
    (ps : List (ℕ × ℕ)) : Prop :=
  ∀ p, Used ps p → ∃ g, ∀ s i, C.pairs g s i = (y i (.inl (endpoint d p s)) : ℝ)

/-- No shifted equalities, binary witnesses or Boolean table memberships
are required in the readout. -/
structure Measurements (D : Grid.Data A B) (e : Instructions) (n m : ℕ)
    [NeZero n] [NeZero m] where
  y : Fin n → Fin m → Term → ℕ
  tests : ∀ i j, Exact e (y i j)
  h : H
  g : G
  horizontal : D.U.n h ∣ n
  vertical : D.V.n g ∣ m
  markerU : ∀ i j, y i j (.inl (.inl false)) = y i 0 (.inl (.inl false))
  markerV : ∀ i j, y i j (.inl (.inl true)) = y 0 j (.inl (.inl true))
  hu : ∃ i, y i 0 (.inl (.inl false)) = 1
  hv : ∃ j, y 0 j (.inl (.inl true)) = 1
  rows : ∀ j, Observed (D.rowChannel h horizontal j) false (fun i => y i j) e.2.1
  cols : ∀ i, Observed (D.colChannel g vertical i) true (fun j => y i j) e.2.2

namespace Observed

variable {C : Channel n G} {d : Bool} {y : Fin n → Term → ℕ}
    {ps : List (ℕ × ℕ)} (W : Observed C d y ps)

include W in
theorem one (base : ∀ i, y i (.inr unitBit) = 1) (test : ∀ i, Holds (y i) (links d ps)) :
    C.Link (fun _ => true) (fun _ => true) := by
  obtain ⟨g,hg⟩ := W (none,false) (.inl rfl)
  have t (i : Fin n) := (tied_of_block _ _ _ clean_unit clean_unit
    ((links_split _ _ _).mp (test i)).1).1
  refine ⟨g, ?_, ?_⟩
  · funext i
    rw [hg, (t i).1, base, Nat.cast_one, value_true]
  · funext i
    rw [hg, (t i).2.1, base, Nat.cast_one, value_true]

include W in
theorem next (test : ∀ i, Holds (y i) (links d ps)) (p : ℕ × ℕ) (hp : p ∈ ps) :
    C.Next (fun i => get (y i) p.1) (fun i => get (y i) p.2) := by
  have t (i : Fin n) := tied_of_block (y i) d (some p) (clean_wire p.1) (clean_wire p.2)
    (((links_split _ _ _).mp (test i)).2 p hp)
  obtain ⟨g,hg⟩ := W (some p,false) (.inr ⟨p,hp,rfl⟩)
  obtain ⟨h,hh⟩ := W (some p,true) (.inr ⟨p,hp,rfl⟩)
  let a (i : Fin n) := y i (.inl (endpoint d (some p,true) true))
  refine ⟨⟨g,?_,?_⟩,fun i => decide (a i = 1),h,?_,?_⟩
  · funext i
    rw [hg, (t i).1.1, value, get_eq _ _ (t i).2.1]
  · funext i
    rw [hg, (t i).1.2.1, value, get_eq _ _ (t i).2.2]
  · funext i
    rw [hh, (t i).1.2.2.1, value, get_eq _ _ (t i).2.2]
  · funext i
    rw [hh]
    change (a i : ℝ) = value (decide (a i = 1))
    have ha : a i ≤ 1 := (t i).1.2.2.2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with e|e <;> simp [e]

end Observed

namespace Measurements
theorem eq_of_nat {a b : Bool} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp_all

variable {D : Grid.Data A B} {e : Instructions} (W : Measurements D e n m)

def assignment : Assignment (Fin n) (Fin m) e := by
  have c (i j) := core _ (W.tests i j)
  have ht (i j) := (c i j).hor
  have vt (i j) := (c i j).ver
  have oneX := (W.rows 0).one (fun i => (c i 0).one) (fun i => ht i 0)
  have oneY := (W.cols 0).one (fun j => (c 0 j).one) (fun j => vt 0 j)
  let X := (D.rowChannel W.h W.horizontal (0 : Fin m)).common oneX
  let Y := (D.colChannel W.g W.vertical (0 : Fin n)).common oneY
  refine {
    X, Y, x := fun i j => get (W.y i j)
    u := fun i => get (W.y i 0) (marker .u)
    v := fun j => get (W.y 0 j) (marker .v)
    hu := ?_, hv := ?_, markedU := ?_, markedV := ?_
    localTest := fun i j => (c i j).checks
    along := fun p hp j => (D.rowChannel W.h W.horizontal j).arrow
      ((W.rows j).next (fun i => ht i j) p hp) rfl rfl
    across := fun p hp i => (D.colChannel W.g W.vertical i).arrow
      ((W.cols i).next (fun j => vt i j) p hp) rfl rfl }
  · obtain ⟨i,hi⟩ := W.hu
    rw [(c i 0).mu] at hi
    exact ⟨i, by simpa using hi⟩
  · obtain ⟨j,hj⟩ := W.hv
    rw [(c 0 j).mv] at hj
    exact ⟨j, by simpa using hj⟩
  · intro i j
    have eq := W.markerU i j
    rw [(c i j).mu,(c i 0).mu] at eq
    exact eq_of_nat eq
  · intro i j
    have eq := W.markerV i j
    rw [(c i j).mv,(c 0 j).mv] at eq
    exact eq_of_nat eq

include W in
theorem solvable : Solvable e := ⟨n,m,inferInstance,inferInstance,⟨W.assignment⟩⟩

end Measurements

theorem halts_of_measurements {k : ℕ} {D : Grid.Data A B}
    (Z : Measurements D (instructions k) n m) : CodeCompletion.Halts k :=
  (instructions_iff k).mp Z.solvable

end CodeCompletion.Clock.Post.Effective.Links
