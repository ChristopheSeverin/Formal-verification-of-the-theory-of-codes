module

public import CodeCompletion.ClockSystem
public import Mathlib.Algebra.Group.Fin.Basic

/-! # Realization of any accepting run by two cyclic singleton masks

The physical coordinates x and y read as tape index (1 - x).val and time
(1 - y).val. The equations below include all wraparound cases.
-/

@[expose] public section
noncomputable section
namespace CodeCompletion.Clock

namespace Masks

variable {I : Type*} [Fintype I] [AddCommGroup I] [DecidableEq I]

def delta (a i : I) : ℝ := if i = a then 1 else 0

theorem conv_delta (a : I) (f : I → ℝ) : conv (delta a) f = fun i => f (i-a) := by
  funext i
  simp [conv, delta, ite_mul]

/-- The mask pair supported at a and 2a. -/
def singletons (a : I) : Masks I where
  A := delta a
  B := delta (a+a)
  constant := ⟨fun _ => 1, conv_delta _ _, conv_delta _ _⟩

theorem slide (a : I) {f : I → ℝ} (hf : Binary f) :
    (singletons a).Arrow f (fun i => f (i-a)) := by
  let d : I → ℝ := fun i => f (i+a)
  have first : conv (delta a) d = f := by simp [conv_delta, d]
  have middle : conv (delta (a+a)) d = fun i => f (i-a) := by
    simp [conv_delta, d, ← sub_sub]
  have follow : conv (delta a) f = fun i => f (i-a) := conv_delta _ _
  let t : Triple (singletons a).A (singletons a).B := {
    f := d
    g := f
    first := first.symm ▸ hf
    middle := by
      change Binary (conv (delta (a+a)) d)
      rw [middle]
      exact fun i => hf _
    last := by
      change Binary (conv (delta (a+a)) f)
      rw [conv_delta]
      exact fun i => hf _
    link := middle.trans follow.symm }
  exact ⟨t, first, middle⟩

end Masks

namespace Realization

variable {n : ℕ} [NeZero n] {K : Type*}

def idx (x : Fin n) : ℕ := (1-x).val

theorem idx_lt (x : Fin n) : idx x < n := (1-x).isLt

@[simp] theorem idx_one : idx (1 : Fin n) = 0 := by simp [idx]

theorem advance (x : Fin n) :
    idx (x-1) = if idx x + 1 = n then 0 else idx x + 1 := by
  unfold idx
  have h : 1 - (x-1) = (1-x)+1 := by
    simp only [sub_eq_add_neg, neg_add_rev, neg_neg]
    ac_rfl
  rw [h]
  cases n with
  | zero => exact Fin.elim0 x
  | succ n =>
    rw [Fin.val_add_one]
    simp [Fin.ext_iff]

theorem retreat (x : Fin n) (h : idx x ≠ 0) : idx (x+1) = idx x - 1 := by
  have e := advance (x+1)
  simp only [add_sub_cancel_right] at e
  split at e <;> omega

def mark (x : Fin n) : ℝ := if idx x = 0 then 1 else 0
def diag (x y : Fin n) : ℝ := if idx x = idx y then 1 else 0
def lt (x y : Fin n) : ℝ := if idx x < idx y then 1 else 0

theorem bmark : Binary (mark (n := n)) := by
  intro x
  unfold mark
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem bdiag (x y : Fin n) : Bit (diag x y) := by
  unfold diag
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem blt (x y : Fin n) : Bit (lt x y) := by
  unfold lt
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem last (x : Fin n) : mark (x-1) = if idx x + 1 = n then 1 else 0 := by
  simp [mark, advance]

theorem vertical (x y : Fin n) :
    lt x (y-1) - lt x y = diag x y - mark (y-1) := by
  rw [last]
  have hx := idx_lt x
  have hy := idx_lt y
  unfold lt diag
  rw [advance]
  split_ifs <;> first | rfl | omega | ring

theorem horizontal (x y : Fin n) :
    lt (x-1) y - lt x y = mark (x-1) - diag (x-1) y := by
  rw [last]
  have hx := idx_lt x
  have hy := idx_lt y
  unfold lt diag
  rw [advance]
  split_ifs <;> first | rfl | omega | ring

theorem diagonal (x y : Fin n) : diag (x-1) (y-1) = diag x y := by
  simp [diag, idx, Fin.val_inj]

variable {R : Rule K} (a : R.Accepts n)

def cell (R : Rule K) (x y : Fin n) : K → ℝ := R.run n (idx y) (idx x)

include a in
theorem bcell (x y : Fin n) : Binary (cell R x y) :=
  a.2.1 _ (idx_lt y) _ (idx_lt x)


include a in
theorem step (x y : Fin n) (hy : mark (y-1) = 0) :
    let l := boundary (mark x) (cell R x y) (cell R (x+1) y)
    let r := boundary (mark (x-1)) (cell R x y) (cell R (x-1) y)
    R.allowed (mark x) (mark (x-1)) l (cell R x y) r ∧
      cell R x (y-1) = R.update (mark x) (mark (x-1)) l (cell R x y) r := by
  have ty : idx y + 1 ≠ n := by
    intro h
    simp [last, h] at hy
  have ly := idx_lt y
  have left : boundary (mark x) (cell R x y) (cell R (x+1) y) =
      boundary (mark x) (cell R x y) (R.run n (idx y) (idx x - 1)) := by
    by_cases h : idx x = 0
    · simp [boundary, mark, h]
    · simp [cell, retreat x h]
  have right : boundary (mark (x-1)) (cell R x y) (cell R (x-1) y) =
      boundary (mark (x-1)) (cell R x y) (R.run n (idx y) (idx x + 1)) := by
    by_cases h : idx x + 1 = n
    · simp [boundary, last, h]
    · simp [cell, advance, h]
  dsimp only
  rw [left, right, last]
  unfold cell
  rw [advance y, ite_eq_right ty]
  exact ⟨a.2.2.1 (idx y) (by omega) _ (idx_lt x), rfl⟩

/-- All arrays and their required shifts on the two copies of Fin n. -/
def system (a : R.Accepts n) : System (Fin n) (Fin n) R where
  X := Masks.singletons 1
  Y := Masks.singletons 1
  u := mark
  v := mark
  ux := fun x => mark (x-1)
  vy := fun y => mark (y-1)
  E := diag
  EX := fun x y => diag (x-1) y
  EY := fun x y => diag x (y-1)
  L := lt
  LX := fun x y => lt (x-1) y
  LY := fun x y => lt x (y-1)
  H := cell R
  P := fun x y => cell R (x+1) y
  N := fun x y => cell R (x-1) y
  F := fun x y => cell R x (y-1)
  hu := ⟨1, by simp [mark]⟩
  hv := ⟨1, by simp [mark]⟩
  au := Masks.slide 1 bmark
  av := Masks.slide 1 bmark
  left := by
    intro x hx
    simp [mark] at hx
    funext y
    simp [diag, mark, hx, eq_comm]
  right := by
    intro y hy
    simp [mark] at hy
    funext x
    simp [diag, mark, hy]
  ex := fun y => Masks.slide 1 (fun i => bdiag i y)
  ey := fun x => Masks.slide 1 (bdiag x)
  fixed := by
    intro y
    have hd : (fun i => diag (i-1) (y-1)) = (fun i => diag i y) := funext (fun i => diagonal i y)
    rw [← hd]
    exact Masks.slide 1 (f := fun i => diag i (y-1)) (fun i => bdiag i _)
  lx := fun y => Masks.slide 1 (fun i => blt i y)
  ly := fun x => Masks.slide 1 (blt x)
  vertical := vertical
  horizontal := horizontal
  prev := by
    intro y k
    simpa only [sub_add_cancel] using
      (Masks.slide 1 (f := fun i => cell R (i+1) y k) (fun i => bcell a _ _ _))
  succ := fun y k => Masks.slide 1 (f := fun i => cell R i y k) (fun i => bcell a i y k)
  future := fun x k => Masks.slide 1 (f := fun j => cell R x j k) (fun j => bcell a x j k)
  initial := by
    intro x y hy
    simp [mark] at hy
    unfold cell
    rw [hy]
    rfl
  step := step a
  terminal := by
    intro x y hy
    simp [last] at hy
    unfold cell
    rw [show idx y = n-1 by omega]
    exact a.2.2.2 _ (idx_lt x)

end Realization

/-- Existence of a cyclic solution to the masked specification is equivalent
to acceptance on some finite segment, for any deterministic local rule. -/
theorem cyclic_solution_iff {K : Type*} (R : Rule K) :
    (∃ (n : ℕ) (_ : NeZero n), Nonempty (System (Fin n) (Fin n) R)) ↔
      ∃ h, R.Accepts h := by
  constructor
  · rintro ⟨_, _, ⟨W⟩⟩
    exact W.forces_acceptance
  · rintro ⟨h, a⟩
    let inst : NeZero h := ⟨a.1.ne'⟩
    exact ⟨h, inst, ⟨Realization.system a⟩⟩

end CodeCompletion.Clock
