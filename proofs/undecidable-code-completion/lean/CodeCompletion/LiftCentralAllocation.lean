module

public import CodeCompletion.LiftCentralRows

/-! # The allocation on the left of the central connector

The parameter d counts the turns after the first one in a positive gap.
All coefficients are computed on the slice for this d. The twin column
is the difference between the two corresponding stable deficits.
-/

@[expose] public section
noncomputable section

namespace CodeCompletion.Lift.Central.Slice

open Finset

variable {H G : Type*}
variable (D : Slice H G) (eta period : H → ℕ)

/-- Continuation weight before the copy delay has elapsed. -/
def gamma : Row G → ℕ
  | .twin => 0
  | _ => 1

/-- Deficit in the basis of natural markers. -/
def tail (u : Marker H) (v : Row G) (d : ℕ) :=
  virtual.expand (fun t => D.deficit eta period u t d) v

/-- Allocation to an ordinary copy. -/
def ordinaryShare (d : ℕ) (h : H) : Row G → ℕ
  | .ordinary => D.C h * early d (eta h)
  | .priv g => D.X h g * early d (eta h)
  | _ => 0

/-- Allocation to the unique control of this row. -/
def controlShare (d : ℕ) : Row G → ℕ
  | .rigid => early d 1
  | .twin => early d 2 - D.Drow eta d
  | _ => 0

/-- The gap demand is exactly the allocation over all incidences,
including the row's control. -/
theorem dispatch (v : Row G) (d : ℕ) :
    D.tail eta period .a v d =
      D.controlShare eta d v + ∑ h ∈ D.left, D.ordinaryShare eta d h v := by
  cases v <;> simp [tail,Virtual.expand,virtual,exact_delays,table,
    ordinaryShare,controlShare,Drow,Dg]

/-- Every ordinary allocation is available from the private contribution,
both before and after the copy delay. -/
theorem ordinary_bound (d : ℕ) (h : H) (v : Row G) :
    D.ordinaryShare eta d h v ≤
      if d < eta h then gamma v else D.tail eta period (.signal h) v (d - eta h) := by
  by_cases le : d < eta h
  · have row : D.C h ≤ 1 := D.row h
    cases v <;> simp [ordinaryShare,le,gamma,early,row,D.bit]
  · cases v <;> simp [ordinaryShare,early,le]

theorem ordinary_binary (d : ℕ) (h : H) (v : Row G) : D.ordinaryShare eta d h v ≤ 1 := by
  have row : D.C h ≤ 1 := D.row h
  cases v <;> by_cases le : d < eta h <;> simp [ordinaryShare,early,le,row,D.bit]

/-- The control never draws on an unavailable contribution. For a twin
column the only exceptional gap has d=1. The control signal then has
a deficit at delay zero, independently of gamma. -/
theorem control_bound (lo : ∀ h ∈ D.left, 1 ≤ eta h) (hi : ∀ h ∈ D.left, eta h ≤ 2)
    (d : ℕ) (v : Row G) :
    D.controlShare eta d v ≤
      if d < 1 then gamma v else D.tail eta period .beta v (d-1) := by
  cases v with
  | ordinary | priv | control => simp [controlShare]
  | rigid => by_cases h : d < 1 <;> simp [controlShare,gamma,h,early]
  | twin =>
    obtain ⟨h,_,_,eq⟩ := D.twin_difference eta period lo hi
    have e := eq d
    rw [D.exact_delays,D.exact_delays,table,table] at e
    rw [controlShare,e]
    by_cases test : d = 1 ∧ eta h = 1
    · simp [test.1,test.2,tail,Virtual.expand,virtual,exact_delays,table,early]
    · simp [test]

theorem control_binary (d : ℕ) (v : Row G) : D.controlShare eta d v ≤ 1 := by
  cases v <;> simp [controlShare,early] <;> split_ifs <;> omega

end CodeCompletion.Lift.Central.Slice

namespace CodeCompletion.Lift.Central

open Finset

/-- Coefficientwise cancellation for an arbitrary incidence matrix.
V may be signed. With the correction for each private master given by
the subtraction identity, only the two nonnegative terms on the right
survive. -/
theorem allocation_identity {I A : Type*} [Fintype I] [Fintype A]
    (V : I → ℤ) (inc : I → A → ℕ) (load : I → ℕ)
    (master signal share cap : A → ℕ) (gain : A → ℤ)
    (dispatch : ∀ i, load i = ∑ a, inc i a * share a)
    (bound : ∀ a, share a ≤ cap a)
    (sub : ∀ a, gain a = signal a - (master a : ℤ) - ∑ i, V i * inc i a) :
    (∑ i, V i * load i) + (∑ a, (master a : ℤ) * cap a) +
      (∑ a, gain a * share a) =
      ((∑ a : A, (signal a * share a + master a * (cap a - share a)) : ℕ) : ℤ) := by
  have move : (∑ i, V i * load i) =
      ∑ a, (∑ i, V i * inc i a) * share a := by
    simp only [dispatch,Nat.cast_sum,Nat.cast_mul,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
  rw [move,← sum_add_distrib,← sum_add_distrib,Nat.cast_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sub,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (bound a),
    sub_mul,sub_mul,mul_sub]
  omega

/-- The analogous right attachment, with products already evaluated
at one pair of markers. -/
theorem right_pair (S L chosen master signal : ℕ) (V : ℤ)
    (h : chosen ≤ L) :
    (S : ℤ) * master + chosen * V + ((L : ℤ) - S) * master +
      chosen * ((signal : ℤ) - master - V) =
      ((chosen * signal + (L - chosen) * master : ℕ) : ℤ) := by
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h,
    sub_mul,mul_sub,mul_sub,sub_mul]
  omega

end CodeCompletion.Lift.Central
