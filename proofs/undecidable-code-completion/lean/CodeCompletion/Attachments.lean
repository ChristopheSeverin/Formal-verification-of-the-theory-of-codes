module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Attaching an outer cycle

The strict-prefix calculation and the transfer identity precede the
allocation argument. Both are independent of the direction of attachment.
-/

@[expose] public section
namespace CodeCompletion.Lift.Attachment

open Finset

/-- Following q instead of its strict prefixes. -/
theorem telescope (a : ℕ → ℤ) (m : ℕ) :
    a 0 + ∑ j ∈ range m, (a (j+1) - a j) = a m := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,← add_assoc,ih]; omega

/-- When the proposed path has ended, advancing the cut gives zero.
The exit coefficient appears just once if the strict prefixes reach it. -/
theorem cut_coefficient (a : ℕ → ℤ) (len k : ℕ) (gamma : ℤ)
    (past : ∀ i, k < i → a i = 0) :
    a 0 + (∑ j ∈ range len, (a (j+1) - a j)) +
      (∑ j ∈ range len, if j = k then gamma else 0) =
    if k < len then gamma else a len := by
  simp only [telescope, sum_ite_eq', mem_range]
  split
  next h => rw [past len h,zero_add]
  next => rw [add_zero]

/-- The transfer identity follows by applying the left inverse to
the visibility equation. The operators can act on any space of signed
coefficient vectors. -/
theorem transfer_identity {V : Type*} [AddCommGroup V] (D O rows : V)
    (W inv : V → V) (inverse : Function.LeftInverse inv W)
    (visible : W (D + rows - O) = D) :
    -inv D = O - D - rows := by
  have h : inv D = D + rows - O := (congrArg inv visible).symm.trans (inverse _)
  rw [h, neg_sub, sub_add_eq_sub_sub]

end CodeCompletion.Lift.Attachment
