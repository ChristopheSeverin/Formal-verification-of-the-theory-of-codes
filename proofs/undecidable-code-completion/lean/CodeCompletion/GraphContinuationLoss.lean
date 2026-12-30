module

public import CodeCompletion.GraphContinuationSum

/-! # Exact loss of transfer continuations at small delays

There is at most one lost continuation. Only the three backward steps
within a row block or a signal pair can contribute, all at delay zero.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Continuation

open Reading Grid.Replicate Grid.Replicate.Blocks
open Lift ThreeWordCodes ThreeWordCodes.WordSeries Finset
open scoped ThreeWordCodes.WordSeries Classical

variable {I H : Type} {A : Grid.Axis I H} {v : View} {n : ℕ}

def late : Node I H → Option (Node I H)
  | .m i => some (.a i)
  | .b i => some (.z i)
  | .delta t => some (.signal t)
  | _ => none

theorem lost_iff (A : Grid.Axis I H) (u w : Node I H) (k : ℕ) :
    reaches A u w ∧ k < outerCost u w ↔ k = 0 ∧ late u = some w := by
  constructor
  · rintro ⟨h,lt⟩
    cases u with
    | origin | c _ | signal _ | a _ | z _ =>
      change k < 0 at lt
      omega
    | m i =>
      rcases h with rfl|rfl|⟨t,_,rfl⟩ <;> simp [outerCost,late] at lt ⊢
      omega
    | b i =>
      rcases h with rfl|rfl|rfl <;> simp [outerCost,late] at lt ⊢
      omega
    | delta t =>
      rcases h with rfl|rfl <;> simp [outerCost,late] at lt ⊢
      omega
  · rintro ⟨rfl,h⟩
    cases u <;> simp [late] at h <;> subst w <;> simp [reaches,outerCost]

variable (R : Represents A v) (d : Bool)

def loss (u : Node I (Graph.Copy A)) (k : ℕ) : Series (Node I H) :=
  match late u with
  | some w => if k = 0 then poly {after R d w} else 0
  | none => 0

theorem loss_coefficient (u : Node I (Graph.Copy A)) (k : ℕ) (y : Word (Node I H)) :
    loss R d u k y =
      if k = 0 ∧ ∃ w, late u = some w ∧ after R d w = y then 1 else 0 := by
  cases h : late u with
  | none => simp [loss,h]
  | some w =>
    by_cases hk : k = 0 <;> simp [loss,h,hk,poly,eq_comm]

variable [Fintype (Node I (Graph.Copy A))]

theorem actual_add_loss (u : Node I (Graph.Copy A)) (k : ℕ) (y : Word (Node I H)) :
    actual R d u k y + loss R d u k y = stable R d u y := by
  have lost :
      loss R d u k y =
        ∑ w ∈ univ.filter (fun w => reaches (outerAxis A) u w ∧ k < outerCost u w),
          poly {after R d w} y := by
    simp only [lost_iff]
    cases e : late u with
    | none => simp [loss,e]
    | some w =>
      by_cases hk : k = 0
      · simp [loss,e,hk,sum_filter]
      · simp [loss,e,hk]
  rw [lost,actual,stable,sum_filter,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  split_ifs <;> first | omega | grind

theorem correction_eq (u : Node I (Graph.Copy A)) (k : ℕ) (y : Word (Node I H)) :
    stable R d u y - actual R d u k y = loss R d u k y := by
  rw [← actual_add_loss R d u k y,Nat.add_sub_cancel_left]

theorem actual_positive (u : Node I (Graph.Copy A)) {k : ℕ} (hk : 0 < k) :
    actual R d u k = stable R d u := by
  funext y
  have e := actual_add_loss R d u k y
  simpa [loss_coefficient,hk.ne'] using e

end CodeCompletion.GraphCode.Continuation
