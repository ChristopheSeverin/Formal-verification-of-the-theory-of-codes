module

public import CodeCompletion.GraphCycleContacts

/-! # Visibility costs from the actual cyclic positions

On the left all inner signal blocks precede the rows. On the right
only ordinary signals do. On an outer cycle neither type precedes the
rows. All remaining wraps are local to a single consecutive block.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode

open Reading Grid.Replicate Grid.Replicate.Blocks
open Lift.Cycle (Orders Numbering)
open scoped Classical

variable {I H : Type} {A : Grid.Axis I H} {v : View} {n : ℕ}

def signalWrap (s : Zone) : H ⊕ I → ℕ
  | .inl _ => match s with | .left | .right => 1 | .outer => 0
  | .inr _ => match s with | .left => 1 | .right | .outer => 0

def wrap (s : Zone) : Node I H → Node I H → ℕ
  | .m _, .a _ | .b _, .z _ | .delta _, .signal _ => 1
  | .m _, .signal t | .a _, .signal t => signalWrap s t
  | _, _ => 0

namespace Represents
variable (R : Represents A v) (s : Zone)

theorem pos_ne_zero (x : Node I H) (h : x ≠ .origin) : (R.route s).pos x ≠ 0 :=
  fun e => h ((R.route s).inj (e.trans (R.route_zero s).symm))

theorem extra_to_origin {u w : Node I H} (h : reaches A u w) :
    (R.route s).extra u w .origin = (R.route s).cross u w := by
  by_cases hu : u = .origin
  · subst u
    change w = .origin at h
    subst w
    simp [Lift.Cycle.Layout.extra,Lift.Cycle.Layout.cross]
  have hw : w ≠ .origin := by
    rintro rfl
    cases u <;> simp [reaches] at h hu
  have hp := R.pos_ne_zero s _ hu
  have hq := R.pos_ne_zero s _ hw
  unfold Lift.Cycle.Layout.extra Lift.Cycle.Layout.cross
  rw [R.route_zero]
  split_ifs <;> omega

theorem signal_wrap (i : I) (t : H ⊕ I) :
    (R.route s).cross (.m i) (.signal t) = signalWrap s t ∧
    (R.route s).cross (.a i) (.signal t) = signalWrap s t := by
  have := (R.route s).ca i
  have := (R.route s).az i
  have := (R.route s).zb i
  have := (R.route s).bm i
  have := (R.route s).sd t
  unfold Lift.Cycle.Layout.cross
  cases s with
  | left =>
    rcases t with a | j
    · have h := R.signal_block true a i
      unfold zone at h
      simp only [↓reduceIte] at h
      simp only [signalWrap]
      split_ifs <;> omega
    · have := R.left_control_block j i
      simp only [signalWrap]
      split_ifs <;> omega
  | right =>
    rcases t with a | j
    · have h := R.signal_block false a i
      simp [zone] at h
      simp only [signalWrap]
      split_ifs <;> omega
    · have := R.right_control_block j i
      simp only [signalWrap]
      split_ifs <;> omega
  | outer =>
    have := R.outer_signal_block t i
    rcases t with a | j <;> simp only [signalWrap] <;> split_ifs <;> omega

theorem extra_eq_wrap {u w : Node I H} (h : reaches A u w) :
    (R.route s).extra u w .origin = wrap s u w := by
  rw [R.extra_to_origin s h]
  cases u with
  | origin =>
    change w = .origin at h
    subst w
    simp [Lift.Cycle.Layout.cross,wrap]
  | m i | a i =>
    have := (R.route s).az i
    have := (R.route s).zb i
    have := (R.route s).bm i
    rcases h with rfl|rfl|⟨t,_,rfl⟩
    · simp only [Lift.Cycle.Layout.cross,wrap]; split <;> omega
    · simp only [Lift.Cycle.Layout.cross,wrap]; split <;> omega
    · first | exact (R.signal_wrap s i t).1 | exact (R.signal_wrap s i t).2
  | b i | z i =>
    have := (R.route s).zb i
    have := (R.route s).bm i
    rcases h with rfl|rfl|rfl <;> simp only [Lift.Cycle.Layout.cross,wrap] <;> split <;> omega
  | c i =>
    have := (R.route s).ca i
    rcases h with rfl|rfl <;> simp only [Lift.Cycle.Layout.cross,wrap] <;> split <;> omega
  | delta t | signal t =>
    have := (R.route s).sd t
    rcases h with rfl|rfl <;> simp only [Lift.Cycle.Layout.cross,wrap] <;> split <;> omega

end Represents

/-- Cost including the delay in the Q arc but excluding any extra
delay on a marker itself. A true direction bit denotes the left. -/
def innerCost (d : Bool) (A : Grid.Axis I H) (n : ℕ) : Node I H → Node I H → ℕ
  | .m _, .a _ | .b _, .z _ | .delta (.inr _), .signal _ => 1
  | .m i, .signal (.inl h) | .a i, .signal (.inl h) => Grid.offset (A.variant i h)
  | .m _, .signal (.inr _) | .a _, .signal (.inr _) => d.toNat
  | .delta (.inl h), .signal _ => A.period n h
  | _, _ => 0

def outerCost : Node I H → Node I H → ℕ
  | .m _, .a _ | .b _, .z _ | .delta _, .signal _ => 1
  | _, _ => 0

theorem inner_sum (d : Bool) (hn : 2 ≤ n) (hr : RigidFirst A) (u w : Node I H) :
    qDelay (innerOrders A hn hr) (kappa A) u w + wrap (zone d) u w = innerCost d A n u w := by
  cases u with
  | m i | a i =>
    cases w with
    | signal t =>
      rcases t with h|j
      · cases d <;> exact offset_eq _
      · cases d <;> rfl
    | _ => rfl
  | delta t =>
    cases w with
    | signal _ =>
      rcases t with h|j
      · let _ : NeZero n := ⟨by omega⟩
        exact Nat.sub_add_cancel (A.period_pos h)
      · rfl
    | _ => cases t <;> rfl
  | _ => cases w <;> rfl

theorem wrap_outer (u w : Node I H) : wrap .outer u w = outerCost u w := by
  cases u <;> cases w <;> try rfl
  all_goals rename_i t; cases t <;> rfl

namespace Represents
variable (R : Represents A v)

theorem inner_cost (d : Bool) (hn : 2 ≤ n) (hr : RigidFirst A)
    {u w : Node I H} {j : ℕ} (hj : Lift.Cycle.Numbering.right (innerOrders A hn hr) u w j) :
    j + (R.route (zone d)).extra u w .origin = innerCost d A n u w := by
  obtain ⟨h,rfl⟩ := (inner_q_iff hn hr u w j).mp hj
  rw [R.extra_eq_wrap _ h,inner_sum]

theorem outer_cost {u w : Node I (Graph.Copy A)} {j : ℕ}
    (hj : Lift.Cycle.Numbering.right (outerOrders A) u w j) :
    j + (R.outer.route .outer).extra u w .origin = outerCost u w := by
  obtain ⟨h,rfl⟩ := (outer_q_iff u w j).mp hj
  rw [R.outer.extra_eq_wrap _ h,wrap_outer,Nat.zero_add]

end Represents
end CodeCompletion.GraphCode
