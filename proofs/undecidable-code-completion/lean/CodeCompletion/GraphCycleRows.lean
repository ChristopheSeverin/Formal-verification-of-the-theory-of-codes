module

public import CodeCompletion.GraphCycleVisibility

/-! # Exact inner visibility at the central bridge

A row frame embeds the abstract markers of the central table in the
numbered cycle. It preserves all the Q destinations of each of its
vertices. We calculate the literal costs, including the two delayed
families of left markers, directly on this embedding.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode

open Reading Grid.Replicate Grid.Replicate.Blocks Lift.Central
open Lift.Cycle (Orders Numbering Visible)
open scoped Classical

variable {I H G : Type} {A : Grid.Axis I H} {v : View} {n : ℕ}

def frame (i : I) : Marker H → Node I H
  | .m => .m i
  | .a => .a i
  | .b => .b i
  | .z => .z i
  | .c => .c i
  | .beta => .signal (.inr i)
  | .f => .delta (.inr i)
  | .signal a => .signal (.inl a)
  | .delta a => .delta (.inl a)

theorem frame_inj (i : I) : Function.Injective (frame (H := H) i) := by
  intro x y he
  cases x <;> cases y <;> simp [frame] at he ⊢ <;> assumption

def observed (s : Finset H) : Row H → Marker H → Prop
  | .ordinary, .signal a => a ∈ s
  | .ordinary, .m | .ordinary, .a | .ordinary, .beta => True
  | .twin, .m | .twin, .b | .twin, .z => True
  | .rigid, .c | .rigid, .a => True
  | .control, .beta | .control, .f => True
  | .priv a, .delta b | .priv a, .signal b => a = b
  | _, _ => False

theorem reach_frame (A : Grid.Axis I H) (i : I) (x y : Marker H) :
    reaches A (frame i x) (frame i y) ↔ observed (A.row i) (classOf x) y := by
  cases x <;> cases y <;> simp [frame,reaches,observed,hits,classOf,eq_comm]

theorem frame_closed (i : I) (x : Marker H) (w : Node I H) :
    reaches A (frame i x) w ↔
      ∃ y, observed (A.row i) (classOf x) y ∧ frame i y = w := by
  constructor
  · intro hm
    suffices ∃ y, frame i y = w by
      obtain ⟨y,rfl⟩ := this
      exact ⟨y,(reach_frame _ _ _ _).mp hm,rfl⟩
    cases x with
    | m | a =>
      rcases hm with rfl|rfl|⟨(a|j),h,rfl⟩
      · exact ⟨.m,rfl⟩
      · exact ⟨.a,rfl⟩
      · exact ⟨.signal a,rfl⟩
      · change i = j at h
        subst j
        exact ⟨.beta,rfl⟩
    | b | z =>
      rcases hm with rfl|rfl|rfl
      · exact ⟨.m,rfl⟩
      · exact ⟨.b,rfl⟩
      · exact ⟨.z,rfl⟩
    | c =>
      rcases hm with rfl|rfl
      · exact ⟨.c,rfl⟩
      · exact ⟨.a,rfl⟩
    | beta | f =>
      rcases hm with rfl|rfl
      · exact ⟨.f,rfl⟩
      · exact ⟨.beta,rfl⟩
    | signal a | delta a =>
      rcases hm with rfl|rfl
      · exact ⟨.delta a,rfl⟩
      · exact ⟨.signal a,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact (reach_frame _ _ _ _).mpr hy

def literal (period : H → ℕ) : Marker H → Marker G → ℕ
  | .beta, .z => 1
  | .delta a, .b => period a
  | _, _ => 0

def eta (A : Grid.Axis I H) (i : I) (a : H) := Grid.offset (A.variant i a)

theorem frame_right (A : Grid.Axis I H) (n : ℕ) (i : I) (x y : Marker H)
    (h : observed (A.row i) (classOf x) y) :
    innerCost false A n (frame i x) (frame i y) =
      rightCost (eta A i) (A.period n) x y := by
  cases x <;> cases y <;> first | rfl | exact False.elim h

theorem frame_left (n : ℕ) (i : I) (x y : Marker H) (target : Marker G)
    (h : observed (A.row i) (classOf x) y) :
    innerCost true A n (frame i x) (frame i y) + literal (A.period n) y target =
      leftCost (eta A i) (A.period n) x y target := by
  cases x <;> cases y <;> simp only [observed,classOf] at h
  all_goals try rfl
  all_goals try subst_vars
  all_goals cases target <;> simp [frame,innerCost,literal,leftCost]

/-- At every active residue the first appearance is at the contact
cost plus the literal delay. -/
theorem shifted_criterion {p c d k r : ℕ} (hk : k < p) :
    Visible p c (r+k) d ↔ c + r ≤ d ∧ (d - (c+r)) % p = k := by
  rw [← Visible.natural hk]
  unfold Visible
  simp only [Nat.add_assoc]

theorem frame_order (hn : 2 ≤ n) (hr : RigidFirst A) (i : I) (x : Marker H) :
    (innerOrders A hn hr).order (frame i x) = match x with
      | .m | .b | .delta _ => n
      | .signal a => A.period n a
      | _ => 1 := by cases x <;> rfl

namespace Represents

variable (R : Represents A v) (hn : 2 ≤ n) (hr : RigidFirst A)

theorem frame_weight (b : Bool) (i : I) (x y : Marker H) (d k r : ℕ)
    (hk : k < (innerOrders A hn hr).order (frame i y)) :
    let cost := innerCost b A n (frame i x) (frame i y) + r
    let p := (innerOrders A hn hr).order (frame i y)
    (R.numbering (zone b)).markerWeight (innerOrders A hn hr) (frame i x) (frame i y) d (r+k) =
      if observed (A.row i) (classOf x) y ∧ cost ≤ d ∧ (d-cost)%p = k then 1 else 0 := by
  refine (R.inner_marker b hn hr (frame i) (fun _ => r+k) (frame i x) d y).trans ?_
  simp only [Timing.live,timing,reach_frame,shifted_criterion hk]

theorem frame_weight_left (i : I) (x y : Marker H) (target : Marker G) (d k : ℕ)
    (hk : k < (innerOrders A hn hr).order (frame i y)) :
    let cost := leftCost (eta A i) (A.period n) x y target
    let p := (innerOrders A hn hr).order (frame i y)
    (R.numbering .left).markerWeight (innerOrders A hn hr) (frame i x) (frame i y) d
        (literal (A.period n) y target+k) =
      if observed (A.row i) (classOf x) y ∧ cost ≤ d ∧ (d-cost)%p = k then 1 else 0 := by
  refine (R.frame_weight hn hr true i x y d k (literal (A.period n) y target) hk).trans ?_
  by_cases h : observed (A.row i) (classOf x) y
  · simp only [frame_left n i x y target h]
  · simp [h]

theorem frame_weight_right (i : I) (x y : Marker H) (d k : ℕ)
    (hk : k < (innerOrders A hn hr).order (frame i y)) :
    let cost := rightCost (eta A i) (A.period n) x y
    let p := (innerOrders A hn hr).order (frame i y)
    (R.numbering .right).markerWeight (innerOrders A hn hr) (frame i x) (frame i y) d k =
      if observed (A.row i) (classOf x) y ∧ cost ≤ d ∧ (d-cost)%p = k then 1 else 0 := by
  have eq := R.frame_weight hn hr false i x y d k 0 hk
  rw [Nat.zero_add] at eq
  refine eq.trans ?_
  by_cases h : observed (A.row i) (classOf x) y
  · simp only [frame_right A n i x y h,Nat.add_zero]
  · simp [h]

end Represents

/-- The neutral origin occupies the master slot of an absent signal. -/
def mark : Node I H → Marker (Option H)
  | .origin => .delta none
  | .a _ => .a
  | .b _ => .b
  | .c _ => .c
  | .z _ => .z
  | .m _ => .m
  | .signal (.inl h) => .signal (some h)
  | .delta (.inl h) => .delta (some h)
  | .signal (.inr _) => .beta
  | .delta (.inr _) => .f

/-- Only phases in a row block or a control pair require a row index. -/
def row [Nonempty I] : Node I H → I
  | .a i | .b i | .c i | .z i | .m i | .signal (.inr i) | .delta (.inr i) => i
  | _ => Classical.arbitrary _

theorem absent (u : Node I H) : mark u ≠ .signal none := by
  rcases u with _|i|i|i|i|i|(h|i)|(h|i) <;> simp [mark]

section Sum

open Finset
variable [Nonempty I] [Fintype (Node I H)]

omit [Nonempty I] in
private theorem ordinary_sum (A : Grid.Axis I H) (i : I) (f : Marker (Option H) → ℕ) :
    (∑ w ∈ univ.filter (reaches A (.m i)), f (mark w)) =
      see ((A.row i).image some) .ordinary f := by
  let g : H → Node I H := fun h => .signal (.inl h)
  have he : univ.filter (reaches A (.m i)) =
      insert (.m i) (insert (.a i) (insert (.signal (.inr i)) ((A.row i).image g))) := by
    ext w
    simp only [mem_filter,mem_univ,true_and,reaches,mem_insert,mem_image]
    constructor
    · rintro (rfl|rfl|⟨(h|j),ht,rfl⟩)
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inr ⟨h,ht,rfl⟩))
      · change i = j at ht
        subst j
        exact .inr (.inr (.inl rfl))
    · rintro (rfl|rfl|rfl|⟨h,ha,rfl⟩)
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr ⟨.inr i,rfl,rfl⟩)
      · exact .inr (.inr ⟨.inl h,ha,rfl⟩)
  rw [he,sum_insert (by simp [g]),sum_insert (by simp [g]),sum_insert (by simp [g]),
    sum_image (by intro a _ b _ eq; simpa [g] using eq),see,
    sum_image (by intro a _ b _ eq; exact Option.some.inj eq)]
  simp [g,mark,Nat.add_assoc]

/-- Group precisely the Q destinations by their abstract central marker.
The neutral row has no signal paired with its master. -/
theorem sum_reaches (A : Grid.Axis I H) (u : Node I H) (f : Marker (Option H) → ℕ)
    (hf : f (.signal none) = 0) :
    (∑ w ∈ univ.filter (reaches A u), f (mark w)) =
      see ((A.row (row u)).image some) (classOf (mark u)) f := by
  cases u with
  | origin =>
    have e : univ.filter (reaches A .origin) = {.origin} := by ext; simp [reaches]
    rw [e]
    simp [mark,classOf,see,hf]
  | m i | a i => exact ordinary_sum A i f
  | c i =>
    have e : univ.filter (reaches A (.c i)) = {.c i,.a i} := by ext; simp [reaches]
    rw [e]
    simp [mark,classOf,see]
  | b i | z i =>
    have e : univ.filter (reaches A (.b i)) = {.m i,.b i,.z i} := by ext; simp [reaches]
    change (∑ w ∈ univ.filter (reaches A (.b i)), f (mark w)) = see _ .twin f
    rw [e]
    simp [mark,see,Nat.add_assoc]
  | signal t | delta t =>
    have e : univ.filter (reaches A (.signal t)) = {.signal t,.delta t} := by
      ext; simp [reaches,or_comm]
    change (∑ w ∈ univ.filter (reaches A (.signal t)), f (mark w)) = _
    rw [e]
    cases t <;> simp [mark,classOf,see]

end Sum
end CodeCompletion.GraphCode
