module

public import CodeCompletion.LiftCentral
public import CodeCompletion.LiftRoutes

/-! # Stable contacts for the central edge

A slice fixes the indices of an ordinary row on each side and a residue
for every signal. The incidences only occur in the two finite sums.
The neutral row is treated as a private row with a zero signal, so it
requires no exception to the rules for the private master.
-/

@[expose] public section
noncomputable section
namespace CodeCompletion.Lift.Central

open Finset

variable {H G I J : Type*}

/-- X, with its two ordinary-row shifts already applied. -/
structure Slice (H G : Type*) where
  left : Finset H
  right : Finset G
  X : H → G → ℕ
  special : (∑ h ∈ left, ∑ g ∈ right, X h g) = 1
  row : ∀ h, (∑ g ∈ right, X h g) ≤ 1
  col : ∀ g, (∑ h ∈ left, X h g) ≤ 1
  bit : ∀ h g, X h g ≤ 1

/-- Shifted rectangle equation. A signal absent from the incidence lists
must be zero, allowing the two artificial signals at the origins. -/
structure Rectangle (I J H G : Type*) where
  left : I → Finset H
  right : J → Finset G
  eta : I → H → ℤ
  eta' : J → G → ℤ
  X : H → G → ℤ → ℤ → ℕ
  absent_left : ∀ h, (∀ i, h ∉ left i) → ∀ g k e, X h g k e = 0
  absent_right : ∀ g, (∀ j, g ∉ right j) → ∀ h k e, X h g k e = 0
  special : ∀ i j d e, (∑ h ∈ left i, ∑ g ∈ right j,
    X h g (d - eta i h) (e - eta' j g)) = 1

namespace Rectangle

variable (R : Rectangle I J H G)

def C (h : H) (j : J) (k e : ℤ) := ∑ g ∈ R.right j, R.X h g k (e - R.eta' j g)
def C' (i : I) (g : G) (d k : ℤ) := ∑ h ∈ R.left i, R.X h g (d - R.eta i h) k

theorem C_le (h : H) (j : J) (k e : ℤ) : R.C h j k e ≤ 1 := by
  by_cases hit : ∃ i, h ∈ R.left i
  · obtain ⟨i,hi⟩ := hit
    have le := single_le_sum (s := R.left i)
      (f := fun a => R.C a j (k + R.eta i h - R.eta i a) e)
      (fun _ _ => Nat.zero_le _) hi
    rw [add_sub_cancel_right] at le
    exact le.trans (R.special i j (k + R.eta i h) e).le
  · simp [C,R.absent_left h (not_exists.mp hit)]

theorem C'_le (i : I) (g : G) (d k : ℤ) : R.C' i g d k ≤ 1 := by
  by_cases hit : ∃ j, g ∈ R.right j
  · obtain ⟨j,hj⟩ := hit
    have le := single_le_sum (s := R.right j)
      (f := fun a => R.C' i a d (k + R.eta' j g - R.eta' j a))
      (fun _ _ => Nat.zero_le _) hj
    rw [add_sub_cancel_right] at le
    have eq := R.special i j d (k + R.eta' j g)
    rw [sum_comm] at eq
    exact le.trans eq.le
  · simp [C',R.absent_right g (not_exists.mp hit)]

theorem X_le (h : H) (g : G) (k e : ℤ) : R.X h g k e ≤ 1 := by
  by_cases hit : ∃ j, g ∈ R.right j
  · obtain ⟨j,hj⟩ := hit
    have le := single_le_sum (s := R.right j)
      (f := fun a => R.X h a k (e + R.eta' j g - R.eta' j a))
      (fun _ _ => Nat.zero_le _) hj
    rw [add_sub_cancel_right] at le
    exact le.trans (R.C_le h j k (e + R.eta' j g))
  · simp [R.absent_right g (not_exists.mp hit)]

def slice (i : I) (j : J) (d e : ℤ) : Slice H G where
  left := R.left i
  right := R.right j
  X h g := R.X h g (d - R.eta i h) (e - R.eta' j g)
  special := R.special i j d e
  row h := R.C_le h j _ _
  col g := R.C'_le i g _ _
  bit h g := R.X_le h g _ _

/-- The extra delay of a private master does not alter the chosen bit. -/
theorem C_period (h : H) (j : J) (k e p : ℤ)
    (periodic : ∀ g d t, R.X h g (d+p) t = R.X h g d t) :
    R.C h j (k+p) e = R.C h j k e := by simp [C,periodic]

end Rectangle

inductive Marker (H : Type*)
  | m | a | b | z | c | f | beta | signal (h : H) | delta (h : H)

inductive Row (H : Type*)
  | ordinary | twin | rigid | control | priv (h : H)

/-- Sum over the phases visible to this row after stabilization. -/
def see (s : Finset H) (u : Row H) (F : Marker H → ℕ) : ℕ :=
  match u with
  | .ordinary => F .m + F .a + F .beta + ∑ h ∈ s, F (.signal h)
  | .twin => F .m + F .b + F .z
  | .rigid => F .c + F .a
  | .control => F .beta + F .f
  | .priv h => F (.signal h) + F (.delta h)

namespace Slice

variable (D : Slice H G)

def C (h : H) := ∑ g ∈ D.right, D.X h g
def C' (g : G) := ∑ h ∈ D.left, D.X h g

/-- The nine fixed contacts, the ordinary matrix, and the private choices.
Here the delayed master in the b column is indexed by its visible residue. -/
def entry : Marker H → Marker G → ℕ
  | .c, .a | .f, .beta | .z, .a | .beta, .c | .a, .f | .beta, .z
  | .c, .z | .z, .f | .z, .z => 1
  | .signal h, .signal g => D.X h g
  | .delta _, .c | .delta _, .f => 1
  | .delta h, .m => 1 - D.C h
  | .delta h, .b => D.C h
  | .c, .delta _ | .f, .delta _ => 1
  | .m, .delta g => 1 - D.C' g
  | .b, .delta g => D.C' g
  | .delta h, .delta g => 1 - D.X h g
  | _, _ => 0

def count (u : Row H) (v : Row G) (f : Marker H → Marker G → ℕ) :=
  see D.left u (fun x => see D.right v (f x))

/-- The stable row intersection table, including pairs of private rows. -/
theorem unique_stable (u : Row H) (v : Row G) : D.count u v D.entry = 1 := by
  have l (h : H) := Nat.add_sub_of_le (D.row h)
  have l' (h : H) := Nat.sub_add_cancel (D.row h)
  have r' (g : G) := Nat.sub_add_cancel (D.col g)
  have x (h : H) (g : G) := Nat.add_sub_of_le (D.bit h g)
  cases u <;> cases v <;> simp [count,see,entry,C,C',D.special,l,l',r',x]


end Slice

def classOf : Marker H → Row H
  | .m | .a => .ordinary
  | .b | .z => .twin
  | .c => .rigid
  | .beta | .f => .control
  | .delta h | .signal h => .priv h

/-- Missing coefficient at a given cost. -/
def early (d cost : ℕ) := if d < cost then 1 else 0

/-- Left visibility costs. The two special columns are z against the
literal delay-one control and b against the delayed private master. -/
def leftCost (eta period : H → ℕ) : Marker H → Marker H → Marker G → ℕ
  | .m, .a, _ => 1
  | .m, .signal h, _ | .a, .signal h, _ => eta h
  | .m, .beta, .z | .a, .beta, .z | .f, .beta, .z => 2
  | .m, .beta, _ | .a, .beta, _ | .f, .beta, _ => 1
  | .beta, .beta, .z | .b, .z, _ => 1
  | .delta h, .signal _, _ => period h
  | .delta h, .delta _, .b | .signal h, .delta _, .b => period h
  | _, _, _ => 0

private theorem see_add (s : Finset H) (u : Row H) (f g : Marker H → ℕ) :
    see s u (fun x => f x + g x) = see s u f + see s u g := by
  cases u <;> simp only [see,sum_add_distrib] <;> omega

namespace Slice
variable (D : Slice H G) (eta period : H → ℕ)

/-- Column deficit before stabilization. -/
def deficit (u : Marker H) (v : Row G) (d : ℕ) :=
  1 - D.count (classOf u) v (fun x y =>
    D.entry x y * (1 - early d (leftCost eta period u x y)))

theorem deficit_eq (u : Marker H) (v : Row G) (d : ℕ) :
    D.deficit eta period u v d =
      D.count (classOf u) v (fun x y =>
        D.entry x y * early d (leftCost eta period u x y)) := by
  let f (x : Marker H) (y : Marker G) :=
    D.entry x y * (1 - early d (leftCost eta period u x y))
  let g (x : Marker H) (y : Marker G) :=
    D.entry x y * early d (leftCost eta period u x y)
  have e : (fun x y => f x y + g x y) = D.entry := by
    funext x y
    unfold f g early
    split <;> simp
  have eq : D.count (classOf u) v f + D.count (classOf u) v g = 1 := by
    unfold count
    rw [← see_add]
    simp only [← see_add]
    rw [show (fun x => see D.right v (fun y => f x y + g x y)) =
      (fun x => see D.right v (D.entry x)) from congrArg
        (fun k : Marker H → Marker G → ℕ => fun x => see D.right v (k x)) e]
    exact D.unique_stable _ _
  exact Nat.sub_eq_of_eq_add' eq.symm

def Drow (d : ℕ) := ∑ h ∈ D.left, D.C h * early d (eta h)
def Dg (d : ℕ) (g : G) := ∑ h ∈ D.left, D.X h g * early d (eta h)


/-- Exact deficits in the five stable column types. -/
def table (d : ℕ) : Marker H → Row G → ℕ
  | .m, .ordinary | .a, .ordinary => D.Drow eta d
  | .m, .twin | .a, .twin | .f, .twin => early d 2
  | .m, .rigid | .a, .rigid | .m, .control | .f, .rigid => early d 1
  | .m, .priv g | .a, .priv g => D.Dg eta d g
  | .b, .ordinary | .b, .twin | .b, .rigid | .b, .control | .beta, .twin => early d 1
  | .delta h, .ordinary | .delta h, .twin | .signal h, .twin => D.C h * early d (period h)
  | .delta h, .priv g => D.X h g * early d (period h)
  | _, _ => 0

/-- Compute every deficit directly from the nine fixed contacts and the
private choices by summing the markers whose cost exceeds d. -/
theorem exact_delays (u : Marker H) (v : Row G) (d : ℕ) :
    D.deficit eta period u v d = D.table eta period d u v := by
  rw [deficit_eq]
  have zero : early d 0 = 0 := by simp [early]
  cases u <;> cases v <;>
    simp [count,classOf,see,entry,leftCost,table,Drow,Dg,zero,C,Finset.sum_mul]


/-- The active signal on the left of the exact-one equation. Its identity
works simultaneously for all threshold tests at the fixed slice. -/
theorem active : ∃ h ∈ D.left, D.C h = 1 ∧ (∀ t ∈ D.left, t ≠ h → D.C t = 0) ∧
    ∀ d, D.Drow eta d = early d (eta h) := by
  classical
  have total : ∑ h ∈ D.left, D.C h = 1 := D.special
  obtain ⟨h,hh,hc⟩ : ∃ h ∈ D.left, D.C h ≠ 0 := by
    by_contra! hz
    rw [sum_eq_zero hz] at total
    contradiction
  have split : D.C h + ∑ t ∈ D.left.erase h, D.C t = 1 :=
    (add_sum_erase _ _ hh).trans total
  have one : D.C h = 1 := by omega
  have others (t : H) (ht : t ∈ D.left) (ne : t ≠ h) : D.C t = 0 := by
    have le : D.C t ≤ ∑ a ∈ D.left.erase h, D.C a :=
      single_le_sum (f := D.C) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ne,ht⟩)
    omega
  refine ⟨h,hh,one,others,?_⟩
  intro d
  unfold Drow
  rw [sum_eq_single_of_mem h hh]
  · simp [one]
  · exact fun t ht ne => by simp [others t ht ne]

theorem twin_ge (bound : ∀ h ∈ D.left, eta h ≤ 2) (u : Marker H) (d : ℕ) :
    D.deficit eta period u .ordinary d ≤ D.deficit eta period u .twin d := by
  obtain ⟨h,hh,_,_,he⟩ := D.active eta
  have le : D.Drow eta d ≤ early d 2 := by
    have := bound h hh
    rw [he d]
    unfold early
    split_ifs <;> omega
  rw [exact_delays,exact_delays]
  cases u <;> simp [table,le]

/-- At each positive gap, the difference between the twin and ordinary
columns on an a row is nonzero only at gap two and for an active delay one. -/
theorem twin_difference (low : ∀ h ∈ D.left, 1 ≤ eta h)
    (bound : ∀ h ∈ D.left, eta h ≤ 2) :
    ∃ h ∈ D.left, D.C h = 1 ∧ ∀ d,
      D.deficit eta period .a .twin d - D.deficit eta period .a .ordinary d =
      if d = 1 ∧ eta h = 1 then 1 else 0 := by
  obtain ⟨h,hh,hc,_,he⟩ := D.active eta
  have lo := low h hh
  have hi := bound h hh
  refine ⟨h,hh,hc,fun d => ?_⟩
  rw [exact_delays,exact_delays,table,table,he]
  unfold early
  split_ifs <;> omega

/-- An empty artificial signal yields the neutral column. -/
theorem neutral (g : G) (hz : ∀ h, D.X h g = 0) (u : Marker H) (d : ℕ) :
    D.deficit eta period u (.priv g) d = 0 := by
  rw [exact_delays]
  cases u <;> simp [table,Dg,hz]

end Slice

/-- The ordinary and twin rows share their master. -/
def virtual : Virtual (Row G) where
  parent
    | .twin => some .ordinary
    | _ => none
  short := by
    intro s t h
    cases s <;> cases h
    rfl

theorem Slice.monotone (D : Slice H G) (eta period : H → ℕ)
    (bound : ∀ h ∈ D.left, eta h ≤ 2)
    (u : Marker H) (d : ℕ) (s t : Row G) (h : virtual.parent s = some t) :
    D.deficit eta period u t d ≤ D.deficit eta period u s d := by
  cases s <;> cases h
  exact D.twin_ge eta period bound _ _

/-- On the right every marker is natural. The control follows the row
block, so its cost from ordinary starts is zero. -/
def rightCost (eta period : G → ℕ) : Marker G → Marker G → ℕ
  | .m, .signal g | .a, .signal g => eta g
  | .m, .a | .b, .z | .f, .beta => 1
  | .delta g, .signal _ => period g
  | _, _ => 0

/-- Types of left markers lost by a late right contact. The two signal
positions need not always contribute since their entry is a matrix bit. -/
def loss (eta period : G → ℕ) (d : ℕ) : Marker G → Marker H → Marker G → Prop
  | .m, .signal _, .signal g | .a, .signal _, .signal g => d < eta g
  | .m, .c, .a | .m, .z, .a => d = 0
  | .b, .beta, .z | .b, .c, .z | .b, .z, .z => d = 0
  | .delta g, .signal _, .signal _ => d < period g
  | .f, .f, .beta => d = 0
  | _, _, _ => False

theorem loss_iff (D : Slice H G) (eta period : G → ℕ) (d : ℕ)
    (u : Marker G) (x : Marker H) (y : Marker G) (hit : 0 < D.entry x y) :
    d < rightCost eta period u y ↔ loss eta period d u x y := by
  unfold rightCost
  split
  all_goals first
    | (cases x <;> simp [Slice.entry,loss] at hit ⊢ <;> omega)
    | (cases u <;> cases y <;> simp_all [loss])


/-- A natural private-master index has a unique delayed representative
as soon as the literal delay p has been paid. -/
theorem shifted_visible {n p d : ℕ} (hn : 0 < n) :
    (∃ k, k < n ∧ Cycle.Visible n 0 (k+p) d) ↔ p ≤ d := by
  constructor
  · rintro ⟨k,_,q,h⟩
    omega
  · intro hd
    obtain ⟨k,⟨hk,q,he⟩,_⟩ := Cycle.Visible.unique_natural hn hd
    exact ⟨k,hk,q,by omega⟩

/-- The selected bit on the delayed private master is the value at d,
even though the literal stored marker is k+p. -/
theorem delayed_bit {n p d : ℕ} (hn : 0 < n) (dvd : p ∣ n)
    (b : ℕ → ℕ) (periodic : ∀ i, b (i%p) = b i) :
    (∃ k, k < n ∧ Cycle.Visible n 0 (k+p) d ∧ b k = 1) ↔ p ≤ d ∧ b d = 1 := by
  have eq (k : ℕ) (vis : Cycle.Visible n 0 (k+p) d) : b d = b k := by
    obtain ⟨q,hq⟩ := vis
    have e : d % p = k % p := by
      obtain ⟨a,rfl⟩ := dvd
      have h : d = k + p * (1 + a*q) := by
        rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc]
        omega
      rw [h,Nat.add_mul_mod_self_left]
    exact (periodic d).symm.trans ((congrArg b e).trans (periodic k))
  constructor
  · rintro ⟨k,hk,hv,hb⟩
    exact ⟨(shifted_visible hn).mp ⟨k,hk,hv⟩,(eq k hv).trans hb⟩
  · rintro ⟨hd,hb⟩
    obtain ⟨k,hk,hv⟩ := (shifted_visible hn).mpr hd
    exact ⟨k,hk,hv,(eq k hv).symm.trans hb⟩

end CodeCompletion.Lift.Central
