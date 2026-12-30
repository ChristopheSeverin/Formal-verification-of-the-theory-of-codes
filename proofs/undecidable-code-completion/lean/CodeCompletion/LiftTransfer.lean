module

public import CodeCompletion.LiftCentralAllocation
public import CodeCompletion.Attachments
public import Mathlib.Data.Fintype.BigOperators

/-! # Attaching the outer cycles

For a fixed positive gap and a fixed exit tail, all row equations must
use the same allocation on the signal copies shared by several rows.
A copy is indexed by a signal and its delay variant. Unused variants
are assigned zero. In this file d counts turns *after* the first turn.
-/

@[expose] public section
noncomputable section

namespace CodeCompletion.Lift.Transfer

open Finset Central
open scoped Classical

variable {I J H G : Type*}

abbrev Copy (I H : Type*) := (H × Bool) ⊕ I

def lag (s : Bool) : ℕ := if s then 2 else 1

structure Axis (I H : Type*) where
  row : I → Finset H
  variant : I → H → Bool

namespace Axis

variable (A : Axis I H)

def eta (i : I) (h : H) := lag (A.variant i h)

theorem low (i : I) (h : H) : 1 ≤ A.eta i h := by unfold eta lag; split <;> decide
theorem high (i : I) (h : H) : A.eta i h ≤ 2 := by unfold eta lag; split <;> decide

def used (h : H) (s : Bool) : Prop := ∃ i, h ∈ A.row i ∧ A.variant i h = s

/-- An ordinary copy is incident precisely to the rows using its variant.
A control is incident to just its own row. -/
def inc (i : I) : Copy I H → ℕ
  | .inl (h,s) => if h ∈ A.row i ∧ A.variant i h = s then 1 else 0
  | .inr j => if i = j then 1 else 0

def assign (f : H → Bool → ℕ) (g : I → ℕ) : Copy I H → ℕ
  | .inl (h,s) => if A.used h s then f h s else 0
  | .inr i => g i

variable [Fintype I] [Fintype H]

theorem total (f : H → Bool → ℕ) (g : I → ℕ) (i : I) :
    (∑ a, A.inc i a * A.assign f g a) =
      g i + ∑ h ∈ A.row i, f h (A.variant i h) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,add_comm]
  congr 1
  · simp [inc,assign,ite_mul]
  · have row (h : H) : (∑ s, A.inc i (.inl (h,s)) * A.assign f g (.inl (h,s))) =
        if h ∈ A.row i then f h (A.variant i h) else 0 := by
      by_cases hh : h ∈ A.row i
      · have used : A.used h (A.variant i h) := ⟨i,hh,rfl⟩
        rw [sum_eq_single_of_mem (A.variant i h) (mem_univ _)]
        · simp [inc,assign,hh,used]
        · intro s _ ne
          simp [inc,ne.symm]
      · simp [inc,hh]
    simp only [row]
    rw [sum_ite_mem,univ_inter]

end Axis

/-- An allocation for one exit tail. The same allocation is used at every
incident row. Its support is binary and it never exceeds the private supply. -/
structure Allocation [Fintype H] [Fintype I] (A : Axis I H)
    (demand : I → ℕ) (cap : Copy I H → ℕ) where
  share : Copy I H → ℕ
  dispatch : ∀ i, demand i = ∑ a, A.inc i a * share a
  available : ∀ a, share a ≤ cap a
  binary : ∀ a, share a ≤ 1

namespace Allocation

variable [Fintype H] [Fintype I] {A : Axis I H} {demand : I → ℕ} {cap : Copy I H → ℕ}
    (B : Allocation A demand cap)

/-- Simultaneous positivity for the entire incidence matrix. The gain
identity is the signed substitution for an outer private master. -/
theorem positive (V : I → ℤ) (master signal : Copy I H → ℕ)
    (gain : Copy I H → ℤ)
    (sub : ∀ a, gain a = signal a - (master a : ℤ) - ∑ i, V i * A.inc i a) :
    0 ≤ (∑ i, V i * demand i) + (∑ a, (master a : ℤ) * cap a) +
      (∑ a, gain a * B.share a) := by
  rw [allocation_identity V A.inc demand master signal B.share cap gain B.dispatch B.available sub]
  exact Int.natCast_nonneg _

/-- On the right, a preliminary correction changes the master weights
from S to the stable private column L. The two corrections are added
to the same coefficient. -/
theorem right_positive (V : I → ℤ) (master signal initial : Copy I H → ℕ)
    (gain : Copy I H → ℤ)
    (sub : ∀ a, gain a = signal a - (master a : ℤ) - ∑ i, V i * A.inc i a) :
    0 ≤ (∑ i, V i * demand i) + (∑ a, (master a : ℤ) * initial a) +
      (∑ a, (master a : ℤ) * ((cap a : ℤ) - initial a)) + (∑ a, gain a * B.share a) := by
  rw [add_assoc (∑ i, V i * demand i),← sum_add_distrib]
  simp only [← mul_add, add_sub_cancel]
  exact B.positive V master signal gain sub

end Allocation

/-- A variant-indexed copy can only be used while its initial delay
has not elapsed. The later private coefficient may be arbitrary. -/
def supply (d gamma : ℕ) (later : H → Bool → ℕ) (control : I → ℕ) : Copy I H → ℕ
  | .inl (h,s) => if d < lag s then gamma else later h s
  | .inr i => if d < 1 then gamma else control i


variable [Fintype I] [Fintype H]

/-- Lift a row sum formula to an allocation on the whole set of copies. -/
def ofRows (A : Axis I H) (demand : I → ℕ) (cap : Copy I H → ℕ)
    (ord : H → Bool → ℕ) (ctl : I → ℕ)
    (load : ∀ i, demand i = ctl i + ∑ h ∈ A.row i, ord h (A.variant i h))
    (ok : ∀ h s, ord h s ≤ cap (.inl (h,s))) (ok' : ∀ i, ctl i ≤ cap (.inr i))
    (bit : ∀ h s, ord h s ≤ 1) (bit' : ∀ i, ctl i ≤ 1) :
    Allocation A demand cap where
  share := A.assign ord ctl
  dispatch i := (load i).trans (A.total ord ctl i).symm
  available := by
    rintro (⟨h,s⟩|i)
    · simp only [Axis.assign]
      split
      · exact ok h s
      · exact Nat.zero_le _
    · exact ok' i
  binary := by
    rintro (⟨h,s⟩|i)
    · simp only [Axis.assign]
      split
      · exact bit h s
      · exact Nat.zero_le _
    · exact bit' i

namespace Left

variable (R : Rectangle I J H G) (A : Axis I H)
  (j : J) (e : ℤ) (period : H → ℕ) (v : Row G) (d : ℕ)

/-- Left share as a function of the *copy*, independent of the incident
ordinary row i. A private column uses the full bit, an ordinary column
the partial sum. -/
def raw (h : H) (s : Bool) : Row G → ℕ
  | .ordinary => R.C h j ((d : ℤ) - lag s) e
  | .priv g => R.X h g ((d : ℤ) - lag s) (e - R.eta' j g)
  | _ => 0

def ord (h : H) (s : Bool) := raw R j e d h s v * early d (lag s)

def ctl (i : I) := (R.slice i j d e).controlShare (A.eta i) d v

def demand (i : I) := (R.slice i j d e).tail (A.eta i) period .a v d

/-- The beta coefficient is independent of the change of signal residues
when the initial copy delay has elapsed. -/
def beta (i : I) := (R.slice i j (d-1 : ℤ) e).tail (A.eta i) period .beta v (d-1)

omit [Fintype I] [Fintype H] in
theorem beta_eq (i : I) :
    beta R A j e period v d i =
      (R.slice i j d e).tail (A.eta i) period .beta v (d-1) := by
  cases v <;> simp [beta,Slice.tail,virtual,Virtual.expand,Slice.exact_delays,Slice.table]

omit [Fintype I] [Fintype H] in
theorem raw_bound (h : H) (s : Bool) : raw R j e d h s v ≤ Slice.gamma v := by
  cases v with
  | ordinary => exact R.C_le ..
  | priv g => exact R.X_le ..
  | _ => simp [raw,Slice.gamma]

omit [Fintype I] [Fintype H] in
theorem demand_eq (edges : ∀ i h, h ∈ A.row i → R.eta i h = A.eta i h)
    (rows : ∀ i, R.left i = A.row i) (i : I) :
    demand R A j e period v d i =
      ctl R A j e v d i + ∑ h ∈ A.row i, ord R j e v d h (A.variant i h) := by
  unfold demand ctl
  rw [Slice.dispatch]
  congr 1
  have eq : (R.slice i j d e).left = A.row i := rows i
  refine sum_congr eq ?_
  intro h hh
  have mem : h ∈ A.row i := hh
  cases v <;> simp [Slice.ordinaryShare,ord,raw,Slice.C,Rectangle.slice,
    Rectangle.C,edges _ _ mem,Axis.eta]

/-- One simultaneous allocation for every left row. Private columns
also cover the nonzero tails crossing both the central and right transfer
edges. Arbitrary later contributions for ordinary signals cannot invalidate
the allocation, since the ordinary share then vanishes. -/
def allocation (edges : ∀ i h, h ∈ A.row i → R.eta i h = A.eta i h)
    (rows : ∀ i, R.left i = A.row i) (later : H → Bool → ℕ) :
    Allocation A (demand R A j e period v d)
      (supply d (Slice.gamma v) later (beta R A j e period v d)) := by
  refine ofRows A _ _ (ord R j e v d) (ctl R A j e v d)
    (demand_eq R A j e period v d edges rows) ?_ ?_ ?_ ?_
  · intro h s
    by_cases hd : d < lag s
    · simpa [supply,ord,early,hd] using raw_bound R j e v d h s
    · simp [supply,ord,early,hd]
  · intro i
    simp only [supply,beta_eq]
    exact (R.slice i j d e).control_bound (A.eta i) period
      (fun h _ => A.low i h) (fun h _ => A.high i h) _ _
  · intro h s
    have le : raw R j e d h s v ≤ 1 :=
      (raw_bound R j e v d h s).trans (by cases v <;> simp [Slice.gamma])
    by_cases hd : d < lag s <;> simp [ord,early,hd,le]
  · exact fun i => (R.slice i j d e).control_binary _ _ _

end Left


/-- A probe as seen from an ordinary row. The immediate part accounts
for either a or m, the two non-signal choices. -/
structure Probe (A : Axis I H) where
  immediate : I → ℕ
  control : I → ℕ
  selected : H → ℕ
  hit : ∀ i, immediate i + control i + (∑ h ∈ A.row i, selected h) = 1
  ordinary_bit : ∀ h, selected h ≤ 1
  control_bit : ∀ i, control i ≤ 1

namespace Probe

variable {A : Axis I H} (P : Probe A) (delay d : ℕ)

def demand (i : I) := 1 - (P.immediate i + P.control i * (1 - early d delay) +
  ∑ h ∈ A.row i, P.selected h * (1 - early d (A.eta i h)))

omit [Fintype I] [Fintype H] in
theorem split (i : I) :
    P.demand delay d i = P.control i * early d delay +
      ∑ h ∈ A.row i, P.selected h * early d (A.eta i h) := by
  apply Nat.sub_eq_of_eq_add'
  have parts (x k : ℕ) : x * (1 - early d k) + x * early d k = x := by
    unfold early
    split <;> simp
  have sums : (∑ h ∈ A.row i, P.selected h * (1 - early d (A.eta i h))) +
      (∑ h ∈ A.row i, P.selected h * early d (A.eta i h)) =
      (∑ h ∈ A.row i, P.selected h) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => parts _ _
  have := P.hit i
  have := parts (P.control i) delay
  omega

/-- All private coefficients after their thresholds are immaterial.
This covers both choices of the control delay, zero and one. -/
def allocation (later : Copy I H → ℕ) :
    Allocation A (P.demand delay d) (fun a =>
      if d < Sum.elim (fun p : H × Bool => lag p.2) (fun _ => delay) a then 1 else later a) := by
  refine ofRows A _ _ (fun h s => P.selected h * early d (lag s))
    (fun i => P.control i * early d delay) (P.split delay d) ?_ ?_ ?_ ?_
  · intro h s
    by_cases hd : d < lag s <;> simp [early,hd,P.ordinary_bit]
  · intro i
    by_cases hd : d < delay <;> simp [early,hd,P.control_bit]
  · intro h s
    by_cases hd : d < lag s <;> simp [early,hd,P.ordinary_bit]
  · intro i
    by_cases hd : d < delay <;> simp [early,hd,P.control_bit]

end Probe

namespace Right

variable (R : Rectangle I J H G) (A : Axis J G) (i : I) (d : ℤ)
    (period : G → ℕ) (x : Marker H) (e : ℕ)

/-- At a fixed left marker and a right gap of e+1 turns, the ordinary
column is evaluated at the missing signal index e minus its copy delay. -/
def chosen (g : G) (s : Bool) : Marker H → ℕ
  | .signal h => R.X h g (d - R.eta i h) ((e : ℤ) - lag s)
  | _ => 0

/-- The complementary part of the stable private column comes from
its master. -/
def complement (g : G) (s : Bool) : Marker H → ℕ
  | .m => 1 - R.C' i g d ((e : ℤ) - lag s)
  | .b => R.C' i g d ((e : ℤ) - lag s)
  | .c | .f => 1
  | .delta h => 1 - R.X h g (d - R.eta i h) ((e : ℤ) - lag s)
  | _ => 0

def upper (g : G) (s : Bool) :=
  chosen R i d e g s x + complement R i d e g s x

def demand (j : J) :=
  see (R.right j) .ordinary (fun y =>
    (R.slice i j d e).entry x y * early e (rightCost (A.eta j) period .a y))

omit [Fintype I] [Fintype H] in
theorem upper_le (g : G) (s : Bool) : upper R i d x e g s ≤ 1 := by
  cases x <;> simp [upper,chosen,complement,R.C'_le,R.X_le]

omit [Fintype I] [Fintype H] in
theorem column_eq (edges : ∀ j g, g ∈ A.row j → R.eta' j g = A.eta j g)
    (j : J) (g : G) (hg : g ∈ A.row j) :
    upper R i d x e g (A.variant j g) =
      see (R.right j) (.priv g) ((R.slice i j d e).entry x) := by
  cases x <;> simp [upper,chosen,complement,see,Slice.entry,Slice.C',
    Rectangle.slice,Rectangle.C',edges j g hg,Axis.eta]

omit [Fintype I] [Fintype H] in
theorem demand_eq (edges : ∀ j g, g ∈ A.row j → R.eta' j g = A.eta j g)
    (rows : ∀ j, R.right j = A.row j) (j : J) :
    demand R A i d period x e j =
      ∑ g ∈ A.row j, chosen R i d e g (A.variant j g) x * early e (A.eta j g) := by
  have hz : early e 0 = 0 := by simp [early]
  simp [demand,see,rightCost,hz,rows]
  apply sum_congr rfl
  intro g hg
  cases x <;> simp [chosen,Slice.entry,Rectangle.slice,edges _ _ hg,Axis.eta]


/-- The extra contribution of one ordinary right copy to the master
coefficient is its stable private column while that copy is active. -/
def cap : Copy J G → ℕ
  | .inl (g,s) => upper R i d x e g s * early e (lag s)
  | .inr _ => 0

def initial (S : ℕ) (e : ℕ) : Copy J G → ℕ
  | .inl (_,s) => S * early e (lag s)
  | .inr _ => 0

omit [Fintype I] [Fintype H] in
theorem cap_binary (a : Copy J G) : cap R i d x e a ≤ 1 := by
  rcases a with ⟨g,s⟩|j
  · by_cases h : e < lag s <;> simp [cap,early,h,upper_le]
  · exact Nat.zero_le _

variable [Fintype J] [Fintype G]

omit [Fintype I] [Fintype H] in
/-- Right attachment using the stable private column as the new master
weight and the part on the ordinary signal as its allocated share. -/
def allocation (edges : ∀ j g, g ∈ A.row j → R.eta' j g = A.eta j g)
    (rows : ∀ j, R.right j = A.row j) :
    Allocation A (demand R A i d period x e) (cap R i d x e) := by
  let ord (g : G) (s : Bool) := chosen R i d e g s x * early e (lag s)
  have le (g : G) (s : Bool) : ord g s ≤ cap R i d x e (.inl (g,s)) :=
    Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  refine ofRows A _ _ ord (fun _ => 0) ?_ le (fun _ => Nat.zero_le _)
    (fun g s => (le g s).trans (cap_binary ..)) (fun _ => Nat.zero_le _)
  intro j
  rw [Nat.zero_add,demand_eq R A i d period x e edges rows j]
  rfl

end Right
end CodeCompletion.Lift.Transfer
