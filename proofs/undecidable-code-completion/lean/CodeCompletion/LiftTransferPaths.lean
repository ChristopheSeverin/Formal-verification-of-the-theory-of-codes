module

public import CodeCompletion.LiftTransfer

/-! # Coefficients through a transfer and an exit

Fix an exit tail. The path between the two connectors is a number of
turns at the inner origin. Its suffix before the exit is determined
by the number of edges remaining, since the inner graph is a cycle.
The calculation below sums all marked and unmarked cuts in the strict
prefix part of the transfer, then applies the simultaneous allocation.
-/

@[expose] public section
noncomputable section

namespace CodeCompletion.Lift.Transfer

open Finset Central

/-- At the cut after i inner edges the remaining suffix has length k-i.
The cut is absent when i exceeds the length of the path. -/
def suffixWeight (G : ℕ → ℕ) (k i : ℕ) : ℤ :=
  if i ≤ k then G (k-i) else 0

/-- Contributions from the transfer edge itself, the two types of cut
at each strict prefix, and finally the distinguished exit. -/
def cuts (G : ℕ → ℕ) (gamma k len : ℕ) : ℤ :=
  suffixWeight G k 0 +
    (∑ j ∈ range len, (suffixWeight G k (j+1) - suffixWeight G k j)) +
    (∑ j ∈ range len, if j = k then (gamma : ℤ) else 0)

theorem cuts_eq (G : ℕ → ℕ) (gamma k len : ℕ) :
    cuts G gamma k len = if k < len then (gamma : ℤ) else G (k-len) := by
  unfold cuts
  rw [Attachment.cut_coefficient _ _ _ _ (by
    intro i hi
    simp [suffixWeight,Nat.not_le_of_lt hi])]
  by_cases h : k < len
  · simp [h]
  · simp [h,suffixWeight,Nat.le_of_not_gt h]

/-- At a positive gap of d+1 turns, reaching a non-origin phase
after s extra turns leaves exactly d-s turns on the route back. -/
theorem cuts_turns (G : ℕ → ℕ) (gamma n o s d : ℕ) (lo : 0 < o) (hi : o < n) :
    cuts G gamma (n*(d+1)) (o+n*s) =
      (if d < s then (gamma : ℤ) else G (n-o+n*(d-s))) := by
  rw [cuts_eq,Nat.mul_add,Nat.mul_one]
  by_cases short : d < s
  · have le := Nat.mul_le_mul_left n (show d+1 ≤ s from short)
    rw [Nat.mul_add,Nat.mul_one] at le
    rw [ite_eq_left (by omega),ite_eq_left short]
  · have le := Nat.mul_le_mul_left n (Nat.le_of_not_gt short)
    rw [ite_eq_right (by omega),ite_eq_right short,Nat.mul_sub]
    congr 2
    omega

variable {I H : Type*}

/-- The inner offsets in the transfer table, and the number of extra
turns before each ordinary copy or control signal. -/
structure Shape (I H : Type*) where
  n : ℕ
  a : I → Fin n
  z : I → Fin n
  c : I → Fin n
  sig : Copy I H → Fin n
  pa : ∀ i, 0 < (a i).val
  pz : ∀ i, 0 < (z i).val
  pc : ∀ i, 0 < (c i).val
  ps : ∀ s, 0 < (sig s).val
  next : ∀ i, (z i).val = (a i).val + 1
  delay : Copy I H → ℕ

namespace Shape

variable (B : Shape I H)

def strictPrefix (len k : ℕ) := if k < len then 1 else 0

/-- The subtraction at b leaves exactly the transfer ending at a. -/
theorem prefix_difference (i : I) (k : ℕ) :
    strictPrefix (B.z i).val k - strictPrefix (B.a i).val k =
      if k = (B.a i).val then 1 else 0 := by
  unfold strictPrefix
  rw [B.next]
  split_ifs <;> omega

/-- The exit coefficients which occur on twin, rigid and neutral rows
are all zero. -/
structure Silent (G : ℕ → ℕ) : Prop where
  origin : ∀ d, G (B.n*d) = 0
  twins : ∀ i d, G (B.n - (B.z i).val + B.n*d) = 0
  rigid : ∀ i d, G (B.n - (B.c i).val + B.n*d) = 0

def need (G : ℕ → ℕ) (d : ℕ) (i : I) := G (B.n-(B.a i).val + B.n*d)

def capacity (G : ℕ → ℕ) (gamma d : ℕ) (s : Copy I H) :=
  if d < B.delay s then gamma else G (B.n-(B.sig s).val+B.n*(d-B.delay s))

/-- The coefficients of the natural markers of a fixed outer path.
The ordinary virtual marker is m-b. The other virtual markers are
already natural. -/
structure Markers (I H : Type*) where
  origin : ℕ
  m : I → ℕ
  b : I → ℕ
  c : I → ℕ
  master : Copy I H → ℕ
  signal : Copy I H → ℕ

def V (M : Markers I H) (i : I) : ℤ := M.m i - (M.b i : ℤ)

variable [Fintype I] [Fintype H]

/-- Before adding any correction containing both connectors. -/
def before (M : Markers I H) (G : ℕ → ℕ) (gamma k : ℕ) : ℤ :=
  (M.origin : ℤ) * cuts G gamma k 0 +
    (∑ i, V M i * cuts G gamma k (B.a i).val) +
    (∑ i, (M.b i : ℤ) * cuts G gamma k (B.z i).val) +
    (∑ i, (M.c i : ℤ) * cuts G gamma k (B.c i).val) +
    ∑ s, (M.master s : ℤ) * cuts G gamma k ((B.sig s).val + B.n*B.delay s)


theorem zero_gap (M : Markers I H) {G : ℕ → ℕ} (quiet : B.Silent G) (gamma : ℕ) :
    0 ≤ B.before M G gamma 0 := by
  have g : G 0 = 0 := by simpa using quiet.origin 0
  have pos (s : Copy I H) : 0 < (B.sig s).val + B.n*B.delay s :=
    (B.ps _).trans_le (Nat.le_add_right _ _)
  unfold before
  simp only [cuts_eq,lt_self_iff_false,ite_false,Nat.sub_zero,g,Nat.cast_zero,mul_zero,
    zero_add,B.pa,B.pz,B.pc,pos,ite_true,V,sub_mul,sum_sub_distrib,sub_add_cancel]
  exact add_nonneg (add_nonneg
    (sum_nonneg fun _ _ => mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
    (sum_nonneg fun _ _ => mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)))
    (sum_nonneg fun _ _ => mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))

/-- The cut polynomial reduces to the ordinary demand and private
capacity terms for every positive gap. -/
theorem positive_gap (M : Markers I H) {G : ℕ → ℕ} (quiet : B.Silent G) (gamma d : ℕ) :
    B.before M G gamma (B.n*(d+1)) =
      (∑ i, V M i * B.need G d i) +
      (∑ s, (M.master s : ℤ) * B.capacity G gamma d s) := by
  have at_phase (o : Fin B.n) (ho : 0 < o.val) :
      cuts G gamma (B.n*(d+1)) o.val = G (B.n-o.val+B.n*d) := by
    simpa using cuts_turns G gamma B.n o.val 0 d ho o.isLt
  have ha (i : I) := at_phase (B.a i) (B.pa i)
  have hz (i : I) := (at_phase (B.z i) (B.pz i)).trans
    (congrArg (Nat.cast : ℕ → ℤ) (quiet.twins i d))
  have hc (i : I) := (at_phase (B.c i) (B.pc i)).trans
    (congrArg (Nat.cast : ℕ → ℤ) (quiet.rigid i d))
  have hs (s : Copy I H) :
      cuts G gamma (B.n*(d+1)) ((B.sig s).val + B.n*B.delay s) =
        B.capacity G gamma d s := by
    rw [cuts_turns G gamma _ _ _ _ (B.ps s) (B.sig s).isLt,capacity]
    split <;> rfl
  have zero : cuts G gamma (B.n*(d+1)) 0 = 0 := by simp [cuts_eq,quiet.origin]
  simp [before,need,ha,hz,hc,hs,zero]

/-- The row substitution for this outer coefficient. -/
def substitution (M : Markers I H) (A : Axis I H) (s : Copy I H) :=
  M.signal s - (M.master s : ℤ) - ∑ i, V M i * A.inc i s

/-- After attaching the left cycle, or either outer cycle before a probe,
every coefficient is nonnegative. -/
theorem corrected (M : Markers I H) {G : ℕ → ℕ} (quiet : B.Silent G)
    (gamma d : ℕ) {A : Axis I H} (alloc : Allocation A (B.need G d) (B.capacity G gamma d)) :
    0 ≤ B.before M G gamma (B.n*(d+1)) + ∑ s, substitution M A s * alloc.share s := by
  rw [B.positive_gap M quiet]
  exact alloc.positive (V M) M.master M.signal _ (fun _ => rfl)

/-- For the right attachment the extra left correction first increases
or decreases the master coefficient to the stable private column. -/
theorem right_corrected (M : Markers I H) {G : ℕ → ℕ} (quiet : B.Silent G)
    (gamma d : ℕ) {A : Axis I H} {upper : Copy I H → ℕ}
    (alloc : Allocation A (B.need G d) upper) :
    0 ≤ B.before M G gamma (B.n*(d+1)) +
      (∑ s, (M.master s : ℤ) * ((upper s : ℤ) - B.capacity G gamma d s)) +
      (∑ s, substitution M A s * alloc.share s) := by
  rw [B.positive_gap M quiet]
  exact alloc.right_positive (V M) M.master M.signal _ _ (fun _ => rfl)

end Shape
end CodeCompletion.Lift.Transfer
