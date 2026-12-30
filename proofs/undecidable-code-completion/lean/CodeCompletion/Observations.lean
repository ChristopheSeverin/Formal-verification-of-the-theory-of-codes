module

public import CodeCompletion.Grid
public import CodeCompletion.ClockRealization
public import Mathlib.Data.Int.ModEq

/-! # Observing all signals on common cycles

The grid extracted from a finite maximal code may have different orders
at every signal. We use a product of the orders for each axis. A mask is
lifted with one representative per residue, without repeating its support.
-/

@[expose] public section
noncomputable section
namespace CodeCompletion.Grid

open Finset Reading Clock

variable {I J H G : Type} {A : Axis I H} {B : Axis J G}

namespace Data

variable (D : Data A B)

def weight (h : H) (g : G) (s t : Bool) (k l : ℤ) : ℕ :=
  ∑ c : Fin (D.U.n h), ∑ d : Fin (D.V.n g),
    indicator (D.U.mask h s c ∧ D.V.mask g t d ∧ D.F h g (k-c.val) (l-d.val))

def W (i : I) (j : J) (h : ↥(A.row i)) (g : ↥(B.row j)) :=
  D.weight h g (A.variant i h) (B.variant j g)

variable {D} {pins : H → G → Prop}

theorem weight_sum (hs : D.Solves pins) (i : I) (j : J) (k l : ℤ) :
    (∑ h, ∑ g, D.W i j h g k l) = 1 := by
  have he := hs.2 i j k l
  unfold Values.Index at he
  simp only [Fintype.sum_prod_type, Fintype.sum_sigma] at he
  rw [← he]
  apply sum_congr rfl
  intro h _
  unfold W weight
  rw [sum_comm]
  rfl

theorem weight_bit (hs : D.Solves pins) (i : I) (j : J)
    (h : ↥(A.row i)) (g : ↥(B.row j)) (k l : ℤ) : Bit (D.W i j h g k l : ℝ) := by
  have ub : D.W i j h g k l ≤ 1 := calc
    _ ≤ ∑ v, D.W i j h v k l :=
      single_le_sum (f := fun v => D.W i j h v k l) (fun _ _ => Nat.zero_le _) (mem_univ _)
    _ ≤ ∑ u, ∑ v, D.W i j u v k l :=
      single_le_sum (f := fun u => ∑ v, D.W i j u v k l) (fun _ _ => Nat.zero_le _) (mem_univ _)
    _ = _ := weight_sum hs i j k l
  have hx : D.W i j h g k l = 0 ∨ D.W i j h g k l = 1 := by omega
  rcases hx with e | e <;> simp [Bit,e]

end Data

namespace Values

variable (U : Values A)

theorem common [Finite H] : ∃ n : ℕ, 0 < n ∧ ∀ h, U.n h ∣ n := by
  classical
  let inst := Fintype.ofFinite H
  exact ⟨∏ h, U.n h, prod_pos (fun h _ => U.pos h),
    fun h => dvd_prod_of_mem _ (mem_univ h)⟩

end Values

variable {m n : ℕ} [NeZero n]

/-- Passing to the longer cycle does not change any sample modulo m. -/
theorem sub_residue (d : m ∣ n) (x : Fin n) (c : Fin m) :
    ((↑(x - (Fin.ofNat n c.val)).val : ℤ) % m) = (x.val - (c.val : ℤ)) % m := by
  have le : m ≤ n := Nat.le_of_dvd (NeZero.pos n) d
  have lt := lt_of_lt_of_le c.isLt le
  have dvd : (m : ℤ) ∣ (n : ℤ) := by exact_mod_cast d
  rw [Fin.val_sub, show (Fin.ofNat n c.val).val = c.val % n from rfl, Nat.mod_eq_of_lt lt, Int.natCast_mod,
    Int.emod_emod_of_dvd _ dvd, Int.natCast_add, Int.natCast_sub lt.le]
  have e : (n : ℤ) - c.val + x.val = (x.val - (c.val : ℤ)) + n := by omega
  rw [e, Int.add_emod, Int.emod_eq_zero_of_dvd dvd, add_zero, Int.emod_emod]

def liftMask (n m : ℕ) [NeZero n] (p : ℕ → Prop) (y : Fin n) : ℝ :=
  ∑ c : Fin m, if y = (Fin.ofNat n c.val) then (indicator (p c.val) : ℝ) else 0

/-- A formula for convolution on the larger cycle that keeps exactly one
copy of each mask element, including when m = 1. -/
theorem sample (d : m ∣ n) (p : ℕ → Prop) (f : ℤ → ℝ)
    (per : ∀ a, f a = f (a % m)) (x : Fin n) :
    conv (liftMask n m p) (fun y => f y.val) x =
      ∑ c : Fin m, (indicator (p c.val) : ℝ) * f (x.val - (c.val : ℤ)) := by
  unfold conv liftMask
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [sum_eq_single_of_mem (Fin.ofNat n c.val) (mem_univ _)]
  · rw [ite_eq_left rfl, per, sub_residue d x c, ← per]
  · intro y _ h
    rw [ite_eq_right h, zero_mul]

namespace Data

variable (D : Data A B) (h : H) (g : G) (s t : Bool)

/-- Right-mask summation is common to both horizontal observations. -/
def horizontalInput (l : ℤ) (k : ℤ) : ℝ :=
  ∑ d : Fin (D.V.n g), (indicator (D.V.mask g t d.val ∧ D.F h g k (l-d.val)) : ℝ)

def verticalInput (k : ℤ) (l : ℤ) : ℝ :=
  ∑ c : Fin (D.U.n h), (indicator (D.U.mask h s c.val ∧ D.F h g (k-c.val) l) : ℝ)

theorem horizontal (d : D.U.n h ∣ n) (x : Fin n) (l : ℤ) :
    conv (liftMask n (D.U.n h) (D.U.mask h s))
      (fun z => D.horizontalInput h g t l z.val) x = D.weight h g s t x.val l := by
  have per (a : ℤ) :
      D.horizontalInput h g t l a = D.horizontalInput h g t l (a % D.U.n h) := by
    apply sum_congr rfl
    intro b _
    rw [D.periodic h g a (l - b.val), D.periodic h g (a % D.U.n h) (l - b.val), Int.emod_emod]
  rw [sample d _ _ per]
  simp only [horizontalInput, weight, Nat.cast_sum, mul_sum]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro b _
  unfold indicator
  split_ifs <;> simp_all

theorem vertical (d : D.V.n g ∣ n) (k : ℤ) (y : Fin n) :
    conv (liftMask n (D.V.n g) (D.V.mask g t))
      (fun z => D.verticalInput h g s k z.val) y = D.weight h g s t k y.val := by
  have per (a : ℤ) :
      D.verticalInput h g s k a = D.verticalInput h g s k (a % D.V.n g) := by
    apply sum_congr rfl
    intro c _
    rw [D.periodic h g (k - c.val) a, D.periodic h g (k - c.val) (a % D.V.n g), Int.emod_emod]
  rw [sample d _ _ per]
  simp only [verticalInput, weight, Nat.cast_sum, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro b _
  unfold indicator
  split_ifs <;> simp_all

end Data
end CodeCompletion.Grid
