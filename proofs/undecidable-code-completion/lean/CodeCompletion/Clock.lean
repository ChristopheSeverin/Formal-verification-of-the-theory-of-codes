module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Synchronization of the two axes

This is the clock argument of Section 1. We work directly with the successive
complete bipartite components rather than forming the quotient graph.
The input includes the two dot-product preserving maps, as obtained *after*
the isometry step in the paper. Neither map is assumed to be a permutation.
-/

@[expose] public section
noncomputable section
namespace CodeCompletion.Clock

open Finset

variable {I J : Type*} [Fintype I] [Fintype J]

/-- A binary scalar. -/
def Bit (z : ℝ) : Prop := z = 0 ∨ z = 1

/-- A binary vector. -/
def Binary (f : I → ℝ) : Prop := ∀ i, Bit (f i)

def dot (f g : I → ℝ) : ℝ := ∑ i, f i * g i

/-- Only the inner product identity and the fixed constant vector are used. -/
structure Shift (I : Type*) [Fintype I] where
  act : (I → ℝ) → I → ℝ
  ortho : ∀ f g, dot (act f) (act g) = dot f g
  unit : act (fun _ => 1) = fun _ => 1

theorem Shift.mass (T : Shift I) (f : I → ℝ) : ∑ i, T.act f i = ∑ i, f i := by
  simpa only [dot, T.unit, mul_one] using T.ortho f (fun _ => 1)

theorem Shift.injective (T : Shift I) : Function.Injective T.act := by
  intro f g h
  have a : dot f f = dot f g := by rw [← T.ortho, ← T.ortho f g, h]
  have b : dot g g = dot f g := by rw [← T.ortho, ← T.ortho f g, h]
  have hs : ∑ i, (f i - g i)^2 = 0 := by
    calc
      _ = dot f f - 2 * dot f g + dot g g := by
        rw [dot, dot, dot, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [a, b]; ring
  funext i
  have hh := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => sq_nonneg (f j - g j))).mp hs i (mem_univ i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hh)

theorem Bit.nonneg {z : ℝ} (h : Bit z) : 0 ≤ z := by
  rcases h with e|e <;> simp [e]

theorem Binary.mass_pos {f : I → ℝ} (hf : Binary f) (m : ∃ i, f i = 1) :
    0 < ∑ i, f i := by
  obtain ⟨i, hi⟩ := m
  exact sum_pos' (fun j _ => (hf j).nonneg) ⟨i, mem_univ _, by simp [hi]⟩

theorem Binary.hit {f : I → ℝ} (hf : Binary f) (hp : 0 < ∑ i, f i) : ∃ i, f i = 1 := by
  by_contra hn
  have hz : ∑ i, f i = 0 := sum_eq_zero fun i _ =>
    (hf i).resolve_right (fun h => hn ⟨i,h⟩)
  exact hp.ne' hz

theorem Binary.eq_of_subset {f g : I → ℝ} (hf : Binary f) (hg : Binary g)
    (hs : ∑ i, f i = ∑ i, g i) (sub : ∀ i, f i = 1 → g i = 1) : f = g := by
  have h : ∀ i, 0 ≤ g i - f i := by
    intro i
    rcases hf i with e|e
    · simpa only [e, sub_zero] using (hg i).nonneg
    · simp [e, sub i e]
  have hz : ∑ i, (g i - f i) = 0 := by rw [sum_sub_distrib, hs, sub_self]
  funext i
  exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun j _ => h j)).mp hz i (mem_univ _))).symm

/-- The clock relations with the intermediate shifted array B = 𝒮 E
represented by its value. -/
structure Data (I J : Type*) [Fintype I] [Fintype J] where
  T : Shift I
  S : Shift J
  u : I → ℝ
  v : J → ℝ
  E : I → J → ℝ
  L : I → J → ℝ
  bu : Binary u
  bv : Binary v
  hu : ∃ x, u x = 1
  hv : ∃ y, v y = 1
  be : ∀ x, Binary (E x)
  bs : ∀ x, Binary (S.act (E x))
  left : ∀ x, u x = 1 → E x = v
  right : ∀ y, v y = 1 → (fun x => E x y) = u
  fixed : ∀ y, T.act (fun x => S.act (E x) y) = fun x => E x y
  vertical : ∀ x y, S.act (L x) y - L x y = E x y - S.act v y
  horizontal : ∀ x y, T.act (fun i => L i y) x - L x y =
    T.act u x - T.act (fun i => E i y) x

namespace Data

variable (C : Data I J)

/-- The marked indicators translated backwards around the clock. -/
def X (n : ℕ) := C.T.act^[n] C.u
def Y (n : ℕ) := C.S.act^[n] C.v

@[simp] theorem X_zero : C.X 0 = C.u := rfl
@[simp] theorem Y_zero : C.Y 0 = C.v := rfl

theorem X_succ (n : ℕ) : C.X (n+1) = C.T.act (C.X n) := Function.iterate_succ_apply' ..
theorem Y_succ (n : ℕ) : C.Y (n+1) = C.S.act (C.Y n) := Function.iterate_succ_apply' ..

theorem row_mass (x : I) : ∑ y, C.E x y = ∑ y, C.v y := by
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun y _ => C.vertical x y)
  rw [sum_sub_distrib, C.S.mass, sub_self, sum_sub_distrib, C.S.mass] at h
  exact sub_eq_zero.mp h.symm

theorem col_mass (y : J) : ∑ x, C.E x y = ∑ x, C.u x := by
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => C.horizontal x y)
  rw [sum_sub_distrib, C.T.mass, sub_self, sum_sub_distrib, C.T.mass, C.T.mass] at h
  exact (sub_eq_zero.mp h.symm).symm

theorem mass_X (n : ℕ) : ∑ x, C.X n x = ∑ x, C.u x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [X_succ, C.T.mass, ih]

theorem mass_Y (n : ℕ) : ∑ y, C.Y n y = ∑ y, C.v y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Y_succ, C.S.mass, ih]

/-- The two iterates are the sides of a complete bipartite component. -/
structure Block (n : ℕ) : Prop where
  bx : Binary (C.X n)
  byn : Binary (C.Y n)
  hx : ∃ x, C.X n x = 1
  hy : ∃ y, C.Y n y = 1
  row : ∀ x, C.X n x = 1 → C.E x = C.Y n
  col : ∀ y, C.Y n y = 1 → (fun x => C.E x y) = C.X n

/-- If the marked rows of E coincide, so do their rows in B. A column of B
through a hit of the new row must already be full, by equality of the masses.
Applying T gives the new columns of E. The row argument closes the induction. -/
theorem block (n : ℕ) : C.Block n := by
  induction n with
  | zero => exact ⟨C.bu, C.bv, C.hu, C.hv, C.left, C.right⟩
  | succ n ih =>
    obtain ⟨x₀, hx⟩ := ih.hx
    have byn : Binary (C.Y (n+1)) := by
      rw [Y_succ, ← ih.row x₀ hx]
      exact C.bs x₀
    have hy : ∃ y, C.Y (n+1) y = 1 := by
      apply byn.hit
      rw [mass_Y]
      exact C.bv.mass_pos C.hv
    have col : ∀ y, C.Y (n+1) y = 1 → (fun x => C.E x y) = C.X (n+1) := by
      intro y h
      have hb : (fun x => C.S.act (C.E x) y) = C.X n := by
        symm
        refine ih.bx.eq_of_subset (fun x => C.bs x y) ?_ ?_
        · rw [mass_X, ← C.T.mass (fun x => C.S.act (C.E x) y), C.fixed, col_mass]
        · intro x h'
          rw [ih.row x h']
          rw [Y_succ] at h
          exact h
      rw [X_succ, ← hb, C.fixed]
    obtain ⟨y₀, hy₀⟩ := hy
    have bx : Binary (C.X (n+1)) := by
      rw [← col y₀ hy₀]
      exact fun x => C.be x y₀
    refine ⟨bx, byn, bx.hit (by rw [mass_X]; exact C.bu.mass_pos C.hu), ⟨_, hy₀⟩, ?_, col⟩
    intro x h
    symm
    apply byn.eq_of_subset (C.be x)
    · rw [mass_Y, row_mass]
    · intro y h'
      exact (congrFun (col y h') x).trans h


theorem X_eq_of_Y_eq {m n : ℕ} (e : C.Y m = C.Y n) : C.X m = C.X n := by
  obtain ⟨y, hy⟩ := (C.block m).hy
  exact ((C.block m).col y hy).symm.trans ((C.block n).col y (by rwa [← e]))

theorem Y_eq_of_X_eq {m n : ℕ} (e : C.X m = C.X n) : C.Y m = C.Y n := by
  obtain ⟨x, hx⟩ := (C.block m).hx
  exact ((C.block m).row x hx).symm.trans ((C.block n).row x (by rwa [← e]))

theorem cancel_X {m n : ℕ} (h : m ≤ n) (e : C.X m = C.X n) : C.X (n-m) = C.u := by
  apply (C.T.injective.iterate m)
  unfold X
  rw [← Function.iterate_add_apply, Nat.add_sub_of_le h]
  exact e.symm

/-- At least one positive return exists, even though orthogonal maps on the full real
vector space need not have finite order. -/
theorem exists_return : ∃ h, 0 < h ∧ C.X h = C.u := by
  let f (n : ℕ) := Classical.choose (C.block n).hy
  have hf (n : ℕ) : C.Y n (f n) = 1 := Classical.choose_spec (C.block n).hy
  obtain ⟨m, n, ne, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have e : C.X m = C.X n :=
    ((C.block m).col (f m) (hf m)).symm.trans
      ((C.block n).col (f m) (by rw [he]; exact hf n))
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨n-m, Nat.sub_pos_of_lt h, C.cancel_X h.le e⟩
  · exact ⟨m-n, Nat.sub_pos_of_lt h, C.cancel_X h.le e.symm⟩

/-- One step of the order equation paired against the next clock indicator. -/
theorem balance (n : ℕ) (y : J) :
    dot (C.X n) (fun x => C.L x y) - dot (C.X (n+1)) (fun x => C.L x y) =
      dot (C.X n) C.u - dot (C.X n) (fun x => C.E x y) := by
  rw [X_succ, ← C.T.ortho (C.X n) (fun x => C.L x y),
    ← C.T.ortho (C.X n) C.u, ← C.T.ortho (C.X n) (fun x => C.E x y)]
  simp only [dot, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← mul_sub, ← mul_sub, C.horizontal]

/-- Every point of the second axis is reached before a positive return. If some y
were missed, the potential in the balance identity would be nonincreasing up
to the return and strictly decreasing at the initial step. -/
theorem cover_Y {h : ℕ} (hp : 0 < h) (hr : C.X h = C.u) (y : J) :
    ∃ n, n < h ∧ C.Y n y = 1 := by
  by_contra miss
  let a (n : ℕ) := dot (C.X n) (fun x => C.L x y)
  have diff (n : ℕ) (hn : n < h) : a n - a (n+1) = dot (C.X n) C.u := by
    have hh : dot (C.X n) (fun x => C.E x y) = 0 := by
      apply sum_eq_zero
      intro x _
      rcases (C.block n).bx x with e|e
      · simp [e]
      · have hy := ((C.block n).byn y).resolve_right (fun k => miss ⟨n, hn, k⟩)
        simp [(C.block n).row x e, hy]
    exact (C.balance n y).trans (by rw [hh, sub_zero])
  have step (n : ℕ) (hn : n < h) : a (n+1) ≤ a n := by
    apply sub_nonneg.mp
    rw [diff n hn]
    exact sum_nonneg fun x _ => mul_nonneg ((C.block n).bx x).nonneg (C.bu x).nonneg
  have strict : a 1 < a 0 := by
    apply sub_pos.mp
    rw [diff 0 hp, X_zero]
    obtain ⟨x, hx⟩ := C.hu
    exact sum_pos' (fun i _ => mul_self_nonneg _) ⟨x, mem_univ _, by simp [hx]⟩
  have dec (n : ℕ) (hn : 0 < n) (hl : n ≤ h) : a n < a 0 := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases e : n = 0
      · subst n; exact strict
      · exact lt_of_le_of_lt (step n hl) (ih (by omega) (by omega))
  have ee : a h = a 0 := by simp [a, hr]
  exact (dec h hp le_rfl).ne ee

theorem cover_X {h : ℕ} (hp : 0 < h) (hr : C.X h = C.u) (x : I) :
    ∃ n, n < h ∧ C.X n x = 1 := by
  obtain ⟨y, hy⟩ := (C.be x).hit (by rw [C.row_mass]; exact C.bv.mass_pos C.hv)
  obtain ⟨n, hn, hey⟩ := C.cover_Y hp hr y
  exact ⟨n, hn, (congrFun ((C.block n).col y hey) x).symm.trans hy⟩

/-- The synchronized parts have index n in 0,...,h-1 when the manuscript's
conventional clock label is -n modulo h. -/
structure Cycle (h : ℕ) : Prop where
  pos : 0 < h
  X_ret : C.X h = C.u
  Y_ret : C.Y h = C.v
  distinct : ∀ m n, m < h → n < h → C.X m = C.X n → m = n
  X_partition : ∀ x, ∃! n, n < h ∧ C.X n x = 1
  Y_partition : ∀ y, ∃! n, n < h ∧ C.Y n y = 1
  same : ∀ x y, C.E x y = 1 ↔ ∃ n, n < h ∧ C.X n x = 1 ∧ C.Y n y = 1

/-- The full clock theorem. Iterates give the matched indicators, as proved by
block, with constant masses by mass_X and mass_Y, and the same exact period
and no other components by this theorem. -/
theorem synchronization : ∃ h, C.Cycle h := by
  classical
  let h := Nat.find C.exists_return
  have ret : 0 < h ∧ C.X h = C.u := Nat.find_spec C.exists_return
  have inj (m n : ℕ) (hm : m < h) (hn : n < h) (e : C.X m = C.X n) : m = n := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with l|l
    · exact Nat.find_min C.exists_return (m := n-m) (show n-m < h by omega)
        ⟨Nat.sub_pos_of_lt l, C.cancel_X l.le e⟩
    · exact Nat.find_min C.exists_return (m := m-n) (show m-n < h by omega)
        ⟨Nat.sub_pos_of_lt l, C.cancel_X l.le e.symm⟩
  refine ⟨h, ret.1, ret.2, C.Y_eq_of_X_eq (m := h) (n := 0) ret.2, inj, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨n, hn, hx⟩ := C.cover_X ret.1 ret.2 x
    refine ⟨n, ⟨hn, hx⟩, ?_⟩
    rintro m ⟨hm, hx'⟩
    exact inj m n hm hn (C.X_eq_of_Y_eq
      (((C.block m).row x hx').symm.trans ((C.block n).row x hx)))
  · intro y
    obtain ⟨n, hn, hy⟩ := C.cover_Y ret.1 ret.2 y
    refine ⟨n, ⟨hn, hy⟩, ?_⟩
    rintro m ⟨hm, hy'⟩
    exact inj m n hm hn (((C.block m).col y hy').symm.trans ((C.block n).col y hy))
  · intro x y
    constructor
    · intro he
      obtain ⟨n, hn, hx⟩ := C.cover_X ret.1 ret.2 x
      exact ⟨n, hn, hx, ((congrFun ((C.block n).row x hx) y).symm.trans he)⟩
    · rintro ⟨n, -, hx, hy⟩
      exact (congrFun ((C.block n).row x hx) y).trans hy

end Data
end CodeCompletion.Clock
