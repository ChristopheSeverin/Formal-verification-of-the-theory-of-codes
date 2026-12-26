module

public import ThreeBinary.Definitions
public import Mathlib.Algebra.BigOperators.Intervals

/-! # Finite noncommutative polynomials on two letters

The node at a word holds its signed coefficient. Its children are the left
residuals by `a` and `b`. Zero subtrees may be represented in more than one way.
In particular, no equality test on trees is used as polynomial equality. -/

@[expose] public section

namespace ThreeBinary

inductive Poly
  | zero
  | node (n : ℤ) (a b : Poly)

namespace Poly

def coeff : Poly → W → ℤ
  | zero, _ => 0
  | node n _ _, [] => n
  | node _ a _, false :: w => a.coeff w
  | node _ _ b, true :: w => b.coeff w

def add : Poly → Poly → Poly
  | zero, Q => Q
  | P, zero => P
  | node m a b, node n c d => node (m+n) (add a c) (add b d)

def scale (k : ℤ) : Poly → Poly
  | zero => zero
  | node n a b => node (k*n) (scale k a) (scale k b)

/-- Avoid constructing copies of a large tree scaled by zero. -/
def scalar (k : ℤ) (Q : Poly) : Poly :=
  if k = 0 then zero else if k = 1 then Q else Q.scale k

/-- Distribute the right factor over the constant, `a` and `b` parts of the left factor. -/
def mul : Poly → Poly → Poly
  | zero, _ => zero
  | node n a b, Q => add (scalar n Q) (node 0 (mul a Q) (mul b Q))

instance : One Poly := ⟨node 1 zero zero⟩
instance : Add Poly := ⟨add⟩
instance : Sub Poly := ⟨fun P Q => add P (scale (-1) Q)⟩
instance : Mul Poly := ⟨mul⟩

theorem coeff_add (P Q : Poly) (w : W) :
    (P + Q).coeff w = P.coeff w + Q.coeff w := by
  change (P.add Q).coeff w = _
  induction P generalizing w Q with
  | zero => simp [add, coeff]
  | node n a b ha hb =>
    cases Q with
    | zero => simp [add, coeff]
    | node => rcases w with _ | ⟨_ | _, w⟩ <;> simp [add, coeff, ha, hb]

theorem coeff_scale (k : ℤ) (P : Poly) (w : W) :
    (P.scale k).coeff w = k * P.coeff w := by
  induction P generalizing w with
  | zero => simp [scale, coeff]
  | node n a b ha hb => rcases w with _ | ⟨_ | _, w⟩ <;> simp [scale, coeff, ha, hb]

theorem coeff_scalar (k : ℤ) (P : Poly) (w : W) :
    (P.scalar k).coeff w = k * P.coeff w := by
  by_cases h : k = 0
  · simp [scalar, h, coeff]
  by_cases g : k = 1 <;> simp [scalar, h, g, coeff_scale]

theorem coeff_sub (P Q : Poly) (w : W) :
    (P - Q).coeff w = P.coeff w - Q.coeff w := by
  change (P + Q.scale (-1)).coeff w = _
  rw [coeff_add, coeff_scale, sub_eq_add_neg]
  simp

/-- Every cut of the word contributes once, in the indicated order. -/
theorem coeff_mul (P Q : Poly) (w : W) :
    (P * Q).coeff w =
      ∑ i ∈ Finset.range (w.length + 1), P.coeff (w.take i) * Q.coeff (w.drop i) := by
  induction P generalizing w with
  | zero =>
    change (zero.mul Q).coeff w = _
    simp [mul, coeff]
  | node n a b ha hb =>
    change (Q.scalar n + node 0 (a * Q) (b * Q)).coeff w = _
    rw [coeff_add, coeff_scalar]
    rcases w with _ | ⟨_ | _, w⟩
    · simp [coeff]
    · rw [Finset.sum_range_succ']
      simp [coeff, ha, add_comm]
    · rw [Finset.sum_range_succ']
      simp [coeff, hb, add_comm]

/-- List the support, with each word visited just once. -/
def support : Poly → List W
  | zero => []
  | node n a b =>
      (if n = 0 then [] else [[]]) ++
        (a.support.map (false :: ·) ++ b.support.map (true :: ·))

theorem mem_support (P : Poly) (w : W) : w ∈ P.support ↔ P.coeff w ≠ 0 := by
  induction P generalizing w with
  | zero => simp [support, coeff]
  | node n a b ha hb =>
    rcases w with _ | ⟨_ | _, w⟩ <;> by_cases hn : n = 0 <;>
      simp [support, coeff, hn, ha, hb]

theorem nodup_support (P : Poly) : P.support.Nodup := by
  induction P with
  | zero => simp [support]
  | node n a b ha hb =>
    have h : List.Disjoint (a.support.map (false :: ·)) (b.support.map (true :: ·)) := by
      intro w hw hw'
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
      obtain ⟨v, _, e⟩ := List.mem_map.mp hw'
      cases e
    have nd := List.nodup_append.mpr
      ⟨ha.map (List.cons_injective (a := false)), hb.map (List.cons_injective (a := true)),
        fun x hx y hy e => h hx (e.symm ▸ hy)⟩
    by_cases hn : n = 0 <;> simp [support, hn, nd]

/-- A Boolean certificate that every coefficient is either zero or one. -/
def simple : Poly → Bool
  | zero => true
  | node n a b => (n == 0 || n == 1) && a.simple && b.simple

theorem coeff_of_simple {P : Poly} (h : P.simple = true) (w : W) :
    P.coeff w = if w ∈ P.support then 1 else 0 := by
  simp only [mem_support]
  induction P generalizing w with
  | zero => simp [coeff]
  | node n a b ha hb =>
    simp only [simple, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases w with _ | ⟨_ | _, w⟩
    · rcases h.1.1 with h | h <;> simp [coeff, h]
    · exact ha h.1.2 w
    · exact hb h.2 w

end Poly

end ThreeBinary
