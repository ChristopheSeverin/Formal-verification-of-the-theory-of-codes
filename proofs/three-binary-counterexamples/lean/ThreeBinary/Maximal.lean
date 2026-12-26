module

public import ThreeBinary.Definitions
public import Mathlib.InformationTheory.Coding.KraftMcMillan
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Maximality from an exact integer Kraft sum -/

@[expose] public section

namespace ThreeBinary

/-- Clear the common denominator `2^d` of the weights. -/
private theorem kraft_eq_one {X : Finset W} (d : ℕ) (hl : ∀ w ∈ X, w.length ≤ d)
    (hw : (∑ w ∈ X, (2 : ℕ) ^ (d - w.length)) = 2 ^ d) :
    (∑ w ∈ X, (1 / 2 : ℝ) ^ w.length) = 1 := by
  apply mul_left_cancel₀ (pow_pos (zero_lt_two (α := ℝ)) d).ne'
  rw [Finset.mul_sum, mul_one]
  calc
    _ = ∑ w ∈ X, (2 : ℝ) ^ (d - w.length) := by
      apply Finset.sum_congr rfl
      intro w hw'
      rw [pow_sub₀ _ zero_lt_two.ne' (hl w hw'), one_div, inv_pow]
    _ = (2 : ℝ) ^ d := by exact_mod_cast hw

/-- Any proper extension, even an infinite one, contains a one-word extension
whose Kraft sum would exceed one. -/
theorem maximal_of_weight {X : Finset W}
    (h : InformationTheory.IsUniquelyDecodable (X : Set W)) (d : ℕ)
    (hl : ∀ w ∈ X, w.length ≤ d)
    (hw : (∑ w ∈ X, (2 : ℕ) ^ (d - w.length)) = 2 ^ d) :
    ThreeWordCodes.IsMaximalCode (X : Set W) := by
  refine ⟨h, fun C hXC hC => Set.Subset.antisymm ?_ hXC⟩
  intro w hCw
  by_contra hn
  have hsub : (↑(insert w X) : Set W) ⊆ C := by
    rw [Finset.coe_insert]
    exact Set.insert_subset hCw hXC
  have hi : InformationTheory.IsUniquelyDecodable (↑(insert w X) : Set W) :=
    fun xs ys hx hy => hC xs ys (fun v hv => hsub (hx v hv)) (fun v hv => hsub (hy v hv))
  have upper := hi.finsetSum_one_div_card_pow_length_le_one
  rw [Finset.sum_insert (show w ∉ X from hn), Fintype.card_bool, Nat.cast_ofNat,
    kraft_eq_one d hl hw] at upper
  exact not_lt_of_ge upper (lt_add_of_pos_left _ (pow_pos (one_div_pos.mpr zero_lt_two) _))

end ThreeBinary
