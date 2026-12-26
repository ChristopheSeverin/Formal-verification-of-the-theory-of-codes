module

public import ThreeBinary.Certificates

/-! # Three binary counterexamples to the commutative prefix conjecture -/

@[expose] public section

namespace ThreeBinary

/-- Each of the three witnesses is the support of the corresponding signed expansion. -/
theorem first : Counterexample X₁.toFinset :=
  of_certificates M₁.nodup_support check₁ counts₁

theorem second : Counterexample X₂.toFinset :=
  of_certificates M₂.nodup_support check₂ counts₂

theorem third : Counterexample X₃.toFinset :=
  of_certificates M₃.nodup_support check₃ counts₃

private theorem different {P Q : Poly} (w : W) (hp : P.coeff w ≠ 0) (hq : Q.coeff w = 0) :
    P.support.toFinset ≠ Q.support.toFinset := by
  intro eq
  have hw : w ∈ P.support.toFinset := List.mem_toFinset.mpr ((P.mem_support w).mpr hp)
  rw [eq, List.mem_toFinset, Poly.mem_support] at hw
  exact hw hq

/-- The word `aabaa` separates the first two codes, and `bbb` separates
each of them from the third. -/
theorem distinct :
    X₁.toFinset ≠ X₂.toFinset ∧ X₁.toFinset ≠ X₃.toFinset ∧ X₂.toFinset ≠ X₃.toFinset := by
  unfold X₁ X₂ X₃
  refine ⟨different [false, false, true, false, false] ?_ ?_,
    different [true, true, true] ?_ ?_, different [true, true, true] ?_ ?_⟩ <;> decide +kernel

/-- **Main theorem.** There exist three pairwise distinct finite maximal binary
codes of 253 words, none of which admits a composition-preserving bijection
onto a prefix code. -/
theorem three_binary_counterexamples :
    ∃ X Y Z : Finset W, X ≠ Y ∧ X ≠ Z ∧ Y ≠ Z ∧
      Counterexample X ∧ Counterexample Y ∧ Counterexample Z :=
  ⟨X₁.toFinset, X₂.toFinset, X₃.toFinset, distinct.1, distinct.2.1, distinct.2.2,
    first, second, third⟩

/-- The universal commutative prefix conjecture fails already on two letters. -/
theorem not_all_commutatively_prefix :
    ¬ ∀ X : Finset W, ThreeWordCodes.IsMaximalCode (X : Set W) →
      IsCommutativelyPrefix (X : Set W) :=
  fun h => first.2.2 (h _ first.2.1)

end ThreeBinary
