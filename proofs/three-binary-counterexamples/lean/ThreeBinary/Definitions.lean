module

public import ThreeWordCodes.Definitions
public import Mathlib.Logic.Equiv.Defs

/-! # Binary words and rearrangement into a prefix code -/

@[expose] public section

namespace ThreeBinary

/-- The letters `a` and `b` are represented by `false` and `true`, respectively. -/
abbrev W := List Bool

/-- The two coordinates of the Parikh vector, in the order `a, b`. -/
def composition (w : W) : ℕ × ℕ := (w.count false, w.count true)

/-- The target is an arbitrary prefix code on the same alphabet.
The equivalence preserves both counts separately for each word. -/
def IsCommutativelyPrefix (X : Set W) : Prop :=
  ∃ Y : Set W, InformationTheory.IsPrefixFree Y ∧ [] ∉ Y ∧
    ∃ e : X ≃ Y, ∀ w : X, composition (e w).val = composition w.val

/-- Maximality here quantifies over *all* code extensions on the binary alphabet. -/
def Counterexample (X : Finset W) : Prop :=
  X.card = 253 ∧ ThreeWordCodes.IsMaximalCode (X : Set W) ∧
    ¬ IsCommutativelyPrefix (X : Set W)

end ThreeBinary
