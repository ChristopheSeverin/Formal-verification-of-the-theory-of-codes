module

public import CodeCompletion.Grid

/-! # Finite tables for compiling a typed axis to a numbered graph

The four fields list rows, signals, incidences with their exposure variants,
and rigid signals. Names must identify typed objects uniquely. The order of
the lists is immaterial.
-/

@[expose] public section
namespace CodeCompletion.GraphCode

abbrev View := List ℕ × List ℕ × List (ℕ × ℕ × Bool) × List ℕ

structure Represents {I H : Type} (A : Grid.Axis I H) (v : View) where
  row : I → ℕ
  sig : H → ℕ
  row_inj : Function.Injective row
  sig_inj : Function.Injective sig
  rows : ∀ x, x ∈ v.1 ↔ ∃ i, row i = x
  signals : ∀ x, x ∈ v.2.1 ↔ ∃ h, sig h = x
  inc : ∀ p, p ∈ v.2.2.1 ↔ ∃ i, ∃ h ∈ A.row i, (row i,sig h,A.variant i h) = p
  rigid : ∀ x, x ∈ v.2.2.2 ↔ ∃ h, A.rigid h ∧ sig h = x

end CodeCompletion.GraphCode
