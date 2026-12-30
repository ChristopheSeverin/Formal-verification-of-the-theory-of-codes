module

public import CodeCompletion.GraphSheetAllocationTails

/-! # The private column used across three connectors

The right gap of e+1 turns determines the missing signal residue in
the order of that signal. It is also a valid private master index.
The left allocation can therefore be used at this column unchanged.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Sheet

open Lift Lift.Cycle.Numbering Lift.Central Finset Reading.Graph
open scoped Classical

variable {I J H G : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {n : ℕ}
    {v w : View} (D : Sheet A B n) (L : Represents A v) (R : Represents B w)
    (hn : 2 ≤ n) (hl : RigidFirst A) (hr : RigidFirst B)

local notation "ro" => innerOrders B hn hr
local notation "linkD" => D.link L R hn hl hr

def copyIndex (B : Grid.Axis J G) (n e : ℕ) (g : Copy B) : ℕ :=
  (((e : ℤ) - Grid.offset g.val.2) % (B.period n g.val.1 : ℤ)).toNat

include hn in
theorem copyIndex_lt (B : Grid.Axis J G) (e : ℕ) (g : Copy B) :
    copyIndex B n e g < B.period n g.val.1 := by
  let _ : NeZero n := ⟨by omega⟩
  have pos : 0 < (B.period n g.val.1 : ℤ) := by exact_mod_cast B.period_pos g.val.1
  exact (Int.toNat_lt (Int.emod_nonneg _ pos.ne')).mpr (Int.emod_lt_of_pos _ pos)

/-- The literal visible residue at every incident ordinary row. -/
theorem copyIndex_residue (e : ℕ) (g : Copy B) (j : J) (h : exposed B j g) :
    copyIndex B n e g =
      (residue ro (R.route (zone false)) (.a j) e (.signal (.inl g.val.1))).val := by
  have reach : reaches B (.a j) (.signal (.inl g.val.1)) :=
    .inr (.inr ⟨.inl g.val.1,h.1,rfl⟩)
  simp only [residue,R.inner_charge false hn hr reach,innerCost,h.2]
  rfl

def copyColumn (e : ℕ) (g : Copy B) : Column ro where
  site := .delta (.inl g.val.1)
  idx := copyIndex B n e g
  fixed := rfl
  lt := by
    change copyIndex B n e g < n
    refine (copyIndex_lt hn B e g).trans_le ?_
    unfold Grid.Axis.period
    split <;> omega

variable [Nonempty J]

theorem share_control_zero (d e : ℕ) (g : Copy B) (i : I) :
    D.share hn hr d (copyColumn hn hr e g) (.inr i) = 0 := rfl

theorem share_private (d e : ℕ) (g : Copy B) (a : Copy A) :
    D.share hn hr d (copyColumn hn hr e g) (.inl a) =
      D.R.X a.val.1 g.val.1 (copyIndex A n d a) (copyIndex B n e g) *
        early d (Grid.offset a.val.2) := by
  simp only [share,restrictCopy,Transfer.Left.ord,Transfer.Left.raw,copyColumn,
    mark,classOf,padded,zeroPad,anchor,waitTime,add_sub_cancel_right]
  congr 1
  have pos : 0 < (A.period n a.val.1 : ℤ) := by
    let _ : NeZero n := ⟨by omega⟩
    exact_mod_cast A.period_pos a.val.1
  refine D.congruent _ _ ?_ (Int.ModEq.refl _)
  rw [copyIndex,Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne')]
  exact (Int.emod_emod _ _).symm


variable [Nonempty I] [Fintype (Node J G)] [Fintype (Node I H)]

abbrev privateGap (e : ℕ) (g : Copy B) (x : Node I H) (d : ℕ) :=
  Lift.Central.G (linkD).leftTable (linkD).rightTable (linkD).tx (x,d) (copyColumn hn hr e g)

theorem private_sum [Fintype (Copy A ⊕ I)] (d e : ℕ) (g : Copy B) (i : I) :
    (∑ a ∈ univ.filter (hits (outerAxis A) i), D.share hn hr d (copyColumn hn hr e g) a) =
      D.privateGap L R hn hl hr e g (.a i) d := by
  rw [D.share_sum L R hn hl hr]
  exact Nat.sub_zero _

theorem private_le (d e : ℕ) (g : Copy B) (a : Copy A ⊕ I) :
    D.share hn hr d (copyColumn hn hr e g) a ≤
      if d < Continuation.delay true (A := A) (.signal a) then 1
      else D.privateGap L R hn hl hr e g (.signal (Continuation.forget a))
        (d - Continuation.delay true (A := A) (.signal a)) := by
  refine (D.share_le L R hn hl hr _ _ _).trans ?_
  split
  · exact Nat.le_refl _
  · exact Nat.sub_le _ _

theorem private_zero (d e : ℕ) (g : Copy B) (x : Node I H)
    (hx : x = .origin ∨ ∃ i, x = .z i ∨ x = .c i) :
    D.privateGap L R hn hl hr e g x d = 0 := by
  have E := D.correction_zero L R hn hl hr d (copyColumn hn hr e g) x hx
  exact (Nat.sub_zero _).symm.trans E

end CodeCompletion.GraphCode.Sheet
