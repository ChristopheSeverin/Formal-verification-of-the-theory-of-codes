module

public import CodeCompletion.GraphSheetDefectsLabels

/-! # The central defect test for any agreeing pair of languages

The ambient graph can contain additional types of paths. Here agreement
is needed only at words whose unique connector is the central edge.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Sheet

open Lift Lift.Cycle.Numbering ThreeWordCodes

variable {I J H G : Type} {E : Type*} {A : Grid.Axis I H} {B : Grid.Axis J G} {n : ℕ}
    {v w : View} [Nonempty I] [Nonempty J] (D : Sheet A B n)
    (L : Represents A v) (R : Represents B w)
    (hn : 2 ≤ n) (hl : RigidFirst A) (hr : RigidFirst B)

local notation "lo" => innerOrders A hn hl
local notation "ro" => innerOrders B hn hr
local notation "LB" => L.numbering (zone true)
local notation "RB" => R.numbering (zone false)
local notation "linkD" => D.link L R hn hl hr

variable [Fintype (Node J G)] [Fintype (Node I H)]
    {u : Node I H} {t : Node J G} {x : Word (Node I H)} {y : Word (Node J G)}
    {C : E → E → Prop} {P Q : Set (Word E)}
    {f : Node I H → E} {g : Node J G → E} {a : E}

theorem left_class [Fintype (Column (innerOrders B hn hr))]
    (T : LinkAgreement (linkD) f g a C P Q)
    (hx : (LB).Runs u x .origin) (hy : (RB).Runs t y .origin)
    (mem : x.map f ++ a :: y.reverse.map g ∈ P) :
    AcrossP u.phase t.phase := by
  obtain ⟨k,rfl⟩ := hx.as_arc
  obtain ⟨d,rfl⟩ := hy.as_arc
  exact D.positive_correctP L R hn hl hr u t k d ((T.lossP u t k d).mp mem)

theorem right_class [Fintype (Column (innerOrders B hn hr))]
    (T : LinkAgreement (linkD) f g a C P Q)
    (hx : (LB).Runs u x .origin) (hy : (RB).Runs t y .origin)
    (mem : x.map f ++ a :: y.reverse.map g ∈ Q)
    (loss : (x.map f ++ a :: y.reverse.map g).tail ∉ Q) :
    AcrossQ u.phase t.phase := by
  obtain ⟨k,rfl⟩ := hx.as_arc
  obtain ⟨d,rfl⟩ := hy.as_arc
  rcases D.positive_correctQ L R hn hl hr u t k d ((T.lossQ u t k d).mp mem) with
    cls|⟨z,e,hz⟩
  · exact cls
  rw [e] at hx loss
  cases hx with
  | cons p =>
    obtain ⟨k',rfl⟩ := p.as_arc
    exact False.elim (loss ((T.lossQ _ _ k' d).mpr hz))

end CodeCompletion.GraphCode.Sheet
