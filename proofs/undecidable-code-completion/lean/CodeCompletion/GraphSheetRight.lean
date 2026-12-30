module

public import CodeCompletion.GraphSheetAllocationGamma

/-! # The right attachment of the central connector

The extra column on a private master pays for all incident ordinary
rows at once. The allocated part uses only its ordinary signal contacts.
The remaining capacity is retained at the master. The turn index e
counts the turns after the first in the right gap.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Sheet

open Lift Lift.Cycle.Numbering Lift.Central Reading.Graph Finset ThreeWordCodes
open scoped Classical

variable {I J H G : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {n : ℕ}
    {v w : View} (D : Sheet A B n) (L : Represents A v) (R : Represents B w)
    (hn : 2 ≤ n) (hl : RigidFirst A) (hr : RigidFirst B)

local notation "lo" => innerOrders A hn hl
local notation "ro" => innerOrders B hn hr
local notation "LB" => L.numbering (zone true)
local notation "linkD" => D.link L R hn hl hr

/-- Only ordinary copies with an unpaid delay are active. -/
def rightGate (g : Copy B ⊕ J) (e : ℕ) (f : Copy B → ℕ) : ℕ :=
  match g with
  | .inl a => if e < Grid.offset a.val.2 then f a else 0
  | .inr _ => 0

def rightChoice (g : Copy B) (e : ℕ) (i : LateIndex lo) :=
  if i.2 then 0 else
    match i.1.1 with
    | .signal (.inl h) => D.R.X h g.val.1 i.1.2.val (copyIndex B n e g)
    | _ => 0

variable [Fintype (Node I H)]

def rightLoad (g : Copy B ⊕ J) (e : ℕ) (x : Word (Node I H)) :=
  rightGate g e fun a => (LB).weighted (fun i => i.1.1) (stored lo (penalty A n))
    (D.rightChoice hn hl a e) x

variable [Nonempty I] [Nonempty J] [Fintype (Node J G)]

def rightSupply (g : Copy B ⊕ J) (e : ℕ) (x : Word (Node I H)) :=
  rightGate g e fun a => (LB).extend
    (fun z => D.privateGap L R hn hl hr e a z.1 z.2) x

def rightCap (g : Copy B ⊕ J) (e : ℕ) (x : Word (Node I H)) :=
  rightGate g e fun a => (LB).weighted (fun i => i.1.1) (stored lo (penalty A n))
    (Lift.Central.L (linkD).rightTable (linkD).tx (copyColumn hn hr e a)) x

end CodeCompletion.GraphCode.Sheet
