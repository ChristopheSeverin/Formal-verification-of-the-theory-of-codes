module

public import CodeCompletion.GraphSheetHits
public import CodeCompletion.GraphSupportAssembly
public import CodeCompletion.GraphPacking

/-! # The prescribed support follows from local agreement

The matrix and the transfer paths are fully determined by the two
numberings and the periodic rectangle. A pair of factors agreeing with
these tables on single connectors already has every required generator.
No condition on the support of paths crossing multiple connectors enters
this argument.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode

open Reading Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes
open Lift.Cycle.Numbering (Column)

variable {I J H G : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {n : ℕ}
    {v w : View}

variable [Nonempty I] [Nonempty J] [Fintype (Node I H)] [Fintype (Node J G)]
    [Fintype (Node I (Graph.Copy A))] [Fintype (Node J (Graph.Copy B))]
    (D : Sheet A B n) (L : Represents A v) (R : Represents B w)
    (hn : 2 ≤ n) (hl : RigidFirst A) (hr : RigidFirst B)

variable [Fintype (Column (outerOrders A))] [Fintype (Column (outerOrders B))]
    [Fintype (Column (innerOrders B hn hr))]

structure Tables (C : Alphabet A B → Alphabet A B → Prop)
    (P Q : Set (Word (Alphabet A B))) : Prop where
  left : SideAgreement true L hn hl Sum.inl C P Q
  right : SideAgreement false R hn hr (Sum.inr ∘ Sum.inl)
    (Lift.revRel C) (Lift.mirror Q) (Lift.mirror P)
  probes : ProbeTables true L hn hl Sum.inl C P Q
  probes' : ProbeTables false R hn hr (Sum.inr ∘ Sum.inl)
    (Lift.revRel C) (Lift.mirror Q) (Lift.mirror P)
  transfer : TransferTables true L hn hl Sum.inl C P Q
  transfer' : TransferTables false R hn hr (Sum.inr ∘ Sum.inl)
    (Lift.revRel C) (Lift.mirror Q) (Lift.mirror P)
  central : LinkAgreement (D.link L R hn hl hr)
    (leftLetter A B) (rightLetter A B) (.inr (.inr ())) C P Q

theorem Tables.generators {C : Alphabet A B → Alphabet A B → Prop}
    {P Q : Set (Word (Alphabet A B))} {pins : H → G → Prop}
    (T : Tables D L R hn hl hr C P Q)
    (hp : ∀ h g, pins h g → D.R.X h g 0 0 = 1) :
    Generators L R pins (Lift.positivePaths C P Q) :=
  Generators.of_tables T.left T.right T.probes T.probes' T.transfer T.transfer' T.central
    (D.balanced L R hn hl hr) (D.contacts L R hn hl hr)
    (fun h g e => D.pin L R hn hl hr h g (hp h g e))

end CodeCompletion.GraphCode
