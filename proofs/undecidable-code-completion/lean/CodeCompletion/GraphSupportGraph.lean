module

public import CodeCompletion.GraphSupportCentral
public import CodeCompletion.GraphSupportProbes

/-! # From edge coefficients to typed generators

The conclusion of this file uses the precise paths consumed by the
packing argument. The hypotheses keep the connector matrix, the factor
tables and the transfer paths explicit.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode

open Reading Grid.Replicate Grid.Replicate.Blocks Lift.Cycle ThreeWordCodes
open Lift.Cycle.Numbering (Link Column)

variable {I J H G M N : Type} {A : Grid.Axis I H} {B : Grid.Axis J G}
  {v w : View} {L : Represents A v} {R : Represents B w}
  {o : Orders I (H ⊕ I)} {p : Orders J (G ⊕ J)}

theorem numbering_unique {S : Type} {l : Layout I S} (b c : Numbering l) : b = c := by
  have bound (b c : Numbering l) : b.N ≤ c.N := by
    by_contra! h
    obtain ⟨x,e⟩ := b.full c.N h
    exact (c.bound x).ne e
  have e := Nat.le_antisymm (bound b c) (bound c b)
  cases b
  cases c
  congr

def leftLetter (A : Grid.Axis I H) (B : Grid.Axis J G) (a : Node I H) : Alphabet A B :=
  .inl (.inl (vertexPhase a))

def rightLetter (A : Grid.Axis I H) (B : Grid.Axis J G) (a : Node J G) : Alphabet A B :=
  .inr (.inl (.inl (vertexPhase a)))

variable {D : Link (L.route .left) (R.route .right) o p M N}

theorem typed_central (D : Link (L.route .left) (R.route .right) o p M N)
    (u : Phase I H) (d : ℕ) (s : Phase J G) :
    centralPath L R u d s =
      (D.L.arc (vertexPhase.symm u) .origin d).map (leftLetter A B) ++
      (.inr (.inr ())) :: (D.R.arc (vertexPhase.symm s) .origin 0).reverse.map
        (rightLetter A B) := by
  rw [centralPath,L.map_corePath,R.map_corePath,List.append_assoc,List.map_reverse,
    numbering_unique D.L (L.numbering .left),numbering_unique D.R (R.numbering .right)]
  rfl

/-- A positive matrix entry at the required row and column coordinates. -/
def LinkHit (D : Link (L.route .left) (R.route .right) o p M N)
    (u : Phase I H) (d : ℕ) (s : Phase J G) : Prop :=
  ∃ i j, 0 < D.tx i j ∧ D.leftSite i = vertexPhase.symm u ∧ D.leftDelay i = d ∧
    D.rightSite j = vertexPhase.symm s ∧ D.rightDelay j = 0

variable [Fintype M] [Fintype N] [Fintype (Column p)]
  {C : Alphabet A B → Alphabet A B → Prop} {P Q : Set (Word (Alphabet A B))}

theorem central_support (h : LinkAgreement D (leftLetter A B) (rightLetter A B)
    (.inr (.inr ())) C P Q) (bal : D.Balanced)
    {u : Phase I H} {d : ℕ} {s : Phase J G} (hit : LinkHit D u d s) :
    centralPath L R u d s ∈ Lift.positivePaths C P Q := by
  obtain ⟨i,j,hij,hi,hd,hj,he⟩ := hit
  rw [typed_central D,← hi,← hd,← hj,← he]
  exact h.prescribed bal i j hij

/-- Assembly on the common typed alphabet. In the two transfer
hypotheses only the designated transfer words occur. -/
theorem Generators.of_agreement {n : ℕ} {hn : 2 ≤ n} {hl : RigidFirst A} {hr : RigidFirst B}
    {pins : H → G → Prop}
    {D' : Link (L.route .left) (R.route .right) (innerOrders A hn hl) (innerOrders B hn hr) M N}
    [Fintype (Column (innerOrders B hn hr))]
    (cl : SideAgreement true L hn hl Sum.inl C P Q)
    (cr : SideAgreement false R hn hr (Sum.inr ∘ Sum.inl)
      (Lift.revRel C) (Lift.mirror Q) (Lift.mirror P))
    (pl : ProbeTables true L hn hl Sum.inl C P Q)
    (pr : ProbeTables false R hn hr (Sum.inr ∘ Sum.inl)
      (Lift.revRel C) (Lift.mirror Q) (Lift.mirror P))
    (tl : ∀ r, (L.transferPath true r).map Sum.inl ∈ Lift.positivePaths C P Q)
    (tr : ∀ r, ((R.transferPath false r).map (Sum.inr ∘ Sum.inl)).reverse ∈
      Lift.positivePaths C P Q)
    (central : LinkAgreement D' (leftLetter A B) (rightLetter A B) (.inr (.inr ())) C P Q)
    (bal : D'.Balanced)
    (ordinary : ∀ i j u d s, Phase.Contact i j u d s → LinkHit D' u d s)
    (pinned : ∀ h g, pins h g → LinkHit D' (.signal h) 0 (.signal g)) :
    Generators L R pins (Lift.positivePaths C P Q) where
  left := cl.with_probes pl tl
  right := reverse_side (cr.with_probes pr (fun r => (positive_reverse _).mpr (tr r)))
  contact i j u d s hit := central_support central bal (ordinary i j u d s hit)
  pin h g hit := central_support central bal (pinned h g hit)

end CodeCompletion.GraphCode
