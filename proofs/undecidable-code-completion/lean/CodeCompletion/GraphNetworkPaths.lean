module

public import CodeCompletion.GraphNetworkPathsSplit

/-! # The coefficient inequality on paths of degree at most one

The isolated letters (unused probe indices) have neither an initial nor
a terminal port. The precise condition needed there is disjointness of
the two factor languages on those one-letter words.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Network

open Reading Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes ThreeWordCodes.WordSeries
open Lift (Good poly mirror)
open Lift.Cycle.Numbering (Column)
open scoped Classical

variable {I H J G E : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {v w : View}
    {L : Represents A v} {R : Represents B w} {n : ℕ}

theorem singleton_good {P Q : Set (Word E)} (hp : [] ∈ P) (hq : [] ∈ Q) (a : E) :
    Good (poly P) (poly Q) [a] ↔ ¬ ([a] ∈ P ∧ [a] ∈ Q) := by
  by_cases h : [a] ∈ P <;> by_cases k : [a] ∈ Q <;>
    simp [Good,conv_cons,conv_nil,letters,epsilon,shift,poly,hp,hq,h,k]

variable [Fintype (Node I (Graph.Copy A))] [Fintype (Column (outerOrders A))]
    {hn : 2 ≤ n} {hl : RigidFirst A} {hr : RigidFirst B}

theorem leg_good {d : Bool} {g : Tags A → E} {C : E → E → Prop} {P Q : Set (Word E)}
    (S : SideAgreement d L hn hl g C P Q) (U : ProbeTables d L hn hl g C P Q)
    (T : TransferTables d L hn hl g C P Q)
    (isol : ∀ a, (ends d L a).1 = none → (ends d L a).2 = none →
      ¬ ([g a] ∈ P ∧ [g a] ∈ Q))
    {p q x} (leg : Leg d L p q x) (non : x ≠ []) (le : sideCost A x ≤ 1) :
    Good (poly P) (poly Q) (x.map g) := by
  cases leg with
  | core run =>
    rw [innerWord,List.map_map]
    exact S.core.good (fun e => non (e ▸ rfl)) run.chain
  | rim run =>
    rw [outerWord,List.map_map]
    exact S.rim.good (fun e => non (e ▸ rfl)) run.chain
  | @probe u x D run valid =>
    obtain ⟨k,rfl⟩ := run.as_arc
    rw [List.map_append,List.map_singleton,innerWord,List.map_map]
    exact (U.inner D valid).good S.core u k
  | @rimProbe u x D run valid =>
    obtain ⟨k,rfl⟩ := run.as_arc
    rw [List.map_append,List.map_singleton,outerWord,List.map_map]
    exact (U.outer D valid).good S.rim u k
  | gate pre post =>
    rw [List.map_append,List.map_cons,outerWord,innerWord,List.map_map,List.map_map]
    exact T.good S.rim S.core pre post
  | gateProbe pre post valid => simp at le
  | isolated a src dst =>
    exact (singleton_good S.core.left_nil S.core.right_nil _).mpr (isol a src dst)

def Separated (L : Represents A v) (R : Represents B w) (P Q : Set (Word (Alphabet A B))) :=
  ∀ a, (ports L R a).1 = none → (ports L R a).2 = none → ¬ ([a] ∈ P ∧ [a] ∈ Q)

variable [Nonempty I] [Nonempty J] [Fintype (Node I H)] [Fintype (Node J G)]
    [Fintype (Node J (Graph.Copy B))] [Fintype (Column (outerOrders B))]
    [Fintype (Column (innerOrders B hn hr))] {D : Sheet A B n}
    {P Q : Set (Word (Alphabet A B))}

theorem good_low (T : Tables D L R hn hl hr (compose L R) P Q)
    (sep : Separated L R P Q) {z : Word (Alphabet A B)} (non : z ≠ [])
    (path : z.IsChain (compose L R)) (no : noEntry z) (le : degree z ≤ 1) :
    Good (poly P) (poly Q) z := by
  cases classify path no with
  | left leg =>
    rw [degree_west] at le
    refine leg_good T.left T.probes T.transfer ?_ leg (fun e => non (e ▸ rfl)) le
    intro a src dst
    exact sep _ (by simp [ports,src]) (by simp [ports,dst])
  | right leg =>
    rw [degree_east] at le
    apply (good_reverse _).mp
    refine leg_good T.right T.probes' T.transfer' ?_ leg (fun e => non (e ▸ rfl)) le
    intro a src dst h
    apply sep (east A B a) (by simp [ports,east,dst]) (by simp [ports,east,src])
    exact ⟨h.2,h.1⟩
  | middle left right =>
    rw [degree_middle] at le
    cases left with
    | gate pre post => simp at le
    | @core u _ x run =>
      cases right with
      | gate pre post => simp at le
      | @core t _ y run' =>
        obtain ⟨k,rfl⟩ := run.as_arc
        obtain ⟨j,rfl⟩ := run'.as_arc
        rw [innerWord,innerWord,List.map_map,List.map_map,← List.map_reverse]
        exact T.central.good (D.balanced L R hn hl hr) u t k j

end CodeCompletion.GraphCode.Network
