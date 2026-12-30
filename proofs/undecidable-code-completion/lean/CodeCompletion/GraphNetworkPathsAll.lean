module

public import CodeCompletion.GraphNetworkPathsMany
public import CodeCompletion.GraphNetworkProjection

/-! # Reduction of the path inequalities to the two orientations of a transfer

The projections handle all isolated letters. Entries necessarily occur at
an endpoint and are absent from both factors. Only paths classified by
`Many` still require an inequality involving spanning terms.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Network

open Reading Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes
open Lift (Good poly mirror revRel)
open Lift.Cycle.Numbering (Column)

variable {I H J G E : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {v w : View}
    {L : Represents A v} {R : Represents B w} {n : ℕ}
    {hn : 2 ≤ n} {hl : RigidFirst A} {hr : RigidFirst B}

theorem Projection.isolated {d : Bool} {f : Tags A → E} {C : E → E → Prop}
    {U : Bool → Set (Word E)} (M : Projection L d hn hl f C U)
    (a : Tags A) (dst : (ends d L a).2 = none) : [f a] ∉ U true := by
  intro h
  rcases a with _|_|_|D|D|_ <;> cases dst
  · exact Bool.noConfusion ((M.probeIn_read true [] D).mp h).1
  · exact Bool.noConfusion ((M.probeOut_read true [] D).mp h).1

theorem separated_of_projections {C : Alphabet A B → Alphabet A B → Prop}
    {U V : Bool → Set (Word (Alphabet A B))}
    (M : Projection L true hn hl (west A B) C U)
    (N : Projection R false hn hr (east A B) (revRel C) V)
    (e : V true = mirror (U false)) : Separated L R (U true) (U false) := by
  rintro (a|a|x) src dst ⟨hp,hq⟩
  · exact M.isolated a (by simpa [ports] using dst) hp
  · apply N.isolated a (by simpa [ports] using src)
    rw [e]
    exact hq
  · cases src

private theorem first_of_forbidden {C : E → E → Prop} {a : E} (start : ∀ b, ¬ C b a)
    {z : Word E} (path : z.IsChain C) (h : a ∈ z) : ∃ t, z = a :: t := by
  induction z with
  | nil => cases h
  | cons b z ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_,rfl⟩
    · obtain ⟨t,rfl⟩ := ih path.tail h
      exact (start b (List.isChain_cons_cons.mp path).1).elim

private theorem entry_good {C : E → E → Prop} {f : Tags A → E} {d : Bool}
    {P Q : Set (Word E)} (M : SideAgreement d L hn hl f C P Q)
    {k i} (start : ∀ a, ¬ C a (f (entryTag A k i)))
    {z : Word E} (path : z.IsChain C) (h : f (entryTag A k i) ∈ z) :
    Good (poly P) (poly Q) z := by
  obtain ⟨t,rfl⟩ := first_of_forbidden start path h
  rw [Good,(entry_coefficient M.core.left_nil (M.omitP k i) (M.omitQ k i) t).1]
  exact Nat.zero_le _

variable [Fintype (Node I (Graph.Copy A))] [Fintype (Column (outerOrders A))]
    [Nonempty I] [Nonempty J] [Fintype (Node I H)] [Fintype (Node J G)]
    [Fintype (Node J (Graph.Copy B))] [Fintype (Column (outerOrders B))]
    [Fintype (Column (innerOrders B hn hr))] {D : Sheet A B n}
    {P Q : Set (Word (Alphabet A B))}

theorem good_with_entry (T : Tables D L R hn hl hr (compose L R) P Q)
    {z : Word (Alphabet A B)} (path : z.IsChain (compose L R)) (h : ¬noEntry z) :
    Good (poly P) (poly Q) z := by
  by_contra bad
  apply h
  constructor
  · intro k i hm
    exact bad (entry_good T.left (by simp [compose,ports,entryTag,ends,join]) path hm)
  · intro k i hm
    apply bad
    rw [← List.reverse_reverse z]
    apply (good_reverse _).mp
    exact entry_good T.right
      (by simp [revRel,compose,ports,Function.comp_apply,entryTag,ends,join])
      (List.isChain_reverse.mpr path) (List.mem_reverse.mpr hm)

theorem good_all (T : Tables D L R hn hl hr (compose L R) P Q)
    (sep : Separated L R P Q)
    (left : ∀ z, Many true L (west A B) false R (east A B) (cross A B) z →
      Good (poly P) (poly Q) z)
    (right : ∀ z, Many false R (east A B) true L (west A B) (cross A B) z →
      Good (poly (mirror Q)) (poly (mirror P)) z)
    (z : Word (Alphabet A B)) (non : z ≠ []) (path : z.IsChain (compose L R)) :
    Good (poly P) (poly Q) z := by
  by_cases no : noEntry z
  · by_cases le : degree z ≤ 1
    · exact good_low T sep non path no le
    · rcases high path no (by omega) with h | h
      · exact left _ h
      · simpa only [List.reverse_reverse] using (good_reverse _).mp (right _ h)
  · exact good_with_entry T path no

end CodeCompletion.GraphCode.Network
