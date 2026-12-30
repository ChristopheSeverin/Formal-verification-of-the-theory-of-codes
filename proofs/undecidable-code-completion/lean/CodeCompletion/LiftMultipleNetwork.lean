module

public import CodeCompletion.LiftMultipleGraph
public import CodeCompletion.GraphNetworkForms

/-! # Evaluation of a network projection across a complete gap -/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Network

open Reading Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes Continuation
open Lift (Good poly)
open Lift.Cycle.Numbering (Column incident)
open Lift.Cycle.Numbering.Continuation (capacity tailValue)
open scoped Classical

variable {I H J G E : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {v w : View} {n : ℕ}
    {L : Represents A v} {b : Bool} {hn : 2 ≤ n} {hl : RigidFirst A} {f : Tags A → E}
    {C : E → E → Prop} {U : Bool → Set (Word E)}

abbrev way (L : Represents A v) (b : Bool) (f : Tags A → E) (u : Node I (Graph.Copy A))
    (k t : ℕ) (z : E) (y : Word E) :=
  toOrigin L f u k ++ f (transferTag A) :: (through b L f t ++ z :: y)

theorem weighted_delta [Fintype (Graph.Copy A ⊕ I)] (L : Represents A v)
    (u : Node I (Graph.Copy A)) (k : ℕ) (s : Graph.Copy A ⊕ I → ℕ) :
    let O := L.outer.numbering .outer
    O.weighted .delta (fun _ => 0) s (O.arc u .origin k) = privateValue u k s := by
  let O := L.outer.numbering .outer
  change (∑ a, O.token (.delta a) (O.arc u .origin k) * s a) = _
  cases u <;> cases k <;> simp [Lift.Cycle.Numbering.token_arc,privateValue]

theorem poly_equiv {α β : Type} {P : Set (Word α)} {Q : Set (Word β)}
    {x : Word α} {y : Word β} (h : x ∈ P ↔ y ∈ Q) : poly P x = poly Q y := by
  simp [poly,h]

theorem poly_coeff {α : Type} {P : Set (Word α)}
    {x : Word α} {a : ℕ} (h : x ∈ P ↔ 0 < a) (l : a ≤ 1) : poly P x = a := by
  simp only [poly,h]
  split <;> omega

theorem good_signed {P Q : Set (Word E)} {x : Word E}
    (h : 0 ≤ Lift.Multiple.signed (poly P) (poly Q) x) : Good (poly P) (poly Q) x := by
  unfold Lift.Multiple.signed at h
  unfold Good
  omega

namespace Projection
variable (M : Projection L b hn hl f C U)

local notation "O" => L.outer.numbering Zone.outer
local notation "T" => L.numbering (zone b)

include M

theorem rim_read (x : Word (Node I (Graph.Copy A))) :
    poly (U true) (x.map (f ∘ rimLetter)) = (O).P (outerOrders A) x :=
  poly_equiv (M.rim true x)

variable [Fintype (Node I (Graph.Copy A))] [Fintype (Column (outerOrders A))]

theorem cross_read (u : Node I (Graph.Copy A)) (k : ℕ) {y : Word (Node I H)}
    {a : Node I H} (h : (T).Runs .origin y a) :
    poly (U true) (toOrigin L f u k ++ f (transferTag A) :: y.map (f ∘ coreLetter)) =
      (table L b hn hl).correctP ((O).arc u .origin k) y := by
  have n := (table L b hn hl).binary ((O).arc u .origin k) y
  exact poly_coeff (M.transfer.lossP _ _ _ _ ((O).run_arc u .origin k) h) (by omega)


theorem zero_gap (u : Node I (Graph.Copy A)) (k : ℕ) (z : E) (y : Word E)
    (quiet : poly (U false) (z :: y) = 0)
    (noQ : ∀ a i, poly (U false) (way L b f a i 0 z y) = 0)
    (noP : ∀ i, i <+: y → poly (U true) (way L b f u k 0 z i) = 0) :
    Good (poly (U true)) (poly (U false)) (way L b f u k 0 z y) := by
  simp only [way,through,(T).arc_zero,List.map_nil,List.nil_append] at *
  apply good_signed
  apply (Attached.routes L b hn hl).zero u k _ _ _ _ (f ∘ coreLetter) _ _
    (M.rim_read _) _ quiet _ noP
  · exact M.cross_read u k (Lift.Cycle.Numbering.Runs.nil _)
  · intro j h
    obtain ⟨x,hx,rfl⟩ := List.suffix_map_iff.mp h
    obtain ⟨a,i,rfl⟩ := (O).suffix_terminal u k hx
    exact noQ a i

variable [Fintype I] [Fintype (Graph.Copy A ⊕ I)]

theorem positive_gap (u : Node I (Graph.Copy A)) (k d : ℕ) (z : E) (y : Word E)
    (share cap : Graph.Copy A ⊕ I → ℕ) (bound : ∀ s, share s ≤ cap s)
    (spanQ : ∀ a i, poly (U false) (way L b f a i (d+1) z y) = privateValue a i share)
    (quiet : ∀ a i, a = .origin ∨ (∃ j, a = .z j ∨ a = .c j) →
      tailValue (T) (poly (U false)) (f ∘ coreLetter) z y a i = 0)
    (dispatch : ∀ j, tailValue (T) (poly (U false)) (f ∘ coreLetter) z y (.a j) d =
      ∑ s with incident (outerOrders A) j s, share s)
    (far : Lift.Multiple.signed (fun i => poly (U true) (way L b f u k (d+1) z i))
      (poly (U false)) y =
      ∑ s, ((O).token (.delta s) ((O).arc u .origin k) : ℤ) *
        ((cap s : ℤ) - capacity (T) (poly (U false)) (f ∘ coreLetter) z y
          forget (Attached.lag b) d s)) :
    Good (poly (U true)) (poly (U false)) (way L b f u k (d+1) z y) := by
  apply good_signed
  refine (Attached.routes L b hn hl).positive_gap (Attached.outer L) u k _ _
    (f ∘ rimLetter) _ (f ∘ coreLetter) d _ _ share cap bound (fun x _ => M.rim_read x)
    ?_ ?_ (quiet _ _ (.inl rfl)) (fun i => quiet _ _ (.inr ⟨i,.inl rfl⟩))
    (fun i => quiet _ _ (.inr ⟨i,.inr rfl⟩)) dispatch far
  · intro a ha
    obtain ⟨t,h⟩ := ((T).run_arc .origin .origin (d+1)).of_prefix ha
    exact M.cross_read u k h
  · intro w hw
    obtain ⟨a,i,rfl⟩ := (O).suffix_terminal u k hw
    exact (spanQ a i).trans (weighted_delta L a i share).symm


theorem left_gap (u : Node I (Graph.Copy A)) (k d : ℕ) (z : E) (y : Word E)
    {gamma : ℕ} {G : Node I H → ℕ → ℕ} {share : Graph.Copy A ⊕ I → ℕ}
    (data : Attached.AttachmentData A b d gamma G share)
    (tail : ∀ a i, tailValue (T) (poly (U false)) (f ∘ coreLetter) z y a i = G a i)
    (gamma_le : gamma ≤ poly (U false) y)
    (spanQ : ∀ a i, poly (U false) (way L b f a i (d+1) z y) = privateValue a i share)
    (noP : ∀ i, i <+: y → poly (U true) (way L b f u k (d+1) z i) = 0) :
    Good (poly (U true)) (poly (U false)) (way L b f u k (d+1) z y) := by
  refine M.positive_gap u k d z y share
    (capacity (T) (poly (U false)) (f ∘ coreLetter) z y forget (Attached.lag b) d) ?_ spanQ
    (fun a i h => (tail a i).trans (data.quiet a i h))
    (fun i => (tail _ _).trans (data.dispatch i)) ?_
  · intro s
    apply (data.cap s).trans
    unfold capacity
    split
    · exact gamma_le
    · exact (tail _ _).symm.le
  · rw [Lift.Multiple.signed_left_zero _ _ _ noP]
    simp

theorem probe_gap (u : Node I (Graph.Copy A)) (k d : ℕ) {D : Set (Phase I H)}
    (hD : Phase.Probe (Graph.inc A) D)
    (spanQ : ∀ a i, poly (U false) (way L b f a i (d+1) (f (coreEnd A D)) []) =
      privateValue a i (probeShare A b D d))
    (noP : poly (U true) (way L b f u k (d+1) (f (coreEnd A D)) []) = 0) :
    Good (poly (U true)) (poly (U false)) (way L b f u k (d+1) (f (coreEnd A D)) []) := by
  refine M.left_gap u k d _ _ (Attached.probe L b hn hl hD d) ?_ ?_ spanQ ?_
  · intro a i
    exact poly_equiv ((M.probeIn_read false _ D).trans
      ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨rfl,hD,h⟩⟩)
  · have h : [] ∈ U false := (M.core false []).mpr ((T).right_empty _)
    simp [poly,h]
  · intro i hi
    simpa [List.prefix_nil.mp hi] using noP

end Projection

end CodeCompletion.GraphCode.Network
