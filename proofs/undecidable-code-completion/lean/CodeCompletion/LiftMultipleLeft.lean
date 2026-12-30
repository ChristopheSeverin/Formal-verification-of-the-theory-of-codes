module

public import CodeCompletion.LiftMultipleSpells
public import CodeCompletion.GraphSheetRightBoth

/-! # The left attachment across the central edge

The tail may already contain the opposite transfer. Every prefix of
such a tail has a wing description, so the absence of the first factor
on all these cuts follows from the same coefficient table.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Network

open Reading Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes Continuation
open Lift (Good poly mirror)
open Lift.Cycle.Numbering (Column incident)
open Lift.Cycle.Numbering.Continuation (capacity tailValue)
open scoped Classical

variable {I H J G E : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {v w : View} {n : ℕ}

variable [Nonempty I] [Nonempty J] (D : Sheet A B n)
    (L : Represents A v) (R : Represents B w)
    (hn : 2 ≤ n) (hl : RigidFirst A) (hr : RigidFirst B)
    [Fintype (Node J G)] [Fintype (Node I H)] [Fintype (Column (innerOrders B hn hr))]
    {X : Family A B} (hX : Separate X)

local notation "LB" => L.numbering (zone true)
local notation "RB" => R.numbering (zone false)
local notation "U" => extend D L R hn hl hr X
local notation "P" => poly (U true)
local notation "Q" => poly (U false)
local notation "fc" => coeff D L R hn hl hr
local notation "linkD" => D.link L R hn hl hr
local notation "lW" => west A B
local notation "rW" => east A B
local notation "K" => cross A B

variable (read : ∀ (p : Bool) (a : Form A B), 2 ≤ a.num →
  poly (extend D L R hn hl hr X p) (spell L R a) = coeff D L R hn hl hr p a)

variable [Fintype (Node I (Graph.Copy A))] [Fintype (Column (outerOrders A))]
    [Fintype I] [Fintype (Graph.Copy A ⊕ I)]

include hX read

private theorem left_case (u : Node I (Graph.Copy A)) (k t : ℕ) (y : Wing B)
    {gamma : ℕ} {G : Node I H → ℕ → ℕ} {share : ℕ → Graph.Copy A ⊕ I → ℕ}
    (data : ∀ d, Attached.AttachmentData A true d gamma G (share d))
    (tail : ∀ a i, tailValue (LB) (Q) (lW ∘ coreLetter) (K)
      (orient A B (leg R false y)) a i = G a i)
    (bound : gamma ≤ (Q) (orient A B (leg R false y)))
    (pos : ∀ a i d, fc false (.both (.turn a i (d+1)) y) = privateValue a i (share d)) :
    Good (P) (Q) (way L true (lW) u k t (K) (orient A B (leg R false y))) := by
  have M := projectWest D L R hn hl hr hX
  have noP := left_noP D L R hn hl hr read u k t y
  cases t with
  | zero =>
    refine M.zero_gap u k _ _ ?_ ?_ noP
    · have h := (tail .origin 0).trans ((data 0).quiet _ _ (.inl rfl))
      rwa [tailValue,(LB).arc_zero,List.map_nil,List.nil_append] at h
    · intro a i
      refine (left_extra D L R hn hl hr read false a i 0 y).trans ?_
      cases y <;> rfl
  | succ d =>
    exact M.left_gap u k d _ _ (data d) tail bound
      (fun a i => (left_extra D L R hn hl hr read false a i (d+1) y).trans (pos a i d)) noP


theorem center_left (u : Node I (Graph.Copy A)) (k t : ℕ) (a : Node J G) (j : ℕ) :
    Good (P) (Q) (way L true (lW) u k t (K) (((RB).arc a .origin j).map (rW ∘ coreLetter)).reverse) := by
  rw [← map_plain R false (rW) a j]
  refine left_case D L R hn hl hr hX read u k t (.plain a j)
    (share := fun d => D.tailShare R hn hr d ((RB).arc a .origin j).reverse)
    (fun d => Attached.central L hn hl D R hr d ((RB).arc a .origin j).reverse)
    ?_ ?_ (fun _ _ _ => rfl)
  · intro s i
    rw [tailValue,← spell_from L R s i (.plain a j),spell_plain]
    exact center_read D L R hn hl hr hX false _ _
  · rw [orient,map_plain,List.reverse_reverse]
    have h := (projectEast D L R hn hl hr hX).core true ((RB).arc a .origin j)
    exact ((poly_equiv h).symm.trans (poly_mirror (U false) _)).le

variable [Fintype (Node J (Graph.Copy B))] [Fintype (Column (outerOrders B))]

theorem center_both (u : Node I (Graph.Copy A)) (k t : ℕ) (a : Node J (Graph.Copy B)) (j r : ℕ) :
    Good (P) (Q) (way L true (lW) u k t (K)
      (toOrigin R (rW) a j ++ rW (transferTag B) :: through false R (rW) r).reverse) := by
  rw [← map_turn R false (rW) a j r]
  refine left_case D L R hn hl hr hX read u k t (.turn a j r)
    (share := fun d => bothShare D hn hr d a j r)
    (fun d => Attached.both L hn hl D R hr d a j r)
    ?_ ?_ (fun _ _ _ => rfl)
  · intro s i
    rw [tailValue,← spell_from L R s i (.turn a j r)]
    refine (read false (.both (.plain s i) (.turn a j r)) (by change 2 ≤ 2; exact le_rfl)).trans ?_
    cases r <;> rfl
  · rw [orient,map_turn]
    have h := (projectEast D L R hn hl hr hX).cross_read a j ((RB).run_arc .origin .origin r)
    exact (h.symm.trans (poly_mirror (U false) _)).le

end CodeCompletion.GraphCode.Network
