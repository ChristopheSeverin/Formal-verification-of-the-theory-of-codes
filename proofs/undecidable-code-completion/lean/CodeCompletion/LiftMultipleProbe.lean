module

public import CodeCompletion.LiftMultipleSpells

/-! # Two-connector paths ending in a probe -/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Network

open Reading Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes Continuation
open Lift (Good poly mirror)
open Lift.Cycle.Numbering (Column incident)
open Lift.Cycle.Numbering.Continuation (capacity tailValue)
open scoped Classical

variable {I H J G E : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {v w : View} {n : ℕ}

theorem Projection.probe_all {L : Represents A v} {b : Bool} {hn : 2 ≤ n} {hl : RigidFirst A}
    {f : Tags A → E} {C : E → E → Prop} {U : Bool → Set (Word E)}
    (M : Projection L b hn hl f C U)
    [Fintype (Node I (Graph.Copy A))] [Fintype (Column (outerOrders A))]
    [Fintype I] [Fintype (Graph.Copy A ⊕ I)] (u : Node I (Graph.Copy A)) (k t : ℕ)
    {D : Set (Phase I H)} (hD : Phase.Probe (Graph.inc A) D)
    (read : ∀ p a i, poly (U p) (way L b f a i t (f (coreEnd A D)) []) =
      if p then 0 else probeCoeff A b D (.turn a i t)) :
    Good (poly (U true)) (poly (U false)) (way L b f u k t (f (coreEnd A D)) []) := by
  cases t with
  | zero =>
    refine M.zero_gap u k _ _ ?_ (fun a i => read false a i) ?_
    · have h := (Attached.probe L b hn hl hD 0).quiet .origin 0 (.inl rfl)
      have e : poly (U false) (((L.numbering (zone b)).arc .origin .origin 0).map
          (f ∘ coreLetter) ++ [f (innerExit A D)]) = 0 :=
        (poly_equiv ((M.probeIn_read false _ D).trans
          ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨rfl,hD,h⟩⟩)).trans h
      rw [(L.numbering (zone b)).arc_zero,List.map_nil,List.nil_append] at e
      exact e
    · intro i hi
      rw [List.prefix_nil.mp hi]
      exact read true u k
  | succ d =>
    refine M.probe_gap u k d hD ?_ (read true u k)
    intro a i
    exact (read false a i).trans (by simp [probeCoeff,hD])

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

include hX read


theorem probe_left [Fintype (Node I (Graph.Copy A))] [Fintype (Column (outerOrders A))]
    [Fintype I] [Fintype (Graph.Copy A ⊕ I)]
    (u : Node I (Graph.Copy A)) (k t : ℕ)
    {Y : Set (Phase I H)} (hY : Phase.Probe (Graph.inc A) Y) :
    Good (P) (Q) (way L true (lW) u k t (lW (coreEnd A Y)) []) := by
  refine (projectWest D L R hn hl hr hX).probe_all u k t hY ?_
  intro p a i
  exact (congrArg (poly (U p)) (spell_probeL L R a i t Y)).symm.trans
    (read p (.probeL (.turn a i t) Y) (by change 2 ≤ 2; exact le_rfl))

theorem probe_right [Fintype (Node J (Graph.Copy B))] [Fintype (Column (outerOrders B))]
    [Fintype J] [Fintype (Graph.Copy B ⊕ J)]
    (u : Node J (Graph.Copy B)) (k t : ℕ)
    {Y : Set (Phase J G)} (hY : Phase.Probe (Graph.inc B) Y) :
    Good (poly (mirror (U false))) (poly (mirror (U true)))
      (way R false (rW) u k t (rW (coreEnd B Y)) []) := by
  refine (projectEast D L R hn hl hr hX).probe_all u k t hY ?_
  intro p a i
  refine (poly_mirror (U (!p)) _).trans
    ((congrArg (poly (U (!p))) (spell_probeR L R a i t Y)).symm.trans
    ((read (!p) (.probeR (.turn a i t) Y) (by change 2 ≤ 2; exact le_rfl)).trans ?_))
  cases p <;> rfl

end CodeCompletion.GraphCode.Network
