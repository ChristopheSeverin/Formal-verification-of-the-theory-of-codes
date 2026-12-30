module

public import CodeCompletion.GraphNetworkBounds
public import CodeCompletion.GraphSheetRightSupport

/-! # The factors are finite and realize every spanning coefficient

Each correction is binary. Injectivity of spelling gives equality of
the indicator with the intended coefficient. The degree argument then
lifts this equality from the correction alone to the whole factor.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Network

open Reading Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes Continuation
open Lift.Cycle.Numbering (Column)
open scoped Classical

variable {I H J G : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {v w : View} {n : ℕ}

variable [Nonempty I] [Nonempty J] (D : Sheet A B n)
    (L : Represents A v) (R : Represents B w)
    (hn : 2 ≤ n) (hl : RigidFirst A) (hr : RigidFirst B)


variable [Fintype (Node J G)] [Fintype (Node I H)]
    [Fintype (Column (innerOrders B hn hr))]

local notation "LB" => L.numbering (zone true)
local notation "RB" => R.numbering (zone false)
local notation "C" => coeff D L R hn hl hr
local notation "X" => extras D L R hn hl hr
local notation "U" => factors D L R hn hl hr

theorem coeff_binary (p : Bool) (a : Form A B) : C p a ≤ 1 := by
  rcases a with ⟨x,T⟩|⟨y,T⟩|⟨⟨u,k⟩|⟨u,k,_|d⟩,⟨v,j⟩|⟨v,j,_|e⟩⟩ <;>
    cases p <;> simp only [coeff,Bool.false_eq_true,↓reduceIte] <;> try exact Nat.zero_le _
  all_goals first
    | exact probe_binary _ _ _
    | exact private_le _ _ (D.tailShare_binary R hn hr _ _)
    | exact private_le _ _ (triple_binary D hn hr _ _ _ _)
    | exact private_le _ _ (fun s => D.rightLoad_binary L hn hl s _ _)
    | exact private_le _ _ (fun s => D.rightSupply_binary L R hn hl hr s _ _)

theorem coeff_read (p : Bool) (a : Form A B) (h : 2 ≤ a.num) :
    Lift.poly (U p) (spell L R a) = C p a := by
  have large : 2 ≤ degree (spell L R a) := by rw [spell_num]; exact h
  have le := coeff_binary D L R hn hl hr p a
  unfold Lift.poly factors
  rw [extend_large D L R hn hl hr p large,extras_read]
  split <;> omega

theorem coeff_bounded (p : Bool) (a : Form A B) (h : 0 < C p a) :
    a.bounded n := by
  cases a with
  | probeL x T =>
    cases p
    · exact probe_bounded n true T x h
    · exact (Nat.lt_irrefl 0 h).elim
  | probeR y T =>
    cases p
    · exact (Nat.lt_irrefl 0 h).elim
    · exact probe_bounded n false T y h
  | both x y =>
    rcases x with ⟨u,k⟩|⟨u,k,_|d⟩
    · rcases y with ⟨v,j⟩|⟨v,j,_|e⟩
      · exact (Nat.lt_irrefl 0 h).elim
      · exact (Nat.lt_irrefl 0 h).elim
      · rw [coeff] at h
        obtain ⟨s,rfl,rfl,hs⟩ := private_pos h
        cases p
        · obtain ⟨he,u',k',hk,eq,_⟩ := D.rightSupply_support L R hn hl hr s e _ hs
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj
            ((LB).terminal_inj (a₁ := (u',k')) (a₂ := (u,k)) eq)
          exact ⟨hk,rfl,he⟩
        · obtain ⟨he,u',k',hk,eq,_⟩ := D.rightLoad_support L hn hl s e _ hs
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj
            ((LB).terminal_inj (a₁ := (u',k')) (a₂ := (u,k)) eq)
          exact ⟨hk,rfl,he⟩
    · cases y <;> exact (Nat.lt_irrefl 0 h).elim
    · rcases y with ⟨v,j⟩|⟨v,j,t⟩ <;> cases p <;> try exact (Nat.lt_irrefl 0 h).elim
      · simp only [coeff,Bool.false_eq_true,↓reduceIte] at h
        obtain ⟨s,rfl,rfl,hs⟩ := private_pos h
        obtain ⟨hd,c,heq,_⟩ := D.tailShare_support R hn hr d _ s hs
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((RB).terminal_inj
          (a₁ := (c.site,c.idx)) (a₂ := (v,j)) (List.reverse_injective heq))
        exact ⟨⟨rfl,hd⟩,c.lt.trans_le (Lift.Cycle.Numbering.order_le _ _)⟩
      · simp only [coeff,Bool.false_eq_true,↓reduceIte] at h
        obtain ⟨s,rfl,rfl,hs⟩ := private_pos h
        obtain ⟨hd,rfl,ht⟩ := triple_bounded D hn hr d v j t s hs
        exact ⟨⟨rfl,hd⟩,rfl,ht⟩

variable [Fintype (Node I (Graph.Copy A))] [Fintype (Node J (Graph.Copy B))]

theorem extras_finite (p : Bool) : (X p).Finite :=
  ((finite_forms A B n).subset (fun a h => coeff_bounded D L R hn hl hr p a h)).image _

variable [Fintype (Column (outerOrders A))] [Fintype (Column (outerOrders B))]

theorem factors_finite (p : Bool) : (U p).Finite :=
  (base_finite D L R hn hl hr p).union (extras_finite D L R hn hl hr p)

theorem factors_tables : Tables D L R hn hl hr (compose L R) (U true) (U false) :=
  tables D L R hn hl hr (extras_separate D L R hn hl hr)

end CodeCompletion.GraphCode.Network
