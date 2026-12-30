module

public import CodeCompletion.GraphSheetRightGain
public import CodeCompletion.GraphNetworkForms
public import CodeCompletion.LiftMultipleGraph

/-! # The allocation on all three-connector tails

The active tails are exactly those ending on an ordinary right private
master with zero outer delay and an unpaid positive inner gap. Their
early supply is one. All other tails have zero demand.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Attached

open Reading Network
open Lift.Cycle.Numbering (Column extend_terminal)
open scoped Classical

variable {I H J G : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {v w : View} {n : ℕ}
    (L : Represents A v) (hn : 2 ≤ n) (hl : RigidFirst A) (D : Sheet A B n)
    (R : Represents B w) (hr : RigidFirst B)

local notation "LB" => L.numbering (zone true)

variable [Nonempty I] [Nonempty J] [Fintype (Node J G)] [Fintype (Node I H)]

def bothG (u : Node J (Graph.Copy B)) (k t : ℕ) (a : Node I H) (i : ℕ) : ℕ :=
  match t with
  | 0 => 0
  | e+1 => privateValue u k (fun s => D.rightSupply L R hn hl hr s e ((LB).arc a .origin i))

theorem active_bothG (g : Graph.Copy B) (e : ℕ) (h : e < Grid.offset g.val.2) :
    bothG L hn hl D R hr (.delta (.inl g)) 0 (e+1) = D.privateGap L R hn hl hr e g := by
  funext a i
  simp only [bothG,privateValue,Sheet.rightSupply,Sheet.rightGate,h,ite_true,extend_terminal]

private theorem inactive_bothG (u : Node J (Graph.Copy B)) (k t : ℕ)
    (h : ¬∃ g : Graph.Copy B, ∃ e, u = .delta (.inl g) ∧ k = 0 ∧ t = e+1 ∧
      e < Grid.offset g.val.2) :
    bothG L hn hl D R hr u k t = fun _ _ => 0 := by
  funext a i
  cases t with
  | zero => rfl
  | succ e =>
    apply Nat.eq_zero_of_not_pos
    intro hp
    simp only [bothG] at hp
    obtain ⟨g,rfl,rfl,hs⟩ := private_pos hp
    rcases g with g|j
    · have he : ¬e < Grid.offset g.val.2 := fun hx => h ⟨g,e,rfl,rfl,rfl,hx⟩
      simp [Sheet.rightSupply,Sheet.rightGate,he] at hs
    · exact Nat.lt_irrefl _ hs


variable [Fintype (Graph.Copy A ⊕ I)] [Fintype (Node J (Graph.Copy B))]
    [Fintype (Column (outerOrders B))]

theorem both (d : ℕ) (u : Node J (Graph.Copy B)) (k t : ℕ) :
    AttachmentData A true d ((Continuation.table R false hn hr).correctP
      ((R.outer.numbering .outer).arc u .origin k)
      ((R.numbering (zone false)).arc .origin .origin t))
      (bothG L hn hl D R hr u k t) (bothShare D hn hr d u k t) := by
  by_cases paid : ∃ g : Graph.Copy B, ∃ e, u = .delta (.inl g) ∧ k = 0 ∧ t = e+1 ∧
      e < Grid.offset g.val.2
  · obtain ⟨g,e,rfl,rfl,rfl,h⟩ := paid
    rw [Sheet.private_gamma R hn hr e g h,active_bothG L hn hl D R hr g e h,
      bothShare,ite_eq_left h]
    refine ⟨fun a i ha => D.private_zero L R hn hl hr i e g a ha,?_,?_⟩
    · intro i
      rw [incidents]
      exact (D.private_sum L R hn hl hr d e g i).symm
    · exact D.private_le L R hn hl hr d e g
  · have zero : bothShare D hn hr d u k t = fun _ => 0 := by
      unfold bothShare
      split
      · rename_i g e
        exact ite_eq_right fun h => paid ⟨g,e,rfl,rfl,rfl,h⟩
      · rfl
    rw [zero,inactive_bothG L hn hl D R hr u k t paid]
    exact ⟨fun _ _ _ => rfl,fun _ => by simp,fun _ => Nat.zero_le _⟩

end CodeCompletion.GraphCode.Attached
