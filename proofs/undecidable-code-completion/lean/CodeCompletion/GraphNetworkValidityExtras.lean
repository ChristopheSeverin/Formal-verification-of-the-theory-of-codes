module

public import CodeCompletion.GraphNetworkValidityPlaces
public import CodeCompletion.GraphNetworkCorrections
public import CodeCompletion.GraphSheetRightSupport

/-! # Path and label conditions on all spanning corrections

All added words with a probe have the allowed external endpoint.
Central corrections carry the endpoint classes supplied by their
allocation. In the case of two transfers the control row has zero share.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Network

open Reading Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes
open Lift (Labels rk tk LeftClass RightClass)
open Lift.Cycle.Numbering (Column)
open scoped Classical

variable {I H J G : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {v w : View} {n : ℕ}

theorem probeCoeff_valid {T : Set (Phase I H)} {b : Bool} {x : Wing A}
    (h : 0 < probeCoeff A b T x) : Phase.Probe (Graph.inc A) T := by
  by_contra no
  cases x with
  | plain => cases h
  | turn u k d => cases d <;> simp [probeCoeff,no] at h

variable [Nonempty I] [Nonempty J] (D : Sheet A B n)
    (L : Represents A v) (R : Represents B w)
    (hn : 2 ≤ n) (hl : RigidFirst A) (hr : RigidFirst B)

omit [Nonempty I] in
private theorem both_class {u : Node J (Graph.Copy B)} {d j t : ℕ}
    {s : Graph.Copy A ⊕ I} (h : 0 < bothShare D hn hr d u j t s) :
    Lift.AcrossQ (Lift.Cycle.Vertex.delta s : Node I (Graph.Copy A)).phase u.phase := by
  cases s with
  | inl a => exact .high (by simp [Lift.Cycle.Vertex.phase])
  | inr i =>
    unfold bothShare at h
    split at h
    · split at h
      · rw [D.share_control_zero hn hr] at h
        cases h
      · cases h
    · cases h

variable [Fintype (Node J G)] [Fintype (Node I H)]
    [Fintype (Column (innerOrders B hn hr))]

local notation "LB" => L.numbering (zone true)
local notation "RB" => R.numbering (zone false)
local notation "coef" => coeff D L R hn hl hr

theorem extras_paths (p : Bool) {z} (h : z ∈ extras D L R hn hl hr p) :
    z.IsChain (compose L R) := by
  obtain ⟨s,h,rfl⟩ := h
  change 0 < coef p s at h
  apply spell_paths
  cases s with
  | probeL x T =>
    cases p
    · exact probeCoeff_valid (b := true) (x := x) h
    · cases h
  | probeR y T =>
    cases p
    · cases h
    · exact probeCoeff_valid (b := false) (x := y) h
  | both => trivial

theorem extras_classP (s : Form A B) (h : 0 < coef true s) : LeftClass s.src s.dst := by
  cases s with
  | probeL => cases h
  | probeR => exact .probe
  | both x y =>
    cases x with
    | turn u k d => cases d <;> cases y <;> cases h
    | plain u k =>
      cases y with
      | plain => cases h
      | turn t j e =>
        cases e with
        | zero => cases h
        | succ e =>
          change 0 < privateValue t j (fun s => D.rightLoad L hn hl s e ((LB).arc u .origin k)) at h
          obtain ⟨s,rfl,_,hp⟩ := private_pos h
          obtain ⟨_,u',k',_,eq,c⟩ := D.rightLoad_support L hn hl s e _ hp
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj
            ((LB).terminal_inj (a₁ := (u',k')) (a₂ := (u,k)) eq)
          exact .central c

theorem extras_classQ (s : Form A B) (h : 0 < coef false s) : RightClass s.src s.dst := by
  cases s with
  | probeL => exact .probe
  | probeR => cases h
  | both x y =>
    cases x with
    | plain u k =>
      cases y with
      | plain => cases h
      | turn t j e =>
        cases e with
        | zero => cases h
        | succ e =>
          change 0 < privateValue t j
            (fun s => D.rightSupply L R hn hl hr s e ((LB).arc u .origin k)) at h
          obtain ⟨s,rfl,_,hp⟩ := private_pos h
          obtain ⟨_,u',k',_,eq,c⟩ := D.rightSupply_support L R hn hl hr s e _ hp
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj
            ((LB).terminal_inj (a₁ := (u',k')) (a₂ := (u,k)) eq)
          exact .central c
    | turn u k d =>
      cases d with
      | zero => cases y <;> cases h
      | succ d =>
        cases y with
        | plain t j =>
          change 0 < privateValue u k
            (D.tailShare R hn hr d ((RB).arc t .origin j).reverse) at h
          obtain ⟨s,rfl,_,hp⟩ := private_pos h
          obtain ⟨_,a,eq,c⟩ := D.tailShare_support R hn hr d _ s hp
          have et := (RB).terminal_inj (a₁ := (a.site,a.idx)) (a₂ := (t,j))
            (List.reverse_injective eq)
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj et
          exact .central c
        | turn t j e =>
          change 0 < privateValue u k (bothShare D hn hr d t j e) at h
          obtain ⟨s,rfl,_,hp⟩ := private_pos h
          exact .central (both_class D hn hr hp)


theorem extras_labels :
    Labels (extras D L R hn hl hr true) (extras D L R hn hl hr false)
      (rk ∘ Prod.fst ∘ Defects.endpoints L R) (tk ∘ Prod.snd ∘ Defects.endpoints L R) := by
  apply Lift.labels_of_classes (Prod.fst ∘ Defects.endpoints L R)
    (Prod.snd ∘ Defects.endpoints L R)
  · intro x a i mem _ hd
    obtain ⟨s,h,eq⟩ := mem
    have last : (x ++ [a]).getLast? = some a := by simp
    rw [← eq] at hd last
    dsimp only [Function.comp_apply]
    rw [spell_src L R hd,spell_dst L R last]
    exact extras_classP D L R hn hl hr s h
  · intro x a i mem _ last
    obtain ⟨s,h,eq⟩ := mem
    have hd : (a :: x).head? = some a := rfl
    rw [← eq] at hd last
    dsimp only [Function.comp_apply]
    rw [spell_src L R hd,spell_dst L R last]
    exact extras_classQ D L R hn hl hr s h

end CodeCompletion.GraphCode.Network
