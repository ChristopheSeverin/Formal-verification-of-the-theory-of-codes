module

public import CodeCompletion.GraphSheetDefectsGap

/-! # Central Q defects on actual terminal arcs -/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Sheet

open Lift Lift.Cycle.Numbering ThreeWordCodes

variable {I J H G : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {n : ℕ}
    {v w : View}

theorem shorten {S : Type} {l : Cycle.Layout I S} (T : Cycle.Numbering l)
    (x : Cycle.Vertex I S) (hx : x ≠ .origin) :
    T.arc x .origin 0 = x :: T.arc (T.next x) .origin 0 := by
  have p := T.run_arc x .origin 0
  cases e : T.arc x .origin 0 with
  | nil => exact False.elim (hx (arc_nil e).1)
  | cons a t =>
    rw [e] at p
    cases p with
    | cons h =>
      obtain ⟨k,rfl⟩ := h.as_arc
      have hk : k ≤ 0 := T.delay_le (u := T.next x) (v := .origin) (w := x) (z := .origin)
        (by rw [e]; simp)
      rw [Nat.eq_zero_of_le_zero hk]

variable [Nonempty I] [Nonempty J] (D : Sheet A B n)
    (L : Represents A v) (R : Represents B w)
    (hn : 2 ≤ n) (hl : RigidFirst A) (hr : RigidFirst B)

local notation "lo" => innerOrders A hn hl
local notation "ro" => innerOrders B hn hr
local notation "LB" => L.numbering (zone true)
local notation "RB" => R.numbering (zone false)
local notation "linkD" => D.link L R hn hl hr

variable [Fintype (Node J G)] [Fintype (Node I H)]

theorem positive_correctQ [Fintype (Column (innerOrders B hn hr))] (x : Node I H) (u : Node J G) (k d : ℕ)
    (h : 0 < (linkD).correctQ ((LB).arc x .origin k) ((RB).arc u .origin d).reverse) :
    AcrossQ x.phase u.phase ∨
      ∃ y, (LB).arc x .origin k = x :: y ∧
        0 < (linkD).correctQ y ((RB).arc u .origin d).reverse := by
  obtain ⟨⟨a,e⟩,s,hq,hx,hy⟩ := ((linkD).correctQ_iff _ _).mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((LB).terminal_inj (a₁ := (a,e)) (a₂ := (x,k)) hx)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((RB).terminal_inj (a₁ := (s.site,s.idx))
    (a₂ := (u,d)) (List.reverse_injective hy))
  rcases D.correction_cases L R hn hl hr _ _ s hq with classif | ⟨rfl,hne,hq'⟩
  · exact .inl classif
  · exact .inr ⟨_,shorten (LB) _ hne,((linkD).correctQ_iff _ _).mpr
      ⟨((LB).next _,0),s,hq',rfl,rfl⟩⟩

end CodeCompletion.GraphCode.Sheet
