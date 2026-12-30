module

public import CodeCompletion.GraphSheetAllocation

/-! # The allocation on literal suffixes of the central connector

The reversal on the right is explicit. A right suffix that is not a
column has zero demand. On columns the early supply is computed from
the right inner cycle itself.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Sheet

open Lift Lift.Cycle.Numbering Lift.Central Finset ThreeWordCodes
open scoped Classical

variable {I J H G : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {n : ℕ}
    {v w : View} (D : Sheet A B n) (L : Represents A v) (R : Represents B w)
    (hn : 2 ≤ n) (hl : RigidFirst A) (hr : RigidFirst B)

local notation "ro" => innerOrders B hn hr
local notation "LB" => L.numbering (zone true)
local notation "RB" => R.numbering (zone false)
local notation "linkD" => D.link L R hn hl hr

theorem gamma_column (s : Column ro) :
    (RB).P ro ((RB).arc s.site .origin s.idx) = Slice.gamma (classOf (mark s.site)) := by
  have E := (RB).language_pos (u := s.site) (v := .origin) (d := s.idx) (left_unit ro)
  by_cases h : Cycle.Numbering.left ro s.site .origin s.idx
  · have eq : (RB).P ro ((RB).arc s.site .origin s.idx) = 1 := by
      have hp := E.mpr h
      simp only [P,poly] at hp ⊢
      split at hp <;> simp_all
    rw [eq]
    obtain ⟨y,e,hy,he⟩ := s
    rcases y with _|j|j|j|j|j|(g|j)|(g|j) <;> simp [base] at hy
    all_goals simp [Cycle.Numbering.left,Cycle.Orders.keep,Cycle.Orders.missing,mark,classOf,Slice.gamma] at h ⊢
  · have zero := Nat.eq_zero_of_not_pos (mt E.mp h)
    rw [P,zero]
    obtain ⟨y,e,hy,he⟩ := s
    rcases y with _|j|j|j|j|j|(g|j)|(g|j) <;> simp [base] at hy
    all_goals simp [Cycle.Numbering.left,Cycle.Orders.keep,Cycle.Orders.missing,Cycle.Orders.block,
      he,mark,classOf,Slice.gamma] at h ⊢

variable [Fintype (Column (innerOrders B hn hr))]

theorem weighted_column (f : Column ro → ℕ) (s : Column ro) :
    (RB).weighted Column.site Column.idx f ((RB).arc s.site .origin s.idx) = f s := by
  unfold weighted
  rw [sum_eq_single_of_mem s (mem_univ _)]
  · simp [poly]
  · intro t _ ne
    have neq : (RB).arc s.site .origin s.idx ≠ (RB).arc t.site .origin t.idx := by
      intro eq
      exact ne ((Column.eq_iff.mpr (Prod.mk.inj ((RB).terminal_inj
        (a₁ := (s.site,s.idx)) (a₂ := (t.site,t.idx)) eq))).symm)
    simp [poly,neq]

variable [Nonempty J]

def tailShare (d : ℕ) (y : Word (Node J G)) (a : Reading.Graph.Copy A ⊕ I) :=
  (RB).weighted Column.site Column.idx (fun s => D.share hn hr d s a) y.reverse

theorem tailShare_column (d : ℕ) (s : Column ro) (a : Reading.Graph.Copy A ⊕ I) :
    D.tailShare R hn hr d ((RB).arc s.site .origin s.idx).reverse a =
      D.share hn hr d s a := by
  rw [tailShare,List.reverse_reverse,weighted_column]

theorem tailShare_pos (d : ℕ) (y : Word (Node J G)) (a : Reading.Graph.Copy A ⊕ I) :
    0 < D.tailShare R hn hr d y a ↔
      ∃ s : Column ro, 0 < D.share hn hr d s a ∧
        ((RB).arc s.site .origin s.idx).reverse = y := by
  rw [tailShare,weighted_iff]
  simp [List.reverse_eq_iff]


theorem tailShare_binary (d : ℕ) (y : Word (Node J G)) (a : Reading.Graph.Copy A ⊕ I) :
    D.tailShare R hn hr d y a ≤ 1 := by
  by_cases h : 0 < D.tailShare R hn hr d y a
  · obtain ⟨s,_,rfl⟩ := (D.tailShare_pos R hn hr d y a).mp h
    rw [D.tailShare_column R hn hr]
    exact D.share_binary hn hr d s a
  · simp [Nat.eq_zero_of_not_pos h]

theorem tailShare_support (d : ℕ) (y : Word (Node J G)) (a : Reading.Graph.Copy A ⊕ I)
    (h : 0 < D.tailShare R hn hr d y a) :
    d < 2 ∧ ∃ s : Column ro, ((RB).arc s.site .origin s.idx).reverse = y ∧
      AcrossQ (Lift.Cycle.Vertex.delta a : Node I (Reading.Graph.Copy A)).phase s.site.phase := by
  obtain ⟨s,hp,eq⟩ := (D.tailShare_pos R hn hr d y a).mp h
  exact ⟨D.share_short hn hr d s a hp,s,eq,D.share_labels hn hr d s a hp⟩

variable [Nonempty I] [Fintype (Node J G)] [Fintype (Node I H)]

theorem correctQ_column (x : Node I H) (d : ℕ) (s : Column ro) :
    (linkD).correctQ ((LB).arc x .origin d) ((RB).arc s.site .origin s.idx).reverse =
      D.correction L R hn hl hr x d s := by
  rw [Link.correctQ,backwards,List.reverse_reverse]
  change (RB).weighted Column.site Column.idx _ _ = _
  rw [weighted_column]
  exact (LB).extend_terminal _ x d


theorem tailShare_sum [Fintype (Reading.Graph.Copy A ⊕ I)] (d : ℕ)
    (y : Word (Node J G)) (i : I) :
    (∑ a ∈ univ.filter (hits (outerAxis A) i), D.tailShare R hn hr d y a) =
      (linkD).correctQ ((LB).arc (.a i) .origin d) y := by
  rw [Link.correctQ,backwards]
  simp only [tailShare,weighted]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [← mul_sum,D.share_sum L R hn hl hr]
  congr 1
  exact ((linkD).L.extend_terminal (fun a => Qx (linkD).leftTable (linkD).rightTable
    (linkD).tx (Lift.Cycle.Numbering.virtual ro) a s) (.a i) d).symm

theorem tailShare_le (d : ℕ) (y : Word (Node J G)) (a : Reading.Graph.Copy A ⊕ I) :
    D.tailShare R hn hr d y a ≤
      if d < Continuation.delay true (A := A) (.signal a) then (RB).P ro y.reverse
      else (linkD).correctQ ((LB).arc (.signal (Continuation.forget a)) .origin
        (d - Continuation.delay true (A := A) (.signal a))) y := by
  by_cases h : 0 < D.tailShare R hn hr d y a
  · obtain ⟨s,_,rfl⟩ := (D.tailShare_pos R hn hr d y a).mp h
    rw [D.tailShare_column R hn hr,List.reverse_reverse,gamma_column,D.correctQ_column L R hn hl hr]
    exact D.share_le L R hn hl hr d s a
  · simp [Nat.eq_zero_of_not_pos h]

omit [Fintype (Column (innerOrders B hn hr))] in
theorem correction_zero (d : ℕ) (s : Column ro) (x : Node I H)
    (hx : x = .origin ∨ ∃ i, x = .z i ∨ x = .c i) :
    D.correction L R hn hl hr x d s = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hp
  rcases hx with rfl|⟨i,rfl|rfl⟩
  · exact D.origin_gap L R hn hl hr d s hp
  all_goals
    have e := D.gap_pos L R hn hl hr _ _ _ hp
    generalize classOf (mark s.site) = tt at e
    cases tt <;> simp [mark,Slice.table] at e

theorem correctQ_zero (d : ℕ) (y : Word (Node J G)) (x : Node I H)
    (hx : x = .origin ∨ ∃ i, x = .z i ∨ x = .c i) :
    (linkD).correctQ ((LB).arc x .origin d) y = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hp
  obtain ⟨_,s,_,_,rfl⟩ := ((linkD).correctQ_iff _ _).mp hp
  change 0 < (linkD).correctQ ((LB).arc x .origin d) ((RB).arc s.site .origin s.idx).reverse at hp
  rw [D.correctQ_column L R hn hl hr,D.correction_zero L R hn hl hr d s x hx] at hp
  exact Nat.lt_irrefl _ hp

end CodeCompletion.GraphCode.Sheet
