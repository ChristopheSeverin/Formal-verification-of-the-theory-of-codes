module

public import CodeCompletion.GraphSheetHits
public import CodeCompletion.LiftConcreteDefectsGraph

/-! # Central P defects on actual terminal arcs

A positive correction requires a marker that is present in the stable
right row and missing at its actual delay. The right price of that
marker is therefore positive. The contact table restricts its paired
left marker to the indicated endpoint types.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Sheet

open Lift Lift.Cycle.Numbering Lift.Central Finset
open scoped Classical

variable {I J H G : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {n : ℕ}
    {v w : View}

private theorem lost_contact {U S M N : Type} (r : Visibility U S N) (tx : M → N → ℕ)
    [Fintype N] (m : M) (u : U) (h : 0 < Px r tx m u) :
    ∃ j, 0 < tx m j ∧ r.actual u j < r.stable (r.cls u) j := by
  by_contra! no
  apply h.ne'
  apply Nat.sub_eq_zero_of_le
  apply sum_le_sum
  intro j _
  by_cases hp : 0 < tx m j
  · exact Nat.mul_le_mul_left _ (no j hp)
  · simp [Nat.eq_zero_of_not_pos hp]

theorem loss_across {x : Node I H} {u y : Node J G}
    (S : Slice (Option H) (Option G)) (h : reaches B u y)
    (late : 0 < innerCost false B n u y) (entry : 0 < S.entry (mark x) (mark y)) :
    AcrossP x.phase u.phase := by
  have sig (a : G) (h : 0 < S.entry (mark x) (.signal (some a))) : x.phase = .h := by
    rcases x with _|i|i|i|i|i|(a|i)|(a|i) <;> first | rfl | exact False.elim (Nat.lt_irrefl _ h)
  cases u with
  | origin | c _ | signal _ | z _ => exact False.elim (Nat.lt_irrefl _ late)
  | m i =>
    rcases h with rfl|rfl|⟨(a|j),_,rfl⟩
    · exact False.elim (Nat.lt_irrefl _ late)
    · apply AcrossP.toM
      rcases x with _|i|i|i|i|i|(a|i)|(a|i) <;>
        first | exact False.elim (Nat.lt_irrefl _ entry) | simp [Cycle.Vertex.phase]
    · rw [sig a entry]
      exact AcrossP.signal (by simp [Cycle.Vertex.phase])
    · exact False.elim (Nat.lt_irrefl _ late)
  | a i =>
    rcases h with rfl|rfl|⟨(a|j),_,rfl⟩
    · exact False.elim (Nat.lt_irrefl _ late)
    · exact False.elim (Nat.lt_irrefl _ late)
    · rw [sig a entry]
      exact AcrossP.signal (by simp [Cycle.Vertex.phase])
    · exact False.elim (Nat.lt_irrefl _ late)
  | b i =>
    rcases h with rfl|rfl|rfl
    · exact False.elim (Nat.lt_irrefl _ late)
    · exact False.elim (Nat.lt_irrefl _ late)
    · apply AcrossP.toB
      rcases x with _|i|i|i|i|i|(a|i)|(a|i) <;>
        first | exact False.elim (Nat.lt_irrefl _ entry) | simp [Cycle.Vertex.phase]
  | delta t =>
    rcases h with rfl|rfl
    · cases t <;> exact False.elim (Nat.lt_irrefl _ late)
    rcases t with a|i
    · rw [sig a entry]
      exact AcrossP.signal (by simp [Cycle.Vertex.phase])
    · rcases x with _|i|i|i|i|i|(a|i)|(a|i) <;>
        first | exact False.elim (Nat.lt_irrefl _ entry) | exact AcrossP.control

variable [Nonempty I] [Nonempty J] (D : Sheet A B n)
    (L : Represents A v) (R : Represents B w)
    (hn : 2 ≤ n) (hl : RigidFirst A) (hr : RigidFirst B)

local notation "lo" => innerOrders A hn hl
local notation "ro" => innerOrders B hn hr
local notation "LB" => L.numbering (zone true)
local notation "RB" => R.numbering (zone false)
local notation "linkD" => D.link L R hn hl hr

variable [Fintype (Node J G)]

theorem positive_Px (i : LateIndex lo) (u : Node J G) (d : ℕ)
    (h : 0 < Px (linkD).rightTable (linkD).tx i (u,d)) :
    AcrossP i.1.1.phase u.phase := by
  obtain ⟨j,hj,hlt⟩ := lost_contact _ _ _ _ h
  change 0 < D.matrix hn hl hr i j at hj
  change ((RB).naturalColumns ro).actual (u,d) j <
    ((RB).naturalColumns ro).stable (classify ro (u,d)) j at hlt
  rw [natural_actual] at hlt
  have ha : reaches B u j.1 := by
    by_contra no
    simp [natural_stable,Represents.inner_allowed hn hr,no] at hlt
  rw [R.inner_charge false hn hr ha] at hlt
  have hpos : 0 < innerCost false B n u j.1 := by
    by_contra hn
    simp [early,Nat.eq_zero_of_not_pos hn] at hlt
  unfold matrix at hj
  split at hj
  · exact loss_across _ ha hpos hj
  · contradiction

variable [Fintype (Node I H)]

theorem positive_correctP (x : Node I H) (u : Node J G) (k d : ℕ)
    (h : 0 < (linkD).correctP ((LB).arc x .origin k) ((RB).arc u .origin d).reverse) :
    AcrossP x.phase u.phase := by
  obtain ⟨i,⟨y,e⟩,hp,hx,hy⟩ := ((linkD).correctP_iff _ _).mp h
  have he : i.1.1 = x := congrArg Prod.fst ((LB).terminal_inj
    (a₁ := (i.1.1,(linkD).leftDelay i)) (a₂ := (x,k)) hx)
  have he' : y = u := congrArg Prod.fst ((RB).terminal_inj
    (a₁ := (y,e)) (a₂ := (u,d)) (List.reverse_injective hy))
  subst x u
  exact D.positive_Px L R hn hl hr i y e hp

end CodeCompletion.GraphCode.Sheet
