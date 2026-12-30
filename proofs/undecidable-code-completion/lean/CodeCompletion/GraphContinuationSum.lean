module

public import CodeCompletion.GraphContinuation

/-! # Exact coefficients of the single transfer row

The identity is evaluated only on walks from the inner origin. This
composability condition permits reading the right factor as a Q arc
starting at the endpoint of the initial segment.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Continuation

open Reading Grid.Replicate Grid.Replicate.Blocks
open Lift ThreeWordCodes ThreeWordCodes.WordSeries Finset
open scoped ThreeWordCodes.WordSeries Classical

variable {I H : Type} {A : Grid.Axis I H} {v : View} {n : ℕ}

private theorem left_atom {E : Type} (x y : Word E) (F : Series E) :
    (poly {x} ⋆ F) (x ++ y) = F y := by
  induction x with
  | nil =>
    have e : poly ({[]} : Set (Word E)) = epsilon := by
      funext w
      cases w <;> simp [poly,epsilon]
    simp [e]
  | cons a x ih =>
    have e : shift a (poly {a :: x}) = poly {x} := by
      funext w
      simp [poly,shift]
    rw [List.cons_append,conv_cons,e,ih]
    simp [poly]

variable (R : Represents A v) (d : Bool)
variable [Fintype (Node I (Graph.Copy A))]

def stable (u : Node I (Graph.Copy A)) : Series (Node I H) :=
  fun y => ∑ w ∈ univ.filter (reaches (outerAxis A) u), poly {after R d w} y

def actual (u : Node I (Graph.Copy A)) (k : ℕ) : Series (Node I H) :=
  fun y => ∑ w ∈ univ.filter (fun w => reaches (outerAxis A) u w ∧ outerCost u w ≤ k),
    poly {after R d w} y

theorem actual_eq (u : Node I (Graph.Copy A)) (k : ℕ) (y : Word (Node I H)) :
    actual R d u k y =
      ∑ w, (R.outer.numbering .outer).markerWeight (outerOrders A) u w k 0 *
        poly {after R d w} y := by
  simp only [actual,sum_filter,R.outer_visible,ite_mul,one_mul,zero_mul]

theorem stable_coefficient (u : Node I (Graph.Copy A)) (y : Word (Node I H)) :
    stable R d u y =
      if ∃ w, reaches (outerAxis A) u w ∧ after R d w = y then 1 else 0 := by
  unfold stable
  split
  next h =>
    obtain ⟨w,hw,rfl⟩ := h
    rw [sum_eq_single_of_mem w (mem_filter.mpr ⟨mem_univ _,hw⟩)]
    · simp [poly]
    · intro t ht hn
      have ne : after R d w ≠ after R d t :=
        fun e => hn (after_inj R d u (mem_filter.mp ht).2 hw e.symm)
      simp [poly,ne]
  next h =>
    apply sum_eq_zero
    intro w hw
    have ne : y ≠ after R d w := fun e => h ⟨w,(mem_filter.mp hw).2,e.symm⟩
    simp [poly,ne]

theorem stable_eq (hn : 2 ≤ n) (hr : RigidFirst A) (u : Node I (Graph.Copy A))
    {y z} (hy : (R.numbering (zone d)).Runs .origin y z) :
    stable R d u y =
      (poly {q R d u} ⋆ poly ((R.numbering (zone d)).language
        (Lift.Cycle.Numbering.right (innerOrders A hn hr)))) y := by
  let B := R.numbering (zone d)
  let o := innerOrders A hn hr
  rw [stable_coefficient]
  split
  next h =>
    obtain ⟨w,hw,rfl⟩ := h
    have right := (inner_q_iff hn hr (endpoint u) (dropCopy w) _).mpr
      ⟨(project_iff _ _).mpr ⟨w,hw,rfl⟩,rfl⟩
    rw [continuation_eq R d hn hr hw right,left_atom]
    have hm : B.arc (endpoint u) (dropCopy w) (qDelay o (kappa A) (endpoint u) (dropCopy w)) ∈
        B.language (Lift.Cycle.Numbering.right o) := ⟨_,_,_,right,rfl⟩
    exact (show poly (B.language (Lift.Cycle.Numbering.right o)) _ = 1 from
      by simp [poly]; exact hm).symm
  next none =>
    symm
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨x,t,hx,hp,ht⟩ := conv_pos.mp pos
    have e : x = q R d u := by
      by_contra hn
      simp [poly,hn] at hp
    subst x
    subst y
    obtain ⟨b,hb,hbt⟩ := hy.split
    have hb' : b = endpoint u :=
      hb.finish (B.run_arc .origin (endpoint u) (delay d u))
    subst b
    obtain ⟨j,rfl⟩ := hbt.as_arc
    have hj := (Lift.Cycle.Numbering.language_pos (Lift.Cycle.Numbering.right_unit o)).mp ht
    obtain ⟨w,hw,rfl⟩ := (project_iff u z).mp ((inner_q_iff hn hr _ _ j).mp hj).1
    exact none ⟨w,hw,continuation_eq R d hn hr hw hj⟩

end CodeCompletion.GraphCode.Continuation
