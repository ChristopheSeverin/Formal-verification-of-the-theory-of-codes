module

public import CodeCompletion.GraphSupportAssembly

/-! # Exact descriptions of the two transfer corrections

A natural column contributes strict prefixes of its continuation.
At the twin endpoint b the difference of the nested prefix sets leaves
just the path to a. The right correction is a missing outer contact.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Continuation

open Reading Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes
open Lift.Cycle.Numbering (Column virtual base strict)
open scoped Classical

variable {I H : Type} {A : Grid.Axis I H} {v : View} {n : ℕ}
    (R : Represents A v) (d : Bool)

private theorem pos_bit (p : Prop) [Decidable p] :
    0 < (if p then (1 : ℕ) else 0) ↔ p := by split <;> simp_all

private theorem difference {E : Type} {x z : Word E}
    (sub : x <+: z) (len : z.length = x.length + 1) (y : Word E) :
    0 < strict z y - strict x y ↔ y = x := by
  constructor
  · intro h
    have pos : 0 < strict z y := h.trans_le (Nat.sub_le ..)
    have hy : y <+: z ∧ y.length < z.length := by simpa only [strict,pos_bit] using pos
    have le : y.length ≤ x.length := by omega
    have pref : y <+: x := by
      apply List.prefix_iff_eq_take.mpr
      conv => rhs; rw [List.prefix_iff_eq_take.mp sub,List.take_take,min_eq_left le]
      exact List.prefix_iff_eq_take.mp hy.1
    apply pref.eq_of_length_le
    by_contra ht
    simp [strict,hy,pref,Nat.lt_of_not_ge ht] at h
  · rintro rfl
    simp [strict,sub,len]

theorem q_increment (i : I) :
    (q R d (.b i)).length = (q R d (.m i)).length + 1 := by
  change ((R.numbering (zone d)).arc .origin (.z i) 0).length =
    ((R.numbering (zone d)).arc .origin (.a i) 0).length + 1
  simp [Lift.Cycle.Numbering.length_arc,Lift.Cycle.Numbering.dist,Lift.Cycle.Layout.cross,
    R.route_zero,(R.route (zone d)).az]

/-- The suffix after the transfer in a left correction. -/
def retained (u : Node I (Graph.Copy A)) (y : Word (Node I H)) : Prop :=
  base u = u ∧ match u with
    | .b i => y = q R d (.m i)
    | _ => y <+: q R d u ∧ y.length < (q R d u).length

theorem retained_expand (t : Column (outerOrders A)) (y : Word (Node I H)) :
    0 < (virtual (outerOrders A)).expand (fun s => strict (q R d s.site) y) t ↔
      retained R d t.site y := by
  obtain ⟨u,k,hf,hk⟩ := t
  cases u with
  | b i =>
    have sub := ((R.numbering (zone d)).run_arc .origin (endpoint (.m i)) (delay d (.m i)))
      |>.prefix_of_length
        ((R.numbering (zone d)).run_arc .origin (endpoint (.b i)) (delay d (.b i)))
        (q_nested R d i)
    exact (difference sub (q_increment R d i) y).trans
      ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
  | _ =>
    simp [Lift.Central.Virtual.expand,virtual,Column.parent,retained,strict,hf,pos_bit]

variable [Fintype (Node I (Graph.Copy A))] (hn : 2 ≤ n) (hr : RigidFirst A)

/-- Right correction at a specified outer delay. -/
theorem right_iff (u : Node I (Graph.Copy A)) (k : ℕ) (y : Word (Node I H)) :
    0 < (table R d hn hr).correctQ ((R.outer.numbering .outer).arc u .origin k) y ↔
      k = 0 ∧ ∃ w, late u = some w ∧ after R d w = y := by
  rw [table_loss,loss_coefficient,pos_bit]

variable [Fintype (Column (outerOrders A))]

theorem left_iff (u : Node I (Graph.Copy A)) (k : ℕ) (y : Word (Node I H)) :
    0 < (table R d hn hr).correctP ((R.outer.numbering .outer).arc u .origin k) y ↔
      k = 0 ∧ retained R d u y := by
  rw [Lift.Cycle.Numbering.Continuation.correctP_iff]
  constructor
  · rintro ⟨t,positive,e⟩
    have eq := (R.outer.numbering .outer).terminal_inj (a₁ := (t.site,t.idx)) (a₂ := (u,k)) e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have hk := t.lt
    rw [outer_one] at hk
    exact ⟨by omega,(retained_expand R d t y).mp positive⟩
  · rintro ⟨rfl,h⟩
    let t : Column (outerOrders A) := ⟨u,0,h.1,by rw [outer_one]; decide⟩
    exact ⟨t,(retained_expand R d t y).mpr h,rfl⟩

end CodeCompletion.GraphCode.Continuation
