module

public import CodeCompletion.LiftMultipleMarkers

/-!
# Substitution for an outer private master

The uncorrected visibility of a signal differs from that of its master
by the incident ordinary rows and the one delayed contact. The local
inverse of W converts this statement into the signed coefficient of
a correction placed at the private master.
-/

@[expose] public noncomputable section
namespace CodeCompletion.Lift.Cycle.Numbering

open ThreeWordCodes ThreeWordCodes.WordSeries Vertex Multiple
open scoped ThreeWordCodes.WordSeries Classical

variable {I S : Type*} {l : Layout I S} (L : Numbering l) (o : Orders I S)

def token (v : Vertex I S) := poly {L.arc v origin 0}

theorem token_arc (u : Vertex I S) (d : ℕ) (v : Vertex I S) :
    L.token v (L.arc u origin d) = if u = v ∧ d = 0 then 1 else 0 := by
  have eq : L.arc u origin d = L.arc v origin 0 ↔ u = v ∧ d = 0 := by
    constructor
    · intro h
      exact Prod.mk.inj (L.terminal_inj (a₁ := (u,d)) (a₂ := (v,0)) h)
    · rintro ⟨rfl,rfl⟩; rfl
  simp [token,poly,eq]

def incident (i : I) (s : S) := allowed o (m i) (signal s)

structure Outer (l : Layout I S) (o : Orders I S) : Prop where
  rigid : ∀ v, o.order v = 1
  early : ∀ i s, incident o i s → charge o l (m i) (signal s) = 0

variable {o}

namespace Outer
variable (h : Outer l o)
include h

theorem token_value (u v : Vertex I S) (d : ℕ) :
    (L.W o ⋆ L.token v) (L.arc u origin d) =
      if allowed o u v ∧ charge o l u v ≤ d then 1 else 0 := by
  rw [token,L.atom_coefficient]
  simp [Visible.criterion,Nat.ModEq,h.rigid,Nat.mod_one]

theorem fixed_value (u v : Vertex I S) (d : ℕ) (hv : base v = v) :
    (L.W o ⋆ L.token v) (L.arc u origin d) = if allowed o u v then 1 else 0 := by
  rw [h.token_value]
  by_cases ha : allowed o u v
  · simp [ha,fixed_zero l o u v hv ha]
  · simp [ha]

theorem signal_value (u : Vertex I S) (s : S) (d : ℕ) :
    (L.W o ⋆ L.token (signal s)) (L.arc u origin d) +
      L.token (delta s) (L.arc u origin d) =
      if allowed o u (signal s) then 1 else 0 := by
  rw [h.token_value,token_arc]
  have zero (i : I) (a : allowed o (m i) (signal s)) := h.early i s a
  cases u with
  | m i =>
    by_cases ha : allowed o (m i) (signal s)
    · simp [ha,zero i ha]
    · simp [ha]
  | a i =>
    have e : allowed o (a i) (signal s) ↔ allowed o (m i) (signal s) := allowed_base o _ _
    by_cases ha : allowed o (m i) (signal s)
    · simp [e,ha,signal_charge,zero i ha]
    · simp [e,ha]
  | signal t =>
    by_cases e : t = s
    · subst t
      simp [charge_self]
    · simp [allowed,right,choices,e]
  | delta t =>
    by_cases e : t = s
    · subst t
      have per : o.period s = 1 := h.rigid (signal s)
      cases d <;> simp [return_charge,per,allowed,right,choices]
    · simp [allowed,right,choices,e]
  | _ => simp [allowed,right,choices]

variable [Fintype I]

omit h in
def rowMarkers (v : I → Vertex I S) (s : S) : Series (Vertex I S) :=
  L.weighted v (fun _ => 0) (fun i => if incident o i s then 1 else 0)

theorem row_value (u : Vertex I S) (d : ℕ) (v : I → Vertex I S)
    (hv : ∀ i, base (v i) = v i) (s : S) :
    (L.W o ⋆ rowMarkers (o := o) L v s) (L.arc u origin d) =
      ∑ i, (if allowed o u (v i) then 1 else 0) * (if incident o i s then 1 else 0) := by
  unfold rowMarkers weighted
  rw [finite_conv _ (fun i => poly {L.arc (v i) origin 0})]
  exact Finset.sum_congr rfl fun i _ => congrArg (· * _) (h.fixed_value L u (v i) d (hv i))

theorem exchange (u : Vertex I S) (d : ℕ) (s : S) :
    let x := L.arc u origin d
    (L.W o ⋆ (L.token (signal s) + rowMarkers (o := o) L b s)) x + L.token (delta s) x =
    (L.W o ⋆ (L.token (delta s) + rowMarkers (o := o) L m s)) x := by
  dsimp only
  rw [conv_add,conv_add,Pi.add_apply,Pi.add_apply,Nat.add_right_comm,
    h.signal_value,h.fixed_value L u (delta s) d rfl,
    h.row_value L u d b (fun _ => rfl),h.row_value L u d m (fun _ => rfl)]
  cases u <;> simp [allowed,incident,right,choices]


  all_goals
    rename_i i
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp
    · intro t _ ht
      simp [ht.symm]

/-- An added private master in Q has exactly this signed effect on every
terminal outer word. No assumption on the form of its preceding cuts is
needed. -/
theorem gain (u : Vertex I S) (d : ℕ) (s : S) :
    let x := L.arc u origin d
    signed (L.P o) (L.token (delta s)) x =
      (L.token (signal s) x : ℤ) - L.token (delta s) x -
        ∑ i, ((L.token (m i) x : ℤ) - L.token (b i) x) *
          (if incident o i s then 1 else 0 : ℕ) := by
  let f := L.token (signal s) + rowMarkers (o := o) L b s
  let g := L.token (delta s) + rowMarkers (o := o) L m s
  have eq (x) (hx : x <:+ L.arc u origin d) :
      (L.W o ⋆ f) x + L.token (delta s) x = 0 + (L.W o ⋆ g) x := by
    obtain ⟨v,k,rfl⟩ := L.suffix_terminal u d hx
    rw [zero_add]
    exact h.exchange L v k s
  have inv := Connector.eliminate (L.W_nil o) (L.factor o u d) eq
  have cast := congrArg (Nat.cast : ℕ → ℤ) inv
  simp only [f,g,Pi.add_apply,Nat.mul_zero,zero_add,Int.natCast_add] at cast
  dsimp only [signed]
  simp only [sub_mul,Finset.sum_sub_distrib]
  simp only [rowMarkers,weighted,Nat.cast_sum,Int.natCast_mul] at cast
  unfold token at *
  omega

end Outer
end CodeCompletion.Lift.Cycle.Numbering
