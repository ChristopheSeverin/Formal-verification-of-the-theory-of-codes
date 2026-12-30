module

public import CodeCompletion.GraphProbe
public import CodeCompletion.GraphContinuation

/-! # Allocating inner probe corrections to actual outer copies

The left and reversed-right probes differ only in the cost of the
control. At a positive gap all unpaid choices come from signals.
Their exposed copies receive exactly the missing coefficient.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode

open Reading Grid.Replicate Grid.Replicate.Blocks Finset Continuation
open scoped Classical

variable {I H : Type} {A : Grid.Axis I H} {v : View} {n : ℕ}

def probeShare (A : Grid.Axis I H) (b : Bool) (D : Set (Phase I H)) (d : ℕ)
    (a : Graph.Copy A ⊕ I) :=
  if vertexPhase (.signal (forget a)) ∈ D ∧ d < delay b (A := A) (.signal a) then 1 else 0

theorem probeShare_binary (b : Bool) (D : Set (Phase I H)) (d : ℕ) (a : Graph.Copy A ⊕ I) :
    probeShare A b D d a ≤ 1 := by unfold probeShare; split <;> simp

theorem probeShare_le (b : Bool) (D : Set (Phase I H)) (d : ℕ) (a : Graph.Copy A ⊕ I)
    (later : ℕ) :
    probeShare A b D d a ≤ if d < delay b (A := A) (.signal a) then 1 else later := by
  by_cases e : d < delay b (A := A) (.signal a)
  · rw [ite_eq_left e]; exact probeShare_binary _ _ _ _
  · simp [probeShare,e]

theorem probeShare_short (b : Bool) (D : Set (Phase I H)) (d : ℕ) (a : Graph.Copy A ⊕ I)
    (h : 0 < probeShare A b D d a) : d < 2 := by
  unfold probeShare at h
  split at h
  · rename_i hs
    apply hs.2.trans_le
    rcases a with c|i
    · change (if c.val.2 then 2 else 1) ≤ 2
      split <;> decide
    · change b.toNat ≤ 2
      cases b <;> decide
  · exact (Nat.lt_irrefl _ h).elim

theorem probe_cost (b : Bool) (n : ℕ) (i : I) (a : Graph.Copy A ⊕ I)
    (ha : hits (outerAxis A) i a) :
    innerCost b A n (.a i) (.signal (forget a)) = delay b (A := A) (.signal a) := by
  rcases a with c|j
  · change Grid.offset (A.variant i c.val.1) = Grid.offset c.val.2
    rw [((mem_outerAxis A i c).mp ha).2]
  · rfl

variable (R : Represents A v) (b : Bool) (hn : 2 ≤ n) (hr : RigidFirst A)
  {D : Set (Phase I H)} (hD : Phase.Probe (Graph.inc A) D)

local notation "sel" => Delays.probe (inner_delays hn hr) hD
local notation "num" => R.numbering (zone b)

include hD in
theorem probe_target (x : Node I H) :
    reaches A x ((sel).target x) ∧ vertexPhase ((sel).target x) ∈ D := by
  obtain ⟨⟨j,hj⟩,hd⟩ := (sel).hit x
  exact ⟨((inner_q_iff hn hr _ _ _).mp hj).1,hd⟩

theorem probeShare_iff (d : ℕ) (i : I) (a : Graph.Copy A ⊕ I)
    (ha : hits (outerAxis A) i a) :
    0 < probeShare A b D d a ↔
      (sel).target (.a i) = .signal (forget a) ∧
        (num).arc (.a i) .origin d ∈ (sel).Q (num) := by
  have ef := R.inner_probe_loss b hn hr hD (.a i) d
  dsimp only at ef
  rw [ef]
  have target := probe_target hn hr hD (.a i)
  unfold probeShare
  constructor
  · intro hp
    split at hp
    · rename_i hs
      have reach : reaches A (.a i) (.signal (forget a)) :=
        .inr (.inr ⟨_,(hits_iff i _).mpr ⟨a,ha,rfl⟩,rfl⟩)
      have e := (reach_selected hD (.a i)).unique target ⟨reach,hs.1⟩
      exact ⟨e,by rw [e,probe_cost b n i a ha]; exact hs.2⟩
    · exact (Nat.lt_irrefl _ hp).elim
  · rintro ⟨he,hd⟩
    rw [he] at target hd
    rw [probe_cost b n i a ha] at hd
    rw [ite_eq_left ⟨target.2,hd⟩]
    exact Nat.one_pos


theorem probeShare_sum [Fintype (Graph.Copy A ⊕ I)] (d : ℕ) (i : I) :
    (∑ a ∈ univ.filter (hits (outerAxis A) i), probeShare A b D d a) =
      Lift.poly ((sel).Q (num)) ((num).arc (.a i) .origin d) := by
  unfold Lift.poly
  split
  · rename_i h
    obtain ⟨a,ha,he⟩ : ∃ a : Graph.Copy A ⊕ I, hits (outerAxis A) i a ∧
        (sel).target (.a i) = .signal (forget a) := by
      have h' := (R.inner_probe_loss b hn hr hD _ _).mp h
      rcases (probe_target hn hr hD (.a i)).1 with eq|eq|⟨t,ht,eq⟩
      · rw [eq] at h'; exact (Nat.not_lt_zero _ h').elim
      · rw [eq] at h'; exact (Nat.not_lt_zero _ h').elim
      · obtain ⟨a,ha,rfl⟩ := (hits_iff i t).mp ht
        exact ⟨a,ha,eq⟩
    rw [sum_eq_single_of_mem a (mem_filter.mpr ⟨mem_univ _,ha⟩)]
    · exact Nat.le_antisymm (probeShare_binary _ _ _ _)
        ((probeShare_iff R b hn hr hD d i a ha).mpr ⟨he,h⟩)
    · intro c hc ne
      apply Nat.eq_zero_of_not_pos
      intro hp
      have hc' := (mem_filter.mp hc).2
      have e := ((probeShare_iff R b hn hr hD d i c hc').mp hp).1
      exact ne (hits_inj i hc' ha (Lift.Cycle.Vertex.signal.inj (e.symm.trans he)))
  · rename_i h
    apply sum_eq_zero
    intro a ha
    apply Nat.eq_zero_of_not_pos
    exact fun hp => h ((probeShare_iff R b hn hr hD d i a (mem_filter.mp ha).2).mp hp).2

theorem probe_zero (d : ℕ) (x : Node I H)
    (hx : x = .origin ∨ ∃ i, x = .z i ∨ x = .c i) :
    Lift.poly ((sel).Q (num)) ((num).arc x .origin d) = 0 := by
  unfold Lift.poly
  apply ite_eq_right
  have ef := R.inner_probe_loss b hn hr hD x d
  dsimp only at ef
  rw [ef]
  have target := (probe_target hn hr hD x).1
  rcases hx with rfl|⟨i,rfl|rfl⟩
  · exact Nat.not_lt_zero d
  · rcases target with e|e|e <;> rw [e] <;> exact Nat.not_lt_zero d
  · rcases target with e|e <;> rw [e] <;> exact Nat.not_lt_zero d

end CodeCompletion.GraphCode
