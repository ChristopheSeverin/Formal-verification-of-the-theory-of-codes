module

public import CodeCompletion.GraphSupportConnector
public import CodeCompletion.GraphSupportTurns
public import CodeCompletion.GraphProbe

/-! # Probe coefficients in the common alphabet

The ambient right factor has a finite initial segment at each probe.
The calculation only consults words made of one pure terminal arc
and that probe edge, including the empty arc at the origin.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode

open Lift Lift.Cycle ThreeWordCodes ThreeWordCodes.WordSeries
open scoped ThreeWordCodes.WordSeries

variable {E I S : Type*} {l : Layout I S} {B : Numbering l} {o : Orders I S}
  {f : Vertex I S → E} {R : E → E → Prop} {P Q : Set (Word E)}

structure ProbeAgreement {I S : Type*} {l : Layout I S} {o : Orders I S}
    (B : Numbering l) (D : Numbering.Selector o)
    (f : Vertex I S → E) (R : E → E → Prop) (P Q : Set (Word E)) (a : E) : Prop where
  adj : ∀ t, B.next t = .origin → R (f t) a
  absent : ∀ u d, (B.arc u .origin d).map f ++ [a] ∉ P
  right : ∀ u d, (B.arc u .origin d).map f ++ [a] ∈ Q ↔ B.arc u .origin d ∈ D.Q B

namespace ProbeAgreement

variable {D : Numbering.Selector o} {a : E} (h : ProbeAgreement B D f R P Q a)
  (cycle : CycleAgreement B o f R P Q)

include h cycle

theorem coefficient (u : Vertex I S) (d : ℕ) :
    let x := B.arc u .origin d
    let w := x.map f ++ [a]
    poly (D.C B) x + (poly P ⋆ poly Q) w = ((poly P ⋆ letters) ⋆ poly Q) w := by
  dsimp only
  refine connector_coefficient (g := id) (y := ([] : Word E)) (a := a)
    (left := B.P o) (right := epsilon) (lossP := 0) (lossQ := poly (D.Q B))
    (fun i hi => cycle.left_poly _ ((B.run_arc u .origin d).chain.prefix hi)) ?_ ?_ ?_ ?_
  · intro j hj
    have e : j = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hj.length_le)
    subst j
    simp [poly,cycle.right_nil,epsilon]
  · intro i hi
    obtain ⟨v,k,rfl⟩ := B.suffix_terminal u d hi
    by_cases mem : B.arc v .origin k ∈ D.Q B
    · simp [poly,mem,(h.right v k).mpr mem]
    · simp [poly,mem,mt (h.right v k).mp mem]
  · intro j hj
    have e : j = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hj.length_le)
    subst j
    simp [poly,h.absent u d]
  · simpa only [zero_conv,Pi.zero_apply,Nat.add_zero,show epsilon ([] : Word E) = 1 from rfl,
      Nat.mul_one,Nat.add_comm,Nat.zero_add] using D.coefficient B u d

theorem good (u : Vertex I S) (d : ℕ) :
    Good (poly P) (poly Q) ((B.arc u .origin d).map f ++ [a]) :=
  (Nat.le_add_left _ _).trans_eq (h.coefficient cycle u d)

theorem support (u : Vertex I S) (d : ℕ) :
    (B.arc u .origin d).map f ++ [a] ∈ positivePaths R P Q ↔
      u ∈ D.selected ∧ d < o.order u := by
  rw [← D.memC B]
  unfold positivePaths
  simp only [Set.mem_ofPred_eq,cycle.to_connector h.adj,true_and]
  have e := h.coefficient cycle u d
  dsimp only at e
  rw [← e]
  by_cases mem : B.arc u .origin d ∈ D.C B <;> simp [poly,mem]

end ProbeAgreement
section Side

open Reading Grid.Replicate Grid.Replicate.Blocks

variable {J H : Type} {A : Grid.Axis J H} {v : View} {b : Bool} {n : ℕ}
  {h : Represents A v} {hn : 2 ≤ n} {hr : RigidFirst A} {g : Tags A → E}

/-- The two probe tables, interpreted in local orientation. -/
structure ProbeTables (b : Bool) (h : Represents A v) (hn : 2 ≤ n) (hr : RigidFirst A)
    (g : Tags A → E) (R : E → E → Prop) (P Q : Set (Word E)) : Prop where
  inner : ∀ D (hD : Reading.Phase.Probe (Graph.inc A) D),
    ProbeAgreement (h.numbering (zone b)) ((inner_delays hn hr).probe hD)
      (fun a => g (.inl (vertexPhase a))) R P Q (g (.inr (.inr (.inr (.inl D)))))
  outer : ∀ D (hD : Reading.Phase.Probe (Graph.inc (outerAxis A)) D),
    ProbeAgreement (h.outer.numbering .outer) ((outer_delays A).probe hD)
      (fun a => g (.inr (.inl (vertexPhase a)))) R P Q
        (g (.inr (.inr (.inr (.inr (.inl D))))))

/-- Once the transfer paths are known to be positive, the cycle and
probe tables supply the other six families of local prescriptions. -/
theorem SideAgreement.with_probes (C : SideAgreement b h hn hr g R P Q)
    (T : ProbeTables b h hn hr g R P Q)
    (transfer : ∀ r, (h.transferPath b r).map g ∈ positivePaths R P Q) :
    LocalSupport b h {w | w.map g ∈ positivePaths R P Q} := by
  refine C.local_support ?_ ?_ transfer
  · intro D r hD hmem
    rw [List.map_append,List.map_singleton,h.map_corePath]
    refine ((T.inner D hD).support C.core (vertexPhase.symm r) 0).mpr
      ⟨?_,Numbering.order_pos _ _⟩
    change vertexPhase (vertexPhase.symm r) ∈ D
    simpa
  · intro D r hD hmem
    rw [List.map_append,List.map_singleton,h.map_rimPath]
    rw [← outer_relation] at hD
    refine ((T.outer D hD).support C.rim (vertexPhase.symm r) 0).mpr
      ⟨?_,Numbering.order_pos _ _⟩
    change vertexPhase (vertexPhase.symm r) ∈ D
    simpa

end Side
end CodeCompletion.GraphCode
