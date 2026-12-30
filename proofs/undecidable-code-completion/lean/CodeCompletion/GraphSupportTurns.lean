module

public import CodeCompletion.GraphSupport
public import CodeCompletion.GraphGenerators
public import CodeCompletion.GraphCycleContacts

/-! # The prescribed rigid turns and entries lie in the positive support

The edge map can take values in the typed alphabet, in the numbered
alphabet, or in a larger graph. The assumptions concern only the two
pure cycles and the entry edges on one side, in local orientation.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode

open Reading Reading.Phase Grid.Replicate Grid.Replicate.Blocks Lift.Cycle ThreeWordCodes

variable {I H : Type} {A : Grid.Axis I H} {v : View} {d : Bool} {n : ℕ}
  {E : Type*} {f : Tags A → E} {R : E → E → Prop} {P Q : Set (Word E)}

def entryTag (A : Grid.Axis I H) (k : Kind) (i : I) : Tags A := .inr (.inr (.inl (k,i)))

theorem outer_entry {k : Kind} {i : I} {r : Phase I (Graph.Copy A)}
    (onRow : On (Graph.exposed A) k i r) :
    Numbering.right (outerOrders A) (vertexPhase.symm (Graph.start k i))
      (vertexPhase.symm r) 0 := by
  rw [outer_q_iff,reaches_entry,Equiv.apply_symm_apply,outer_relation]
  exact ⟨onRow,rfl⟩

namespace Represents

theorem map_corePath (h : Represents A v) (d : Bool) (f : Tags A → E)
    (u r : Phase I H) (j : ℕ) :
    (h.corePath d u r j).map f =
      ((h.numbering (zone d)).arc (vertexPhase.symm u) (vertexPhase.symm r) j).map
        (fun a => f (.inl (vertexPhase a))) := by
  rw [corePath,walk,List.map_map,List.map_map]
  rfl

theorem map_rimPath (h : Represents A v) (f : Tags A → E)
    (u r : Phase I (Graph.Copy A)) (j : ℕ) :
    (h.rimPath u r j).map f =
      ((h.outer.numbering .outer).arc (vertexPhase.symm u) (vertexPhase.symm r) j).map
        (fun a => f (.inr (.inl (vertexPhase a)))) := by
  rw [rimPath,walk,List.map_map,List.map_map]
  rfl

end Represents

/-- Agreement on each wheel, together with the local source condition
at entries. No path in either factor begins with an entry letter. -/
structure SideAgreement (d : Bool) (h : Represents A v) (hn : 2 ≤ n) (hr : RigidFirst A)
    (f : Tags A → E) (R : E → E → Prop) (P Q : Set (Word E)) : Prop where
  core : CycleAgreement (h.numbering (zone d)) (innerOrders A hn hr)
    (fun a => f (.inl (vertexPhase a))) R P Q
  rim : CycleAgreement (h.outer.numbering .outer) (outerOrders A)
    (fun a => f (.inr (.inl (vertexPhase a)))) R P Q
  start : ∀ k i, R (f (entryTag A k i)) (f (.inr (.inl (Graph.start k i))))
  omitP : ∀ k i w, f (entryTag A k i) :: w ∉ P
  omitQ : ∀ k i w, f (entryTag A k i) :: w ∉ Q

namespace SideAgreement
variable {h : Represents A v} {hn : 2 ≤ n} {hr : RigidFirst A}
  (C : SideAgreement d h hn hr f R P Q)

include C

theorem outer (r : Phase I (Graph.Copy A)) :
    (h.rimPath r r 1).map f ∈ Lift.positivePaths R P Q := by
  rw [h.map_rimPath]
  exact C.rim.rigid_turn (outer_one (A := A) _)

theorem inner (r : Phase I H) (rigid : Rigid r) :
    (h.corePath d r r 1).map f ∈ Lift.positivePaths R P Q := by
  rw [h.map_corePath]
  exact C.core.rigid_turn (inner_rigid hn hr _ (by rw [Equiv.apply_symm_apply]; exact rigid))

theorem signal (g : H) (rigid : A.rigid g) :
    (h.corePath d (.signal g) (.signal g) 1).map f ∈ Lift.positivePaths R P Q := by
  rw [h.map_corePath]
  exact C.core.rigid_turn (inner_rigid_signal hn hr _ rigid)

theorem enter (k : Kind) (i : I) (r : Phase I (Graph.Copy A))
    (onRow : On (Graph.exposed A) k i r) :
    (entryTag A k i :: h.rimPath (Graph.start k i) r 0).map f ∈ Lift.positivePaths R P Q := by
  rw [List.map_cons,h.map_rimPath]
  refine C.rim.entry (C.omitP k i) (C.omitQ k i) ?_ (outer_entry onRow)
  rw [Equiv.apply_symm_apply]
  exact C.start k i

/-- Only probes and transfers remain to be checked on a side once
agreement on its cycles and the entry conditions are available. -/
theorem local_support
    (ip : ∀ D r, Probe (Graph.inc A) D → r ∈ D →
      (h.corePath d r .origin 0 ++ [(.inr (.inr (.inr (.inl D))) : Tags A)]).map f ∈
        Lift.positivePaths R P Q)
    (op : ∀ D r, Probe (Graph.exposed A) D → r ∈ D →
      (h.rimPath r .origin 0 ++ [(.inr (.inr (.inr (.inr (.inl D)))) : Tags A)]).map f ∈
        Lift.positivePaths R P Q)
    (t : ∀ r, (h.transferPath d r).map f ∈ Lift.positivePaths R P Q) :
    LocalSupport d h {w | w.map f ∈ Lift.positivePaths R P Q} :=
  ⟨C.outer,C.inner,C.signal,C.enter,ip,op,t⟩

end SideAgreement

theorem reverse_side {h : Represents A v}
    (loc : LocalSupport d h {w | w.map f ∈
      Lift.positivePaths (Lift.revRel R) (Lift.mirror Q) (Lift.mirror P)}) :
    LocalSupport d h {w | (w.map f).reverse ∈ Lift.positivePaths R P Q} := by
  have eq : {w : List (Tags A) | w.map f ∈
      Lift.positivePaths (Lift.revRel R) (Lift.mirror Q) (Lift.mirror P)} =
      {w : List (Tags A) | (w.map f).reverse ∈ Lift.positivePaths R P Q} :=
    Set.ext (fun w => positive_reverse _)
  rw [← eq]
  exact loc

end CodeCompletion.GraphCode
