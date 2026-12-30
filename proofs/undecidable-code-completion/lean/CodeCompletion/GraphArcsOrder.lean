module

public import CodeCompletion.GraphArcsText
public import CodeCompletion.LiftConcrete

/-! # The effective phase order is a numbered cycle

Recover the five consecutive phases in each row and the private pairs
directly from the finite input table. This construction uses the order
of names in the table for each family. No agreement with a chosen
enumeration of a finite type is required.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode

open Reading Reading.Phase Grid.Replicate Grid.Replicate.Blocks Lift.Cycle

variable {I H : Type} {A : Grid.Axis I H} {v : View}

private theorem subblock {X Y : Type} {xs : List X} {ys : List Y}
    (f : X → List Y) {x : X} (hx : x ∈ xs) (e : xs.flatMap f <:+: ys) :
    f x <:+: ys := by
  apply List.IsInfix.trans _ e
  obtain ⟨l,r,h⟩ := List.mem_iff_append.mp hx
  rw [h,List.flatMap_append,List.flatMap_cons]
  exact List.infix_append' _ _ _

theorem next_index {ps : List Point} {x y : Point} (nd : ps.Nodup)
    (pair : [x,y] <:+: ps) : ps.idxOf y = ps.idxOf x + 1 := by
  obtain ⟨l,r,rfl⟩ := pair
  have xh := nd.idxOf_getElem l.length (by simp)
  have yh := nd.idxOf_getElem (l.length+1) (by simp)
  simp [List.getElem_append_right] at xh yh
  simp [xh,yh]

namespace Represents
variable (h : Represents A v) (s : Zone)

theorem blocks :
    (∀ i : I, (five i).map (point h) <:+: phases s v) ∧
    (∀ i : I, (controls i).map (point h) <:+: phases s v) ∧
    (∀ t : H, (Blocks.signals t).map (point h) <:+: phases s v) := by
  obtain ⟨l,r,_,_,hl,hr,e⟩ := phases_eq h
  rw [e]
  refine ⟨fun i => List.IsInfix.map _ (subblock _ (hl i) ?_),
    fun i => List.IsInfix.map _ (subblock _ (hl i) ?_),
    fun t => List.IsInfix.map _ (subblock _ (hr t) ?_)⟩
  all_goals
    change _ <:+: [origin] ++ _
    apply List.infix_append_of_infix_right
    cases s <;> first
      | exact List.infix_append_right
      | exact List.infix_append _ _ _
      | exact List.infix_append_of_infix_left List.infix_append_left

/-- The order on the concrete list of vertices satisfies the adjacency
conditions of the local cycle factorization. -/
def route : Lift.Cycle.Layout I (H ⊕ I) where
  pos x := (phases s v).idxOf (point h (vertexPhase x))
  inj := by
    intro x y he
    exact vertexPhase.injective (point_inj h
      ((List.idxOf_inj (point_mem h s (vertexPhase x))).mp he))
  ca i := next_index (phases_nodup h s) (x := point h (c i)) (y := point h (a i))
    (List.IsInfix.trans (List.IsInfix.map (point h)
      (show [c i,a i] <:+: five i from ⟨[],[z i,b i,m i],rfl⟩)) ((h.blocks s).1 i))
  az i := next_index (phases_nodup h s) (x := point h (a i)) (y := point h (z i))
    (List.IsInfix.trans (List.IsInfix.map (point h)
      (show [a i,z i] <:+: five i from ⟨[c i],[b i,m i],rfl⟩)) ((h.blocks s).1 i))
  zb i := next_index (phases_nodup h s) (x := point h (z i)) (y := point h (b i))
    (List.IsInfix.trans (List.IsInfix.map (point h)
      (show [z i,b i] <:+: five i from ⟨[c i,a i],[m i],rfl⟩)) ((h.blocks s).1 i))
  bm i := next_index (phases_nodup h s) (x := point h (b i)) (y := point h (m i))
    (List.IsInfix.trans (List.IsInfix.map (point h)
      (show [b i,m i] <:+: five i from ⟨[c i,a i,z i],[],rfl⟩)) ((h.blocks s).1 i))
  sd t := by
    rcases t with t|i
    · exact next_index (phases_nodup h s) (x := point h (signal t)) (y := point h (delta t))
        ((h.blocks s).2.2 t)
    · exact next_index (phases_nodup h s) (x := point h (beta i)) (y := point h (f i))
        ((h.blocks s).2.1 i)

def numbering : Numbering (h.route s) where
  N := (phases s v).length
  pos := Nat.lt_of_le_of_lt (Nat.zero_le _) ((h.listing s).index_lt .origin)
  bound x := (h.listing s).index_lt (vertexPhase x)
  full k hk := by
    obtain ⟨r,hr⟩ := (mem_phases h s _).mp (List.getElem_mem hk)
    refine ⟨vertexPhase.symm r,?_⟩
    simp only [route,Equiv.apply_symm_apply,hr]
    exact (phases_nodup h s).idxOf_getElem k hk

theorem route_zero : (h.route s).pos .origin = 0 := (h.listing s).index_origin

theorem wheel_route (es : List ℕ) (len : es.length = (phases s v).length)
    (x : Vertex I (H ⊕ I)) :
    (((h.listing s).textWheel es len).pos (vertexPhase x)).val = (h.route s).pos x := rfl

end Represents

end CodeCompletion.GraphCode
