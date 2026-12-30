module

public import CodeCompletion.GraphArcsOrder

/-! # Exact relative positions of the compiled vertex blocks -/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Represents
open Reading Grid.Replicate Grid.Replicate.Blocks Lift.Cycle.Vertex

variable {I H : Type} {A : Grid.Axis I H} {v : View} (R : Represents A v)

private theorem before {s : Zone} {x y : Lift.Cycle.Vertex I (H ⊕ I)}
    {l r : List (Phase I H)} (e : phases s v = (l ++ r).map (point R))
    (hx : vertexPhase x ∈ l) (hy : vertexPhase y ∈ r) :
    (R.route s).pos x < (R.route s).pos y := by
  have nd := phases_nodup R s
  rw [List.map_append] at e
  rw [e,List.nodup_append] at nd
  have ha := List.mem_map_of_mem (f := point R) hx
  have hb := List.mem_map_of_mem (f := point R) hy
  have hn : point R (vertexPhase y) ∉ l.map (point R) :=
    fun h => nd.2.2 _ h _ hb rfl
  simp only [route,e,List.idxOf_append_of_mem ha,List.idxOf_append_of_notMem hn]
  exact (List.idxOf_lt_length_iff.mpr ha).trans_le (Nat.le_add_right _ _)

theorem signal_block (d : Bool) (a : H) (i : I) :
    (R.route (zone d)).pos (.delta (.inl a)) < (R.route (zone d)).pos (.c i) := by
  obtain ⟨l,r,_,_,hl,hr,e⟩ := phases_eq R
  apply R.before (l := Phase.origin :: r.flatMap Blocks.signals)
    (r := if d then l.flatMap controls ++ l.flatMap five
      else l.flatMap five ++ l.flatMap controls)
  · rw [e]
    cases d <;> simp [Blocks.phases,zone,List.append_assoc]
  · exact .tail _ (List.mem_flatMap.mpr ⟨a,hr a,by simp [Blocks.signals,vertexPhase]⟩)
  · have hm : Phase.c i ∈ l.flatMap (five (H := H)) :=
      List.mem_flatMap.mpr ⟨i,hl i,by simp [five]⟩
    change Phase.c i ∈ _
    split <;> simp [hm]

theorem left_control_block (i j : I) :
    (R.route .left).pos (.delta (.inr i)) < (R.route .left).pos (.c j) := by
  obtain ⟨l,r,_,_,hl,_,e⟩ := phases_eq R
  apply R.before (l := Phase.origin :: (r.flatMap Blocks.signals ++ l.flatMap controls))
    (r := l.flatMap five)
  · rw [e]; rfl
  · exact .tail _ (List.mem_append.mpr (.inr
      (List.mem_flatMap.mpr ⟨i,hl i,by simp [controls,vertexPhase]⟩)))
  · exact List.mem_flatMap.mpr ⟨j,hl j,by simp [five,vertexPhase]⟩

theorem right_control_block (i j : I) :
    (R.route .right).pos (.m j) < (R.route .right).pos (.signal (.inr i)) := by
  obtain ⟨l,r,_,_,hl,_,e⟩ := phases_eq R
  apply R.before (l := Phase.origin :: (r.flatMap Blocks.signals ++ l.flatMap five))
    (r := l.flatMap controls)
  · rw [e]; rfl
  · exact .tail _ (List.mem_append.mpr (.inr
      (List.mem_flatMap.mpr ⟨j,hl j,by simp [five,vertexPhase]⟩)))
  · exact List.mem_flatMap.mpr ⟨i,hl i,by simp [controls,vertexPhase]⟩

theorem outer_signal_block (a : H ⊕ I) (i : I) :
    (R.route .outer).pos (.m i) < (R.route .outer).pos (.signal a) := by
  obtain ⟨l,r,_,_,hl,hr,e⟩ := phases_eq R
  apply R.before (l := Phase.origin :: l.flatMap five)
    (r := r.flatMap Blocks.signals ++ l.flatMap controls)
  · rw [e]; simp [Blocks.phases,List.append_assoc]
  · exact .tail _ (List.mem_flatMap.mpr ⟨i,hl i,by simp [five,vertexPhase]⟩)
  · rw [List.mem_append]
    rcases a with a|j
    · exact .inl (List.mem_flatMap.mpr ⟨a,hr a,by simp [Blocks.signals,vertexPhase]⟩)
    · exact .inr (List.mem_flatMap.mpr ⟨j,hl j,by simp [controls,vertexPhase]⟩)

end CodeCompletion.GraphCode.Represents
