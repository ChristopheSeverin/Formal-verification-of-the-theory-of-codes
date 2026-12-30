module

public import CodeCompletion.GraphGenerators

/-! # Transporting actual typed factors to the computed bounded alphabet -/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode

open Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes

variable {E : Type} [Nonempty E] {j : E → ℕ}

def decoding (inj : Function.Injective j) (q : ℕ) : Lift.Restriction E (Fin q) where
  read x := Function.invFun j x.val
  used := {x | x.val ∈ Set.range j}
  inj := by
    rintro a ⟨x,hx⟩ b ⟨y,hy⟩ e
    change Function.invFun j a.val = Function.invFun j b.val at e
    rw [← hx,← hy,Function.leftInverse_invFun inj,Function.leftInverse_invFun inj] at e
    exact Fin.ext (hx.symm.trans ((congrArg j e).trans hy))

theorem decoded {q : ℕ} (inj : Function.Injective j) (a : Word E) (w : List (Fin q))
    (h : w.map Fin.val = a.map j) :
    (decoding inj q).valid w ∧ w.map (decoding inj q).read = a := by
  constructor
  · intro b hb
    have mem : b.val ∈ w.map Fin.val := List.mem_map_of_mem hb
    rw [h] at mem
    obtain ⟨x,_,e⟩ := List.mem_map.mp mem
    exact ⟨x,e⟩
  · have e := congrArg (List.map (Function.invFun j)) h
    rw [List.map_map,List.map_map,(Function.leftInverse_invFun inj).id,List.map_id] at e
    exact e

theorem packed {ps : Paths} (w : List (Fin (size ps))) (hw : w ∈ (pack ps).paths) :
    w.map Fin.val ∈ ps := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
  rw [List.map_map]
  change a.map (fun i => i % size ps) ∈ ps
  have he : a.map (fun i => i % size ps) = a.map id :=
    List.map_inj_left.mpr fun i hi => Nat.mod_eq_of_lt (in_range ha hi)
  rwa [he,List.map_id]

theorem packed_support (inj : Function.Injective j) (D : Lift.Factors E) {ps : Paths}
    (covers : ∀ t ∈ ps, ∃ a ∈ D.support, List.map j a = t)
    (w : List (Fin (size ps))) (hw : w ∈ (pack ps).paths) :
    w ∈ ((decoding inj (size ps)).factors D).support := by
  obtain ⟨a,ha,e⟩ := covers _ (packed w hw)
  obtain ⟨valid,eq⟩ := decoded inj a w e.symm
  rw [Lift.Restriction.support _ _ _ valid,eq]
  exact ha

open Clock.Post.Effective

abbrev Edges (e : Instructions) := Alphabet (Links.A e) (Links.B e)

abbrev Prescribed (e : Instructions) :=
  Generators (left e) (right e) (Links.origin e)

theorem bound_generators {e : Instructions} (F : Lift.Factors (Edges e))
    (hf : Prescribed e F.support) :
    ∃ D : Lift.Factors (Fin (plan e).size), ∀ w ∈ (plan e).paths, w ∈ D.support := by
  let _ : Nonempty (Edges e) := ⟨.inr (.inr ())⟩
  let inj := alphabetId_inj (left e) (right e)
  exact ⟨(decoding inj (size (full e))).factors F,
    packed_support inj F (ps := full e) (fun _ hw =>
      Generators.covers (left e) (right e) (mem_pins e) hf hw)⟩

end CodeCompletion.GraphCode
