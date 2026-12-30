module

public import CodeCompletion.GraphNetworkCorrections

/-! # Finite index sets for the spanning corrections

A terminal parameter has fewer than n turns. Before a transfer the
outside marker never makes a full turn, and the gap has at most two
turns. These bounds are independent of the chosen row or column.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Network

open Reading Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes Continuation
open Lift.Cycle.Numbering (Column)
open scoped Classical

variable {I H J G : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {v w : View} {n : ℕ}

def Wing.bounded (n : ℕ) : Wing A → Prop
  | .plain _ k => k < n
  | .turn _ k d => k = 0 ∧ d ≤ 2

def Form.bounded (n : ℕ) : Form A B → Prop
  | .probeL x _ => x.bounded n
  | .probeR y _ => y.bounded n
  | .both x y => x.bounded n ∧ y.bounded n

theorem finite_wings (A : Grid.Axis I H) (n : ℕ) [Finite (Node I H)]
    [Finite (Node I (Graph.Copy A))] :
    Set.Finite {x : Wing A | x.bounded n} := by
  refine ((Set.finite_range (fun t : Node I H × Fin n => Wing.plain (A := A) t.1 t.2.val)).union
    (Set.finite_range (fun t : Node I (Graph.Copy A) × Fin 3 =>
      Wing.turn (A := A) t.1 0 t.2.val))).subset ?_
  rintro (⟨u,k⟩|⟨u,k,d⟩) h
  · exact Or.inl ⟨(u,⟨k,h⟩),rfl⟩
  · obtain ⟨rfl,hd⟩ := (show k = 0 ∧ d ≤ 2 from h)
    exact Or.inr ⟨(u,⟨d,by omega⟩),rfl⟩

theorem finite_forms (A : Grid.Axis I H) (B : Grid.Axis J G) (n : ℕ)
    [Finite (Node I H)] [Finite (Node J G)]
    [Finite (Node I (Graph.Copy A))] [Finite (Node J (Graph.Copy B))] :
    Set.Finite {a : Form A B | a.bounded n} := by
  let _ : Finite (Phase I H) := Finite.of_surjective _ vertexPhase.surjective
  let _ : Finite (Phase J G) := Finite.of_surjective _ vertexPhase.surjective
  have P := finite_wings A n
  have Q := finite_wings B n
  refine ((((P.prod (Set.finite_univ (α := Set (Phase I H)))).image
    (Function.uncurry (Form.probeL (B := B)))).union
    ((Q.prod (Set.finite_univ (α := Set (Phase J G)))).image
      (Function.uncurry (Form.probeR (A := A))))).union
    ((P.prod Q).image (Function.uncurry Form.both))).subset ?_
  rintro (⟨x,T⟩|⟨y,T⟩|⟨x,y⟩) h
  · exact Or.inl (Or.inl ⟨(x,T),⟨h,trivial⟩,rfl⟩)
  · exact Or.inl (Or.inr ⟨(y,T),⟨h,trivial⟩,rfl⟩)
  · exact Or.inr ⟨(x,y),h,rfl⟩

theorem probe_bounded (n : ℕ) (b : Bool) (T) (x : Wing A)
    (h : 0 < probeCoeff A b T x) : x.bounded n := by
  rcases x with ⟨u,k⟩|⟨u,k,_|d⟩ <;> simp only [probeCoeff] at h
  · omega
  · omega
  · split at h
    · obtain ⟨s,rfl,rfl,hs⟩ := private_pos h
      exact ⟨rfl,probeShare_short b T d s hs⟩
    · omega

theorem probe_binary (b : Bool) (T) (x : Wing A) : probeCoeff A b T x ≤ 1 := by
  rcases x with ⟨u,k⟩|⟨u,k,_|d⟩ <;> simp only [probeCoeff]
  · omega
  · omega
  · split
    · exact private_le _ _ (probeShare_binary _ _ _)
    · omega

variable [Nonempty J] (D : Sheet A B n) (hn : 2 ≤ n) (hr : RigidFirst B)

theorem triple_binary (d : ℕ) (v : Node J (Graph.Copy B)) (j t : ℕ)
    (s : Graph.Copy A ⊕ I) : bothShare D hn hr d v j t s ≤ 1 := by
  unfold bothShare
  split
  · split
    · exact D.share_binary hn hr _ _ _
    · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem triple_bounded (d : ℕ) (v : Node J (Graph.Copy B)) (j t : ℕ)
    (s : Graph.Copy A ⊕ I) (h : 0 < bothShare D hn hr d v j t s) :
    d < 2 ∧ j = 0 ∧ t ≤ 2 := by
  unfold bothShare at h
  split at h
  · rename_i g e
    split at h
    · rename_i he
      refine ⟨D.share_short hn hr _ _ _ h,rfl,?_⟩
      cases eq : g.val.2 <;> simp [eq,Grid.offset] at he <;> omega
    · exact (Nat.lt_irrefl 0 h).elim
  · exact (Nat.lt_irrefl 0 h).elim

end CodeCompletion.GraphCode.Network
