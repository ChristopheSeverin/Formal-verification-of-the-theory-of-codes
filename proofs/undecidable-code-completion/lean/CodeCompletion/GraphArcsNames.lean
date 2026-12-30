module

public import CodeCompletion.GraphArcsText
public import CodeCompletion.GraphPhasesProbes

/-! # Distinctness of the names assigned to typed graph edges

The same edge names can be used independently of any choice of finite
enumerations. Distinctness holds on the full typed alphabet, including
the subsets that are never used as probes in the instance.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode

open Reading Grid.Replicate Grid.Replicate.Blocks

variable {I H J G : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {v w : View}

def sideId (d : Bool) (R : Represents A v) : Tags A → ℕ
  | .inl r => edgeId d 0 (point R r)
  | .inr (.inl r) => edgeId d 1 (point R.outer r)
  | .inr (.inr (.inl (k,i))) => edgeId d 2 (kind k,R.row i)
  | .inr (.inr (.inr (.inl D))) => probeId d 3 (probe (zone d) R D)
  | .inr (.inr (.inr (.inr (.inl D)))) => probeId d 4 (probe .outer R.outer D)
  | .inr (.inr (.inr (.inr (.inr _)))) => gate d

theorem sideId_form (d : Bool) (R : Represents A v) (t : Tags A) :
    ∃ k x, sideId d R t = identifier d k x := by
  rcases t with a|b|⟨k,i⟩|D|D|u <;> exact ⟨_,_,rfl⟩

theorem sideId_ne_zero (d : Bool) (R : Represents A v) (t : Tags A) : sideId d R t ≠ 0 := by
  obtain ⟨k,x,e⟩ := sideId_form d R t
  rw [e]
  exact Nat.succ_ne_zero _

theorem sideId_apart (L : Represents A v) (R : Represents B w) (a : Tags A) (b : Tags B) :
    sideId true L a ≠ sideId false R b := by
  obtain ⟨k,x,e⟩ := sideId_form true L a
  obtain ⟨l,y,f⟩ := sideId_form false R b
  simp [e,f,identifier_eq]

theorem sideId_inj (d : Bool) (R : Represents A v) : Function.Injective (sideId d R) := by
  rintro (a|a|⟨k,i⟩|a|a|a) (b|b|⟨l,j⟩|b|b|b) h <;>
    simp [sideId,gate,edgeId,probeId,identifier_eq,Encodable.encode_injective.eq_iff,
      (point_inj R).eq_iff,(point_inj R.outer).eq_iff,kind_inj.eq_iff,R.row_inj.eq_iff,
      (probe_inj R (zone d)).eq_iff,(probe_inj R.outer .outer).eq_iff] at h ⊢ <;> exact h

/-- All edge names, with zero reserved for the central edge. -/
def alphabetId (L : Represents A v) (R : Represents B w) : Alphabet A B → ℕ
  | .inl t => sideId true L t
  | .inr (.inl t) => sideId false R t
  | .inr (.inr _) => 0

theorem alphabetId_inj (L : Represents A v) (R : Represents B w) :
    Function.Injective (alphabetId L R) := by
  rintro (a|a|a) (b|b|b) h
  · exact congrArg Sum.inl (sideId_inj true L h)
  · exact (sideId_apart L R a b h).elim
  · exact (sideId_ne_zero true L a h).elim
  · exact (sideId_apart L R b a h.symm).elim
  · exact congrArg (Sum.inr ∘ Sum.inl) (sideId_inj false R h)
  · exact (sideId_ne_zero false R a h).elim
  · exact (sideId_ne_zero true L b h.symm).elim
  · exact (sideId_ne_zero false R b h.symm).elim
  · congr

theorem cycleIds_nodup (d : Bool) (k : ℕ) {ps : List Point} (h : ps.Nodup) :
    (cycleIds d k ps).Nodup := by
  refine h.map ?_
  intro a b e
  exact Encodable.encode_injective (identifier_eq.mp e).2.2

theorem cycleIds_get {name : Phase I H → Point} {ps : List Point}
    (L : Listing name ps) (d : Bool) (k : ℕ) (r : Phase I H) :
    let W := L.textWheel (cycleIds d k ps) (List.length_map _)
    W.edges.get (W.pos r) = (edgeId d k (name r)).succ :=
  L.textWheel_get (edgeId d k) r

end CodeCompletion.GraphCode
