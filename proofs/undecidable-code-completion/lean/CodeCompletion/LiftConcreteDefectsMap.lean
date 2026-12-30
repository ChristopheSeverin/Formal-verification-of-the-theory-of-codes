module

public import CodeCompletion.LiftConcreteDefects

/-! # Transporting the defect inequalities to a common alphabet

The images of the components may overlap. If shortening loses membership
in a union, then it loses membership in every component containing the
longer word. The same observation applies to a letter map.
-/

@[expose] public section
noncomputable section

namespace CodeCompletion.Lift

open ThreeWordCodes

variable {E F : Type*} {P Q P' Q' : Set (Word E)}

namespace Labels

theorem union {r t : E → ℤ} (h : Labels P Q r t) (h' : Labels P' Q' r t) :
    Labels (P ∪ P') (Q ∪ Q') r t where
  left u a i mem loss hd := by
    rcases mem with p|p
    · exact h.left u a i p (fun x => loss (.inl x)) hd
    · exact h'.left u a i p (fun x => loss (.inr x)) hd
  right u a i mem loss last := by
    rcases mem with p|p
    · exact h.right u a i p (fun x => loss (.inl x)) last
    · exact h'.right u a i p (fun x => loss (.inr x)) last

theorem image (f : E → F) {r t : F → ℤ} (h : Labels P Q (r ∘ f) (t ∘ f)) :
    Labels (List.map f '' P) (List.map f '' Q) r t where
  left u a i mem loss hd := by
    obtain ⟨x,hx,e⟩ := mem
    rw [← e,List.head?_map] at hd
    obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp hd
    obtain ⟨y,z,rfl,rfl,ez⟩ := List.map_eq_append_iff.mp e
    obtain ⟨b,rfl,rfl⟩ := List.map_eq_singleton_iff.mp ez
    exact h.left y b j hx (fun hy => loss ⟨_,hy,rfl⟩) hj
  right u a i mem loss last := by
    obtain ⟨x,hx,e⟩ := mem
    rw [← e,List.getLast?_map] at last
    obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp last
    obtain ⟨b,y,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp e
    exact h.right y b j hx (fun hy => loss ⟨_,hy,rfl⟩) hj

end Labels

namespace Cycle.Numbering

variable {I H : Type*} {l : Layout I (H ⊕ I)} (B : Numbering l) (o : Orders I (H ⊕ I))
  (f : Vertex I (H ⊕ I) → E) {src dst : E → Place}

theorem forward_image (hs : ∀ a, src (f a) = .left a.phase)
    (ht : ∀ a, dst (f a) = .left (B.next a).phase) :
    Labels (List.map f '' B.language (left o)) (List.map f '' B.language (right o))
      (rk ∘ src) (tk ∘ dst) := by
  apply Labels.image
  simpa only [Function.comp_def,hs,ht] using B.forward_labels o

theorem backward_image (hs : ∀ a, src (f a) = .right (B.next a).phase)
    (ht : ∀ a, dst (f a) = .right a.phase) :
    Labels (List.map f '' mirror (B.language (right o)))
      (List.map f '' mirror (B.language (left o))) (rk ∘ src) (tk ∘ dst) := by
  apply Labels.image
  simpa only [Function.comp_def,hs,ht] using B.backward_labels o

end Cycle.Numbering

end CodeCompletion.Lift
