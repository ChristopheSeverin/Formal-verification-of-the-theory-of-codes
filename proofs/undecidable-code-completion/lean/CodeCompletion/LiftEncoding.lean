module

public import CodeCompletion.Encoding

/-! # Adding isolated edges and encoding the alphabet

A finite polynomial certificate on the graph alphabet extends to any larger
finite alphabet, with each fresh letter prescribed as a singleton. This lets
us perform the lifting on the original graph and attach the extra leaves of
the prefix tree afterwards.
-/

@[expose] public section
namespace CodeCompletion.Lift

open ThreeWordCodes ThreeWordCodes.WordSeries
open scoped ThreeWordCodes.WordSeries

variable {E I A : Type*}

private noncomputable def extend (j : E → I) (p : Series E) : Series I := by
  classical
  exact fun w => if h : ∃ x, List.map j x = w then p h.choose else 0

private theorem extend_map {j : E → I} (inj : Function.Injective j) (p : Series E)
    (w : Word E) : extend j p (w.map j) = p w := by
  have h : ∃ x, List.map j x = w.map j := ⟨_,rfl⟩
  rw [extend,dite_eq_left h]
  exact congrArg p (List.map_injective_iff.mpr inj h.choose_spec)

private theorem extend_range {j : E → I} {p : Series E} {w : Word I}
    (h : 0 < extend j p w) : ∃ x, List.map j x = w := by
  by_contra hn
  simp [extend,hn] at h

private theorem extend_finite {j : E → I} (inj : Function.Injective j) {p : Series E}
    (h : Set.Finite {w | 0 < p w}) : Set.Finite {w | 0 < extend j p w} := by
  apply (h.image (List.map j)).subset
  intro w hw
  obtain ⟨x,rfl⟩ := extend_range hw
  exact ⟨x,by simpa [extend_map inj] using hw,rfl⟩

private theorem conv_map {j : E → I} {p q : Series E} {s t : Series I}
    (hp : ∀ x, s (List.map j x) = p x) (hq : ∀ x, t (List.map j x) = q x)
    (w : Word E) : (s ⋆ t) (w.map j) = (p ⋆ q) w := by
  induction w generalizing p s with
  | nil => exact congrArg₂ Nat.mul (hp []) (hq [])
  | cons a w ih =>
    rw [List.map_cons,conv_cons,conv_cons]
    exact congrArg₂ Nat.add (congrArg₂ Nat.mul (hp []) (hq (a :: w)))
      (ih (p := shift a p) (s := shift (j a) s) (fun u => hp (a :: u)))

private theorem negative_range {j : E → I} {p q : Series E} {w : Word I}
    (h : 0 < (extend j p ⋆ extend j q) w) : ∃ x, List.map j x = w := by
  obtain ⟨u,v,rfl,hu,hv⟩ := conv_pos.mp h
  obtain ⟨x,rfl⟩ := extend_range hu
  obtain ⟨y,rfl⟩ := extend_range hv
  exact ⟨x ++ y, List.map_append⟩

/-- Add one prescribed singleton for each letter outside an injection. -/
theorem isolated {X : Set (Word E)} (h : HasFiniteCertificate X)
    {j : E → I} (inj : Function.Injective j) :
    HasFiniteCertificate (List.map j '' X ∪ {w | ∃ i, i ∉ Set.range j ∧ w = [i]}) := by
  obtain ⟨p,q,f,hp,hq,fp,fq,eq,supp⟩ := h
  let s := extend j p
  let t := extend j q
  let g (w : Word I) := epsilon w + ((s ⋆ letters) ⋆ t) w - (s ⋆ t) w
  have hs : s [] = 1 := (extend_map inj p []).trans hp
  have ht : t [] = 1 := (extend_map inj q []).trans hq
  have old (w : Word E) :
      f w + (s ⋆ t) (w.map j) = epsilon (w.map j) + ((s ⋆ letters) ⋆ t) (w.map j) := by
    have e : epsilon (w.map j) = epsilon w := by cases w <;> rfl
    have a (x : Word E) : letters (x.map j) = letters x := by
      match x with
      | [] | [_] | _ :: _ :: _ => rfl
    unfold s t
    rw [conv_map (extend_map inj p) (extend_map inj q),
      conv_map (conv_map (extend_map inj p) a) (extend_map inj q),e]
    exact congrFun eq w
  refine ⟨s,t,g,hs,ht,extend_finite inj fp,extend_finite inj fq,?_,?_⟩
  · funext w
    change g w + (s ⋆ t) w = _
    apply Nat.sub_add_cancel
    by_cases h : 0 < (s ⋆ t) w
    · obtain ⟨x,rfl⟩ := negative_range h
      rw [← old]
      exact Nat.le_add_left _ _
    · exact (Nat.eq_zero_of_not_pos h).le.trans (Nat.zero_le _)
  · rintro w (⟨x,hx,rfl⟩ | ⟨i,hi,rfl⟩)
    · unfold g
      rw [← old,Nat.add_sub_cancel]
      exact supp _ hx
    · have zero : (s ⋆ t) [i] = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro h
        obtain ⟨x,hx⟩ := negative_range h
        cases x with
        | nil => cases hx
        | cons a x => exact hi ⟨a,(List.cons.inj hx).1⟩
      have lead := cut_le (s ⋆ letters) t [i] []
      have one := cut_le s letters [] [i]
      simp only [hs,ht,List.append_nil,List.nil_append,letters,epsilon,Nat.mul_one] at lead one
      unfold g
      rw [zero,Nat.sub_zero]
      exact (one.trans lead).trans (Nat.le_add_left _ _)

/-- Keep any finite family of extra leaves as prescribed words in the
target alphabet. In particular these can be all missing children. -/
theorem encode_with_leaves [Finite E] [Nonempty E] [Fintype A]
    {X : Set (Word E)} (h : HasFiniteCertificate X)
    {v : E → Word A} (inj : Function.Injective v) {Y : Set (Word A)}
    (fin : Y.Finite) (fresh : ∀ i, v i ∉ Y)
    (pre : InformationTheory.IsPrefixFree (Y ∪ Set.range v))
    (hne : [] ∉ Y ∪ Set.range v) :
    HasPositiveCompletion (spell v '' X ∪ Y) := by
  classical
  let S := Y ∪ Set.range v
  have fs : S.Finite := fin.union (Set.finite_range v)
  let : Fintype S := fs.fintype
  let j (i : E) : S := ⟨v i,Or.inr ⟨i,rfl⟩⟩
  let : Nonempty S := Nonempty.map j inferInstance
  have ij : Function.Injective j := fun _ _ he => inj (congrArg Subtype.val he)
  have inner := prefix_completion_explicit fs.toFinset (by simpa using pre) (by simpa [S] using hne)
  have sub : HasPositiveCompletion (Set.range (Subtype.val : S → Word A)) := by
    simpa using inner.toPositive
  apply (completion_substitution Subtype.val_injective sub (isolated h ij).toPositive).mono
  rintro w (⟨x,hx,rfl⟩ | hw)
  · refine ⟨x.map j,Or.inl ⟨x,hx,rfl⟩,?_⟩
    simp [spell, List.flatMap_def,List.map_map,j]
    rfl
  · let i : S := ⟨w,Or.inl hw⟩
    have hi : i ∉ Set.range j := by
      rintro ⟨a,ha⟩
      have he : v a = w := congrArg Subtype.val ha
      exact fresh a (he.symm ▸ hw)
    exact ⟨[i],Or.inr ⟨i,hi,rfl⟩,by simp [spell,i]⟩


end CodeCompletion.Lift

namespace CodeCompletion.Encoding

open ThreeWordCodes Lift

/-- It suffices to find a certificate on the original graph without
adding isolated edges to the graph used to prove positivity. -/
theorem graph_complete {q : ℕ} {P : Instance (Fin q)} {X : Set (Word (Fin q))}
    (h : HasFiniteCertificate X) (sub : ∀ w ∈ P, w ∈ X) :
    Completable (output (P.map (List.map original))) := by
  classical
  have inj : Function.Injective (@original q) := by
    intro i j e
    simpa [original] using e
  have fin := Set.finite_range (@letter q)
  have inner := prefix_completion_explicit fin.toFinset
    (by simpa using (@prefixFree q)) (by simpa using (@nonempty_word q))
  have pos := completion_substitution (@injective q) (by simpa using inner.toPositive)
    (isolated h inj).toPositive
  obtain ⟨M,_,_,inc,hm,_⟩ := pos
  refine ⟨M,?_,hm⟩
  intro w hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  apply inc
  refine ⟨v,?_,rfl⟩
  simp only [prescriptions,List.mem_cons,List.mem_map] at hv
  rcases hv with rfl | rfl | rfl | ⟨u,hu,rfl⟩
  · exact Or.inr ⟨_,by simp [original],rfl⟩
  · exact Or.inr ⟨_,by simp [original],rfl⟩
  · exact Or.inr ⟨_,by simp [original],rfl⟩
  · exact Or.inl ⟨u,sub u hu,rfl⟩

end CodeCompletion.Encoding
