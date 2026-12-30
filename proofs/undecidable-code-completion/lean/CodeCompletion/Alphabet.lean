module

public import CodeCompletion.Reduction
public import CodeCompletion.Reading
public import ThreeWordCodes.Substitution

/-! # Reduction to the binary alphabet

In the presence of a one-letter word, finite maximal completion is invariant
under an injective change of alphabet. In the reverse direction we can pull
a maximal code back along a letter map even if that map identifies letters.
-/

@[expose] public section

namespace CodeCompletion

open ThreeWordCodes SmallestNoncompletable InformationTheory

variable {A B : Type} {M : Set (List A)}

/-- Once the words are fixed, equality of the projected readings determines
all the cut positions, whether or not the letter map is injective. -/
theorem pullback_code (π : B → A) (hc : IsUniquelyDecodable M) :
    IsUniquelyDecodable (pullback π M) := by
  intro L K hL hK he
  have hp := hc (L.map (List.map π)) (K.map (List.map π))
    (by intro w hw; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw; exact hL x hx)
    (by intro w hw; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw; exact hK x hx)
    (by rw [← List.map_flatten, ← List.map_flatten, he])
  clear hL hK
  induction L generalizing K with
  | nil => exact (List.map_eq_nil_iff.mp hp.symm).symm
  | cons u L ih =>
    cases K with
    | nil => contradiction
    | cons v K =>
      obtain ⟨hu, ht⟩ := List.cons.inj hp
      have hl : u.length = v.length := by simpa using congrArg List.length hu
      obtain ⟨rfl, e⟩ := List.append_inj (show u ++ L.flatten = v ++ K.flatten from he) hl
      exact congrArg (List.cons u) (ih K e ht)

/-- Padding gives a direct maximality certificate. A new generator would
have two readings between the same two strings of singleton words. -/
theorem maximal_of_padding (hc : IsUniquelyDecodable M) {b : A} (hb : [b] ∈ M)
    (pad : ∀ w : List A, ∃ n, List.replicate n b ++ w ++ List.replicate n b ∈ Reading.Products M) :
    IsMaximalCode M := by
  refine ⟨hc, fun C sub hC => Set.Subset.antisymm ?_ sub⟩
  intro w hw
  obtain ⟨n,L,hL,e⟩ := pad w
  let R := List.replicate n [b]
  have hr : ∀ x ∈ R, x ∈ C := fun _ h => List.eq_of_mem_replicate h ▸ sub hb
  have d : R ++ w :: R = L := by
    refine hC _ _ ?_ (fun _ hx => sub (hL _ hx)) ?_
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hr _ hx
      rcases List.mem_cons.mp hx with rfl | hx
      exacts [hw, hr _ hx]
    · simp [R, e, List.flatten_replicate_singleton]
  exact hL w (by rw [← d]; simp)

/-- The only condition on π is that the padding letter has a preimage. -/
theorem pullback_maximal [Nontrivial A] (π : B → A) (hc : IsMaximalCode M)
    (hf : M.Finite) {b : B} (hb : [π b] ∈ M) : IsMaximalCode (pullback π M) := by
  obtain ⟨a,ha⟩ := exists_ne (π b)
  obtain ⟨n,_,h⟩ := Reading.uniform_padding hc hf ha hb
  refine maximal_of_padding (pullback_code π hc.1) (b := b) hb fun w => ⟨n, ?_⟩
  apply mem_star_pullback
  simpa using h n le_rfl (w.map π)

theorem completion_pullback [Fintype B] [Nontrivial A] {X : Instance A} {Y : Instance B}
    (π : B → A) (h : Completable X) (sub : ∀ w ∈ Y, w.map π ∈ X)
    {b : B} (hb : [π b] ∈ X) : Completable Y := by
  obtain ⟨M, hM, hm⟩ := h
  refine ⟨lifts π M, fun w hw => (mem_lifts ..).mpr (hM _ (sub w hw)), ?_⟩
  have e : (lifts π M : Set (List B)) = pullback π M := by
    ext w
    exact mem_lifts ..
  rw [e]
  exact pullback_maximal π hm (Finset.finite_toSet M) (hM _ hb)

/-- For finite alphabets, a promised padding letter makes the existence of
a completion independent of the ambient alphabet. -/
theorem rename_iff [Fintype A] [Fintype B] [Nontrivial A] [Nontrivial B]
    {X : Instance A} {b : A} (hb : [b] ∈ X) {ι : A → B} (hi : Function.Injective ι) :
    Completable (X.map (List.map ι)) ↔ Completable X := by
  constructor
  · intro h
    exact completion_pullback ι h (fun _ hw => List.mem_map_of_mem hw)
      (b := b) (List.mem_map_of_mem (f := List.map ι) hb)
  · intro h
    let π := Function.invFun ι
    have e : Function.LeftInverse π ι := Function.leftInverse_invFun hi
    refine completion_pullback π h ?_ (b := ι b) (by rwa [e b])
    intro w hw
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
    simpa [List.map_map, e.id] using hu

def binaryLetters (a b : A) (t : Bool) : A := cond t b a

theorem binaryLetters_injective {a b : A} (h : a ≠ b) :
    Function.Injective (binaryLetters a b) := by
  intro i j
  cases i <;> cases j <;> simp [binaryLetters, h, h.symm]

theorem rename_prim [Primcodable A] (a b : A) :
    Primrec (fun X : Instance Bool => X.map (List.map (binaryLetters a b))) := by
  have p : Primrec (binaryLetters a b) := Primrec.cond .id (.const _) (.const _)
  have pl : Primrec (List.map (binaryLetters a b)) := Primrec.list_map .id (p.comp .snd).to₂
  exact Primrec.list_map .id (pl.comp .snd).to₂

/-- All dependence on the size and encoding of the output alphabet disappears.
The two mathematical implications only concern the binary case. -/
theorem statement_of_binary {f : ℕ → Instance Bool} (hf : Computable f)
    (guard : ∀ m, [true] ∈ f m)
    (necessary : ∀ m, Completable (f m) → Halts m)
    (sufficient : ∀ m, Halts m → Completable (f m)) : Statement := by
  intro A _ _ _
  obtain ⟨a,b,hab⟩ := exists_pair_ne A
  have e := fun m => rename_iff (guard m) (binaryLetters_injective hab)
  exact undecidable_of_reduction ((rename_prim a b).to_comp.comp hf)
    (fun m h => necessary m ((e m).mp h)) (fun m h => (e m).mpr (sufficient m h))

end CodeCompletion
