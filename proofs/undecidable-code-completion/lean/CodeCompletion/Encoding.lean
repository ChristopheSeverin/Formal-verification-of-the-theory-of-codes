module

public import CodeCompletion.Alphabet
public import CodeCompletion.Lift
public import Mathlib.Data.Fintype.Option

/-! # The binary spelling of graph edges

There are q original edges, numbered 1 to q. We add exactly three guards.
The same alphabet indexes the prescribed paths, the labelling certificate
on halting inputs, and the words inspected by an arbitrary completion.
-/

@[expose] public section

namespace CodeCompletion.Encoding

open ThreeWordCodes Reading Lift

abbrev Edge (q : ℕ) := Option (Option (Fin (q+1)))

variable {q : ℕ}

def original (i : Fin q) : Edge q := some (some i.succ)

def letter : Edge q → List Bool
  | none => [true]
  | some none => false :: List.replicate (q+1) true
  | some (some i) => edge false true i.val

theorem spell_original (p : List (Fin q)) :
    spell letter (p.map original) = encode false true (p.map fun i => i.val + 1) := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    change letter (original i) ++ spell letter (p.map original) =
      edge false true (i.val + 1) ++ encode false true (p.map fun i => i.val + 1)
    rw [ih]
    rfl

private theorem delimiter (i j : ℕ) (h : i < j) (s t : List Bool) :
    ¬ (List.replicate i true ++ false :: s <+: List.replicate j true ++ t) ∧
    ¬ (List.replicate j true ++ t <+: List.replicate i true ++ false :: s) := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j => simp [List.replicate_succ]
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j => simpa only [List.replicate_succ, List.cons_append, List.cons_prefix_cons,
        true_and, true_or, eq_self] using ih j (by omega)

/-- A single prefix comparison proves both injectivity and prefix freeness. -/
theorem eq_of_prefix {e f : Edge q} (h : letter e <+: letter f) : e = f := by
  rcases e with _ | (_ | i) <;> rcases f with _ | (_ | j) <;>
    simp [letter, edge] at h ⊢
  · exact ((delimiter j.val _ j.isLt [] []).2 (by simpa using h)).elim
  · exact ((delimiter i.val _ i.isLt [] []).1 (by simpa using h)).elim
  · rcases lt_trichotomy i.val j.val with hl | he | hg
    · exact ((delimiter _ _ hl [] [false]).1 (by simpa using h)).elim
    · exact Fin.ext he
    · exact ((delimiter _ _ hg [] [false]).2 (by simpa using h)).elim

theorem injective : Function.Injective (@letter q) := by
  intro e f he
  apply eq_of_prefix
  rw [he]

theorem prefixFree : InformationTheory.IsPrefixFree (Set.range (@letter q)) := by
  rintro _ ⟨e,rfl⟩ _ ⟨f,rfl⟩ h
  rw [eq_of_prefix h]

theorem nonempty_word : [] ∉ Set.range (@letter q) := by
  rintro ⟨_ | (_ | i),h⟩ <;> cases h

def prescriptions (P : Instance (Edge q)) : Instance (Edge q) :=
  [none] :: [some (some 0)] :: [some none] :: P

def output (P : Instance (Edge q)) : Instance Bool :=
  (prescriptions P).map (spell letter)

theorem one_mem (P : Instance (Edge q)) : [true] ∈ output P := .head _

theorem guards {P : Instance (Edge q)} {M : Set (List Bool)}
    (h : ∀ w ∈ output P, w ∈ M) : Guards M false true (q+1) :=
  ⟨Nat.succ_pos _, h _ (.head _), h _ (.tail _ (.head _)), by
    simpa [spell, letter] using h (spell (@letter q) [some none]) (.tail _ (.tail _ (.head _)))⟩

theorem output_prim : Primrec (@output q) := by
  have hp : Primrec (@prescriptions q) :=
    Primrec.list_cons.comp (.const _) (Primrec.list_cons.comp (.const _)
      (Primrec.list_cons.comp (.const _) .id))
  have hs : Primrec (spell (@letter q)) :=
    Primrec.list_flatMap .id ((Primrec.dom_finite letter).comp .snd).to₂
  exact Primrec.list_map hp (hs.comp .snd).to₂

/-- All the local algebra required on a positive input, stated in the edge
alphabet. No maximality or decodability is assumed. -/
structure Certificate (P : Instance (Edge q)) where
  R : Edge q → Edge q → Prop
  left : Set (List (Edge q))
  right : Set (List (Edge q))
  paths : ∀ w ∈ left, w.IsChain R
  qpaths : ∀ w ∈ right, w.IsChain R
  left_empty : [] ∈ left
  right_empty : [] ∈ right
  left_finite : left.Finite
  right_finite : right.Finite
  r : Edge q → ℤ
  t : Edge q → ℤ
  labels : Labels left right r t
  positive : ∀ w : List (Edge q), w ≠ [] → w.IsChain R → Good (poly left) (poly right) w
  strict : ∀ w ∈ prescriptions P, w ∈ positivePaths R left right

theorem Certificate.complete {P : Instance (Edge q)} (C : Certificate P) :
    Completable (output P) := by
  obtain ⟨M,_,_,sub,hm,_⟩ := lifting injective prefixFree nonempty_word
    C.paths C.qpaths C.left_empty C.right_empty C.left_finite C.right_finite C.labels C.positive
  refine ⟨M, ?_, hm⟩
  intro w hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  exact sub ⟨v, C.strict _ hv, rfl⟩

end CodeCompletion.Encoding
