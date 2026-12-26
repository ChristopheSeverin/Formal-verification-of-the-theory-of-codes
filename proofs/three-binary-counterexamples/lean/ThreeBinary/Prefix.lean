module

public import ThreeBinary.Definitions
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Nat.Choose.Basic

/-! # The obstruction to a prefix rearrangement

For each target composition, count the completions of every codeword. A prefix
rearrangement would give these completions pairwise distinct images among the words
of that composition. This is the finite counting form of equation (2). -/

@[expose] public section

namespace ThreeBinary

/-- Number of suffixes completing a word to composition `(i,j)`. -/
def slots (i j : ℕ) (w : W) : ℕ :=
  let p := composition w
  if p.1 ≤ i ∧ p.2 ≤ j then Nat.choose ((i - p.1) + (j - p.2)) (i - p.1) else 0

private def prepend (b : Bool) : W ↪ W := ⟨List.cons b, List.cons_injective⟩

/-- All words of composition `(i,j)`, separated by their first letter. -/
private def words : ℕ → ℕ → Finset W
  | 0, 0 => {[]}
  | i+1, 0 => (words i 0).map (prepend false)
  | 0, j+1 => (words 0 j).map (prepend true)
  | i+1, j+1 => (words i (j+1)).map (prepend false) ∪ (words (i+1) j).map (prepend true)

private theorem mem_words {i j : ℕ} {w : W} :
    w ∈ words i j ↔ w.count false = i ∧ w.count true = j := by
  induction i, j using words.induct generalizing w <;>
    rcases w with _ | ⟨_ | _, w⟩ <;> simp_all [words, Finset.mem_map, prepend]

private theorem disjoint_heads (s t : Finset W) :
    Disjoint (s.map (prepend false)) (t.map (prepend true)) := by
  rw [Finset.disjoint_left]
  intro w h₁ h₂
  obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp h₁
  obtain ⟨v, _, h⟩ := Finset.mem_map.mp h₂
  cases h

private theorem card_words (i j : ℕ) :
    (words i j).card = Nat.choose (i+j) i := by
  induction i, j using words.induct with
  | case1 => simp [words]
  | case2 i ih => simp [words, ih]
  | case3 j ih => simp [words, ih]
  | case4 i j ih₁ ih₂ =>
    rw [words, Finset.card_union_of_disjoint (disjoint_heads _ _), Finset.card_map,
      Finset.card_map, ih₁, ih₂, Nat.add_succ i.succ j, Nat.choose_succ_succ,
      Nat.add_succ, Nat.succ_add i j]

private def suffixes (i j : ℕ) (w : W) : Finset W :=
  let p := composition w
  if p.1 ≤ i ∧ p.2 ≤ j then words (i - p.1) (j - p.2) else ∅

private theorem card_suffixes (i j : ℕ) (w : W) :
    (suffixes i j w).card = slots i j w := by
  unfold suffixes slots
  dsimp only
  split <;> simp [card_words]

private theorem append_mem_words {i j : ℕ} {u w : W} (h : u ∈ suffixes i j w) :
    w ++ u ∈ words i j := by
  simp only [suffixes] at h
  split at h
  · rename_i hw
    rw [mem_words] at h
    simp only [composition] at h hw
    rw [mem_words, List.count_append, List.count_append]
    omega
  · simp at h

/-- Distinct prefix words have disjoint right ideals, and concatenation with a fixed
prefix is injective. -/
private theorem injective_append {Y : Set W} (h : InformationTheory.IsPrefixFree Y)
    {x y : Y} {u v : W} (he : x.val ++ u = y.val ++ v) : x = y ∧ u = v := by
  have heq : x = y := by
    apply Subtype.ext
    rcases List.append_eq_append_iff.mp he with ⟨t, ht, _⟩ | ⟨t, ht, _⟩
    · exact h _ x.property _ y.property ⟨t, ht.symm⟩
    · exact (h _ y.property _ x.property ⟨t, ht.symm⟩).symm
  subst y
  exact ⟨rfl, List.append_cancel_left he⟩

/-- A prefix rearrangement must fit all the completions in each composition class. -/
theorem prefix_bound {X : Finset W} (h : IsCommutativelyPrefix (X : Set W)) (i j : ℕ) :
    (∑ w ∈ X, slots i j w) ≤ Nat.choose (i+j) i := by
  obtain ⟨Y, hY, _, e, he⟩ := h
  let tails (x : X) := suffixes i j (e x).val
  have hcard (x : X) : (tails x).card = slots i j x.val := by
    unfold tails
    rw [card_suffixes]
    simp only [slots, he x]
  rw [← Finset.sum_attach X, ← card_words]
  let pairs := X.attach.sigma (α := fun _ => W) tails
  have hpairs : pairs.card = ∑ x ∈ X.attach, slots i j x.val := by
    simp only [pairs, Finset.card_sigma, hcard]
  rw [← hpairs]
  apply Finset.card_le_card_of_injOn (fun p => (e p.1).val ++ p.2)
  · intro p hp
    exact append_mem_words (Finset.mem_sigma.mp hp).2
  · intro p _ q _ heq
    obtain ⟨h₁, h₂⟩ := injective_append hY heq
    exact Sigma.ext (e.injective h₁) (heq_of_eq h₂)

end ThreeBinary
