module

public import ThreeBinary.Definitions

/-! # A finite certificate for unique decipherability

A residual is the nonempty suffix left after comparing two partial decodings.
The checker verifies a proposed set of residuals by scanning the cuts of its
words and of the codewords. Binary tries keep these checks small. Soundness
does not require the proposed set to be minimal.
-/

@[expose] public section

namespace ThreeBinary

namespace SardinasPatterson

/-- A binary trie with a membership flag at each node. -/
inductive Trie
  | empty
  | node (terminal : Bool) (a b : Trie)

namespace Trie

def mark : Trie → Bool
  | empty => false
  | node k _ _ => k

def step : Trie → Bool → Trie
  | empty, _ => empty
  | node _ a _, false => a
  | node _ _ b, true => b

def hit : Trie → W → Bool
  | t, [] => t.mark
  | t, c :: w => (t.step c).hit w

def add : Trie → W → Trie
  | t, [] => node true (t.step false) (t.step true)
  | t, false :: w => node t.mark ((t.step false).add w) (t.step true)
  | t, true :: w => node t.mark (t.step false) ((t.step true).add w)

def build : List W → Trie
  | [] => empty
  | w :: l => (build l).add w

theorem hit_empty (w : W) : empty.hit w = false := by
  induction w with
  | nil => rfl
  | cons c w ih => exact ih

theorem hit_add (t : Trie) (w u : W) :
    (t.add w).hit u = true ↔ u = w ∨ t.hit u = true := by
  induction w generalizing t u with
  | nil =>
    cases u with
    | nil => simp [add, hit, mark]
    | cons c u => cases c <;> simp [add, hit, step]
  | cons c w ih =>
    cases u with
    | nil => cases c <;> simp [add, hit, mark]
    | cons d u => cases c <;> cases d <;> simp [add, hit, step, ih]

theorem hit_build (l : List W) (w : W) : (build l).hit w = true ↔ w ∈ l := by
  induction l with
  | nil => simp [build, hit_empty]
  | cons u l ih => simp only [build, hit_add, ih, List.mem_cons]

/-- At each proper prefix marked in `p`, the remaining suffix must be in `r`. -/
def cuts (r : Trie) : Trie → W → Bool
  | _, [] => true
  | p, a :: w => (!p.mark || r.hit (a :: w)) && cuts r (p.step a) w

theorem cuts_sound {r p : Trie} {u v : W} (h : cuts r p (u ++ v) = true)
    (hu : p.hit u = true) (hv : v ≠ []) : r.hit v = true := by
  induction u generalizing p with
  | nil =>
    cases v with
    | nil => contradiction
    | cons b v =>
      change p.mark = true at hu
      simp only [List.nil_append, cuts, hu, Bool.not_true, Bool.false_or,
        Bool.and_eq_true] at h
      exact h.1
  | cons a u ih =>
    simp only [List.cons_append, cuts, Bool.and_eq_true] at h
    exact ih h.2 hu

end Trie

/-- The three residual rules and the two forbidden terminal conditions. -/
structure Closed (X R : List W) : Prop where
  codeNonempty : [] ∉ X
  residualNonempty : [] ∉ R
  disjoint : ∀ w ∈ X, w ∉ R
  base : ∀ u v : W, u ∈ X → u ++ v ∈ X → v ≠ [] → v ∈ R
  left : ∀ u v : W, u ∈ R → u ++ v ∈ X → v ≠ [] → v ∈ R
  right : ∀ u v : W, u ∈ X → u ++ v ∈ R → v ≠ [] → v ∈ R

variable {X R : List W}

/-- No residual can be cancelled by completing the two partial decodings.
One codeword disappears at each step, possibly exchanging the two sides. -/
theorem Closed.no_match (h : Closed X R) (n : ℕ) (L K : List W) (r : W)
    (hn : L.length + K.length ≤ n) (hL : ∀ x ∈ L, x ∈ X) (hK : ∀ x ∈ K, x ∈ X)
    (hr : r ∈ R) (e : L.flatten = r ++ K.flatten) : False := by
  induction n generalizing L K r with
  | zero =>
    have : L = [] := List.length_eq_zero_iff.mp (by omega)
    subst L
    exact h.residualNonempty ((List.append_eq_nil_iff.mp e.symm).1 ▸ hr)
  | succ n ih =>
    cases L with
    | nil => exact h.residualNonempty ((List.append_eq_nil_iff.mp e.symm).1 ▸ hr)
    | cons x L =>
      have hx := hL x (.head ..)
      have ht : ∀ y ∈ L, y ∈ X := fun y hy => hL y (.tail _ hy)
      rw [List.length_cons] at hn
      rw [List.flatten_cons] at e
      rcases List.append_eq_append_iff.mp e with ⟨v, rfl, eq⟩ | ⟨v, rfl, eq⟩
      · have hv : v ≠ [] := by
          rintro rfl
          exact h.disjoint _ hx (by simpa using hr)
        exact ih L K v (by omega) ht hK (h.right x v hx hr hv) eq
      · have hv : v ≠ [] := by
          rintro rfl
          exact h.disjoint _ (by simpa using hx) hr
        exact ih K L v (by omega) hK ht (h.left r v hr hx hv) eq

theorem Closed.uniquelyDecodable (h : Closed X R) :
    InformationTheory.IsUniquelyDecodable (X.toFinset : Set W) := by
  intro L K hL hK e
  simp only [Finset.mem_coe, List.mem_toFinset] at hL hK
  induction L generalizing K with
  | nil =>
    cases K with
    | nil => rfl
    | cons y K =>
      have hy := hK y (.head ..)
      exact (h.codeNonempty ((List.append_eq_nil_iff.mp e.symm).1 ▸ hy)).elim
  | cons x L ih =>
    have hx := hL x (.head ..)
    have ht : ∀ z ∈ L, z ∈ X := fun z hz => hL z (.tail _ hz)
    cases K with
    | nil => exact (h.codeNonempty ((List.append_eq_nil_iff.mp e).1 ▸ hx)).elim
    | cons y K =>
      have hy := hK y (.head ..)
      have hs : ∀ z ∈ K, z ∈ X := fun z hz => hK z (.tail _ hz)
      simp only [List.flatten_cons] at e
      by_cases hxy : x = y
      · subst y
        exact congrArg (List.cons x) (ih K (List.append_cancel_left e) ht hs)
      rcases List.append_eq_append_iff.mp e with ⟨v, rfl, eq⟩ | ⟨v, rfl, eq⟩
      · have hv : v ≠ [] := by rintro rfl; simp at hxy
        exact (h.no_match _ L K v le_rfl ht hs (h.base x v hx hy hv) eq).elim
      · have hv : v ≠ [] := by rintro rfl; simp at hxy
        exact (h.no_match _ K L v le_rfl hs ht (h.base y v hy hx hv) eq).elim

end SardinasPatterson

open SardinasPatterson

/-- Check the finite Sardinas–Patterson invariant on forward words. -/
def checkUD (X R : List W) : Bool :=
  let x := Trie.build X
  let r := Trie.build R
  !x.hit [] && !r.hit [] &&
    X.all (fun w => !r.hit w && r.cuts x w && r.cuts r w) &&
    R.all (r.cuts x)

/-- Every accepted certificate proves unique decipherability for lists of
arbitrary length. -/
theorem checkUD_sound {X R : List W} (h : checkUD X R = true) :
    InformationTheory.IsUniquelyDecodable (X.toFinset : Set W) := by
  simp only [checkUD, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨hx, hr⟩, hX⟩, hR⟩ := h
  apply Closed.uniquelyDecodable (R := R)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Trie.hit_build, hx]; decide
  · rw [← Trie.hit_build, hr]; decide
  · intro w hw
    rw [← Trie.hit_build, (hX w hw).1.1]; decide
  · intro u v hu huv hv
    exact (Trie.hit_build R v).mp
      (Trie.cuts_sound (hX _ huv).1.2 ((Trie.hit_build X u).mpr hu) hv)
  · intro u v hu huv hv
    exact (Trie.hit_build R v).mp
      (Trie.cuts_sound (hX _ huv).2 ((Trie.hit_build R u).mpr hu) hv)
  · intro u v hu huv hv
    exact (Trie.hit_build R v).mp
      (Trie.cuts_sound (hR _ huv) ((Trie.hit_build X u).mpr hu) hv)

end ThreeBinary
