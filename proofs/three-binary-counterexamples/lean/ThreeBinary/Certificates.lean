module

public import ThreeBinary.Construction
public import ThreeBinary.Decoding
public import ThreeBinary.Maximal
public import ThreeBinary.Prefix

/-! # Finite certificates for the three codes

A short list of prefixes suffices to describe each residual set. The choices
need no correctness assumption. The kernel checks all three closure rules,
disjointness and exclusion of the empty word on the resulting lists. -/

@[expose] public section

namespace ThreeBinary

def afterPrefix : Poly → W → Poly
  | P, [] => P
  | .zero, _ :: _ => .zero
  | .node _ a _, false :: w => afterPrefix a w
  | .node _ _ b, true :: w => afterPrefix b w

/-- Nonempty tails of codewords after removing one of the indicated prefixes.
Addition collects overlapping subtrees, and `support` removes multiplicities. -/
def residuals (M : Poly) (heads : List String) : List W :=
  let tree := heads.foldr (fun s P => afterPrefix M (s.toList.map (· == 'b')) + P) .zero
  match tree with
  | .zero => []
  | .node _ a b => (Poly.node 0 a b).support

def R₁ := residuals M₁ ["aa", "aabaa", "baa"]
def R₂ := residuals M₂ ["baa", "baaa", "baaabaa", "baaabaaabaa", "aa"]
def R₃ := residuals M₃ ["bb", "bbba", "ba", "bbbaabaaba", "bbbaabaa"]

set_option maxHeartbeats 10000000 in
theorem check₁ : checkUD X₁ R₁ = true := by decide +kernel

set_option maxHeartbeats 10000000 in
theorem check₂ : checkUD X₂ R₂ = true := by decide +kernel

set_option maxHeartbeats 10000000 in
theorem check₃ : checkUD X₃ R₃ = true := by decide +kernel

/-- Size, exact maximum length, Kraft numerator and the excess of one
over the number of available words of the target composition. -/
def Counts (X : List W) (d i j : ℕ) : Prop :=
  X.length = 253 ∧ (X.map List.length).max? = some d ∧
  (X.map (fun w => 2 ^ (d - w.length))).sum = (2 : ℕ) ^ d ∧
  (X.map (slots i j)).sum = Nat.choose (i+j) i + 1

theorem counts₁ : Counts X₁ 22 5 6 := by unfold Counts; decide +kernel
theorem counts₂ : Counts X₂ 24 6 7 := by unfold Counts; decide +kernel
theorem counts₃ : Counts X₃ 24 5 5 := by unfold Counts; decide +kernel

/-- From checked finite data to the full mathematical predicates. -/
theorem of_certificates {X R : List W} {d i j : ℕ} (nd : X.Nodup)
    (ud : checkUD X R = true) (c : Counts X d i j) : Counterexample X.toFinset := by
  obtain ⟨size, len, kraft, excess⟩ := c
  refine ⟨(List.toFinset_card_of_nodup nd).trans size, ?_, ?_⟩
  · apply maximal_of_weight (checkUD_sound ud) d
    · intro w hw
      exact (List.max?_eq_some_iff.mp len).2 w.length
        (List.mem_map.mpr ⟨w, List.mem_toFinset.mp hw, rfl⟩)
    · rw [List.sum_toFinset _ nd]
      exact kraft
  · intro h
    have le := prefix_bound h i j
    rw [List.sum_toFinset _ nd, excess] at le
    exact (Nat.not_succ_le_self _) le

end ThreeBinary
