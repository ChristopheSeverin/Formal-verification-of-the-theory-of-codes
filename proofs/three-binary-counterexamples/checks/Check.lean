module

meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command
import ThreeBinary

open ThreeBinary

#print ThreeBinary.W
#print ThreeBinary.composition
#print ThreeBinary.IsCommutativelyPrefix
#print ThreeWordCodes.IsMaximalCode
#print ThreeBinary.Counterexample
#check three_binary_counterexamples
#check not_all_commutatively_prefix
#check expansions_exact
#check checkUD_sound
#check maximal_of_weight
#check prefix_bound
#check counts₁
#check counts₂
#check counts₃
#print axioms ThreeBinary.three_binary_counterexamples

-- Restate the conclusion without the bundled predicate, and test the negation
-- of the conjecture using the binary alphabet itself.
example : ∃ X Y Z : Finset (List Bool), X ≠ Y ∧ X ≠ Z ∧ Y ≠ Z ∧
    ∀ C ∈ [X, Y, Z], C.card = 253 ∧ ThreeWordCodes.IsMaximalCode (C : Set W) ∧
      ¬ IsCommutativelyPrefix (C : Set W) := by
  obtain ⟨X, Y, Z, xy, xz, yz, x, y, z⟩ := three_binary_counterexamples
  refine ⟨X, Y, Z, xy, xz, yz, fun C h => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact x
  · exact y
  · exact z

example : ¬ ∀ X : Finset (List Bool), ThreeWordCodes.IsMaximalCode (X : Set W) →
    IsCommutativelyPrefix (X : Set W) := not_all_commutatively_prefix

-- Audit the theorem and the separate guarantees about the polynomial representation.
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ThreeBinary.three_binary_counterexamples,
      ``ThreeBinary.not_all_commutatively_prefix, ``ThreeBinary.first, ``ThreeBinary.second,
      ``ThreeBinary.third, ``ThreeBinary.distinct, ``ThreeBinary.expansions_exact,
      ``ThreeBinary.Poly.coeff_add, ``ThreeBinary.Poly.coeff_sub, ``ThreeBinary.Poly.coeff_mul,
      ``ThreeBinary.checkUD_sound, ``ThreeBinary.maximal_of_weight, ``ThreeBinary.prefix_bound] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom in {decl}: {ax}"
