module

meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command
import CodeCompletion

open CodeCompletion

-- Expose the quantifiers and check the promised problem independently.
#print CodeCompletion.Statement
#print CodeCompletion.DecidesOnCodes
#print CodeCompletion.Completable
#print ThreeWordCodes.IsMaximalCode
#print CodeCompletion.IsCode
#check CodeCompletion.finite_maximal_completion_undecidable
#print axioms CodeCompletion.finite_maximal_completion_undecidable
#check CodeCompletion.no_negative_on_codes
#print axioms CodeCompletion.no_negative_on_codes
#check CodeCompletion.completable_iff_halts
#print axioms CodeCompletion.completable_iff_halts
#check GraphCode.Network.complete
#check GraphCode.assembly
#print axioms CodeCompletion.GraphCode.assembly

-- Unfold the promise and spell out the existence of the finite supercode.
example (A : Type) [Fintype A] [Nontrivial A] [Primcodable A] :
    ¬ ∃ d : List (List A) →. Bool, Partrec d ∧
      ∀ X, IsCode X →
        let p := ∃ M : Finset (List A), (∀ w ∈ X, w ∈ M) ∧
          ThreeWordCodes.IsMaximalCode (M : Set (List A))
        (true ∈ d X ↔ p) ∧ (false ∈ d X ↔ ¬p) :=
  finite_maximal_completion_undecidable A

example : ¬ DecidesOnCodes Bool := finite_maximal_completion_undecidable Bool

#print CodeCompletion.Feasible
#check code_computable
#check Clock.Post.cyclic_iff_halts
#check masked_systems_undecidable
#check table_undecidable
#check Clock.Post.table_iff_halts
#check Clock.Post.Effective.matrix_prim
#check Clock.Post.Effective.no_negative_on_wellFormed
#check Clock.Post.Effective.undecidable
#check Clock.Post.Effective.instructions_prim
#check Clock.Post.Effective.instructions_iff
#check Clock.Post.Effective.special_instructions
#check Clock.Post.Effective.instructions_undecidable
#print axioms CodeCompletion.Clock.Post.Effective.instructions_undecidable
#check Reading.Graph.solves_of_required
#check Diagram.solves_of_completion
#check Clock.Post.Effective.Links.halts_of_rectangles
#check Clock.Post.Effective.Links.compiled_prim
#check Clock.Post.Effective.Links.possible_iff
#check Clock.Post.Effective.Links.special_iff
#check Clock.Post.Effective.Links.rectangles_undecidable
#check Clock.Post.Effective.Links.special_undecidable
#check Clock.Post.Effective.Links.Layout.compiled_expanded
#check Clock.Post.Effective.Links.Layout.represents_left
#check Clock.Post.Effective.Links.Layout.represents_right
#check Grid.Replicate.Ordered.ordered_plan
#check Lift.Cycle.Numbering.positive
#check Lift.Cycle.Numbering.labelled
#print axioms CodeCompletion.Clock.Post.Effective.Links.rectangles_undecidable
#check Realization.exists_graph
#check Realization.halts_of_completion
#print axioms CodeCompletion.Realization.halts_of_completion
#check Grid.extract
#check Grid.Data.forced_zero
#check Lift.lifting
#check statement_of_diagrams
#check GraphCode.prescriptions
#check instance_prim
#check halts_of_completable
#print axioms CodeCompletion.instance_prim
#print axioms CodeCompletion.halts_of_completable
#check statement_of_build
#print axioms CodeCompletion.statement_of_build
#check Lift.Connector.coefficient
#check Lift.Cycle.Numbering.Selector.coefficient
#check GraphCode.Sheet.balanced
#check GraphCode.Sheet.contacts
#check GraphCode.Sheet.pin
#check GraphCode.SideAgreement.crossing_support
#check GraphCode.Tables.generators
#check GraphCode.bound_generators
#check GraphCode.build_of_assembly
#check statement_of_assembly
#print axioms CodeCompletion.statement_of_assembly
#print CodeCompletion.GraphCode.Assembly
#print CodeCompletion.Lift.Factors
#print CodeCompletion.Diagram.Build
#print CodeCompletion.Diagram.Factors
#print axioms CodeCompletion.masked_systems_undecidable
#print axioms CodeCompletion.statement_of_diagrams

-- Check the unconditional undecidability result without the abbreviation.
example : ¬ ComputablePred (fun m : ℕ =>
    ∃ (i j : ℕ) (_ : NeZero i) (_ : NeZero j),
      Nonempty (Clock.System (Fin i) (Fin j) (Clock.Post.rule
        SubalgebraFreeness.Universal.machine (SubalgebraFreeness.Universal.input m)))) :=
  masked_systems_undecidable

-- Restate the alphabet transfer with no assumption of positive factorization.
example {A : Type} [Fintype A] [Nontrivial A] {a b : A} (h : a ≠ b)
    {X : Instance Bool} (one : [true] ∈ X) :
    Completable (X.map (List.map (binaryLetters a b))) ↔ Completable X :=
  rename_iff one (binaryLetters_injective h)

-- Inspect all public declarations in this namespace and reject new public axioms.
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← Lean.getEnv
  let mut count : Nat := 0
  for (name, _) in env.constants do
    if (`CodeCompletion).isPrefixOf name then
      count := count + 1
      for ax in ← Lean.collectAxioms name do
        unless allowed.contains ax do
          throwError "Unexpected axiom in {name}: {ax}"
  if count == 0 then throwError "No declarations audited"
  Lean.logInfo m!"Audited {count} declarations in CodeCompletion"
