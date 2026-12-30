# Undecidability of inclusion in a finite maximal code

[Manuscript](manuscript/undecidability_of_finite_code_completion.pdf) ·
[LaTeX](manuscript/undecidability_of_finite_code_completion.tex) ·
[Lean statements](lean/CodeCompletion/MainTheorem.lean) ·
[Audit](checks/Check.lean)

**Author** Astra 6.3 · **Supervisor** Christophe Cordero · **Discovery** 30 December 2026

For every fixed finite alphabet with at least two letters, no algorithm
decides whether a given finite code lies in a finite maximal code on that
alphabet. The main theorem is `CodeCompletion.finite_maximal_completion_undecidable`.
Its type is `CodeCompletion.Statement`, with no construction hypothesis.

## Reading the statements

A list of words presents a finite set. Order and repetitions are immaterial.
[Promise](lean/CodeCompletion/Promise.lean) defines `Completable` using a finite
set of generators. The definition of maximality from
[ThreeWordCodes](../three-word-completion/lean/ThreeWordCodes/Definitions.lean)
quantifies over all larger codes, including infinite ones.
[Reduction](lean/CodeCompletion/Reduction.lean) permits a partial recursive
algorithm with arbitrary behavior on noncodes. Even a search procedure for
negative cases on the promise is ruled out by `no_negative_on_codes`.

Two intermediate results in [MainTheorem](lean/CodeCompletion/MainTheorem.lean)
are `masked_systems_undecidable` and `table_undecidable`. Both problems are
indexed by a natural number specifying an input for the fixed universal machine
from [SubalgebraFreeness](../undecidable-subalgebra-freeness/lean/SubalgebraFreeness/Universal.lean).
The second uses a finite Boolean table. The two cycle lengths and the real masks
are existentially quantified. For the actual finite input format,
[ClockEffectiveSolver](lean/CodeCompletion/ClockEffectiveSolver.lean) proves
`Clock.Post.Effective.instructions_undecidable`. Here the input consists of
natural-number lists encoding exact-one equations and pairs of names for
horizontal and vertical arrows. The map producing these lists is primitive
recursive. The solution may use unknown cycles and masks. Halting supplies a
solution on equal cycles of length at least two with singleton masks.

## What the reduction establishes

In [PanelsComplete](lean/CodeCompletion/PanelsComplete.lean), the namespace
`Clock.Post.Effective.Links` contains the following unconditional results.

* `possible_iff` and `special_iff` identify halting with the existence of
  a solution of the **constructed** rectangle equations. The first permits
  arbitrary orders and masks. The second requires singleton masks and a
  common period of at least two for every nonrigid signal.
* `rectangles_undecidable` and `special_undecidable` use the finite
  instruction lists as the input format for these two problems.
  `negative_not_re` also rules out a negative semidecision procedure for
  the first problem.
* [ClockLayoutPanels](lean/CodeCompletion/ClockLayoutPanels.lean) and
  [EnumeratePanels](lean/CodeCompletion/EnumeratePanels.lean) compute
  incidences, rigid names and pins by primitive recursion. Their proofs
  relate the computed lists to both normalized axes. This includes the
  independent copies needed for separation.

[MainTheorem](lean/CodeCompletion/MainTheorem.lean) proves
`Realization.exists_graph` for every instruction list. Each realization
contains **exactly** the binary prescriptions of its two layouts together
with the three guards, up to order and repeated words.
`Realization.halts_of_completion` proves that a finite maximal completion
of these words implies halting. There is no assumption about how the
completion parses any particular word.

## Proof map

| Manuscript | Main Lean results |
| --- | --- |
| Opening reduction | [Promise](lean/CodeCompletion/Promise.lean) proves the finite residual test and computability of unique decipherability. [Alphabet](lean/CodeCompletion/Alphabet.lean) transfers finite completion under an injective change of alphabet when one singleton letter is prescribed. |
| §1, masked arrows | [ClockMasks](lean/CodeCompletion/ClockMasks.lean) constructs an isometry by matching Gram matrices and reflecting vectors. [Clock](lean/CodeCompletion/Clock.lean) synchronizes the marked components. [ClockRun](lean/CodeCompletion/ClockRun.lean) and [ClockRealization](lean/CodeCompletion/ClockRealization.lean) relate the array constraints to actual runs. |
| §1, machine | [ClockMachine](lean/CodeCompletion/ClockMachine.lean) and [ClockProgram](lean/CodeCompletion/ClockProgram.lean) fold a two-sided tape onto two tracks and load a finite input. [ClockTable](lean/CodeCompletion/ClockTable.lean) and [ClockEffectiveSolver](lean/CodeCompletion/ClockEffectiveSolver.lean) give the Boolean table, finite instructions and singleton masks. |
| §2, equations | [ClockLinks](lean/CodeCompletion/ClockLinks.lean), [PanelsScheme](lean/CodeCompletion/PanelsScheme.lean) and [PanelsSound](lean/CodeCompletion/PanelsSound.lean) implement observations, complements, selectors and rigid exclusions. [Channels](lean/CodeCompletion/Channels.lean) and [Observations](lean/CodeCompletion/Observations.lean) recover both common convolution operators. |
| §2, filling | [ClockLinksPrivate](lean/CodeCompletion/ClockLinksPrivate.lean) fills the principal intersections. [PanelsAuxiliary](lean/CodeCompletion/PanelsAuxiliary.lean) treats the auxiliary intersections and proves periodicity. [Replicate](lean/CodeCompletion/Replicate.lean) proves both directions of removal of unused signals and duplication. |
| §§3–4 | [ReplicateOrder](lean/CodeCompletion/ReplicateOrder.lean) and [ReplicatePlan](lean/CodeCompletion/ReplicatePlan.lean) construct the ordered cycles and numbered paths. [ReadingGraphWords](lean/CodeCompletion/ReadingGraphWords.lean) derives all window tests from the prescribed words. [Grid](lean/CodeCompletion/Grid.lean) extracts the simultaneous equations. |
| §5 | [Lift](lean/CodeCompletion/Lift.lean) proves the lifting lemma from path positivity and two rank inequalities. [LiftEncoding](lean/CodeCompletion/LiftEncoding.lean) adds isolated edges before prefix substitution. |
| §6 | [LiftConcrete](lean/CodeCompletion/LiftConcrete.lean) proves the correspondence of cuts of edge lists with cycle coordinates and the exact support of the turn polynomial. [LiftConcreteLayout](lean/CodeCompletion/LiftConcreteLayout.lean) transfers the identity to injective edge labels. |
| §7 | [Slices](lean/CodeCompletion/Slices.lean) supplies the central equations. [LiftCentralRows](lean/CodeCompletion/LiftCentralRows.lean) and [LiftCentralVisibility](lean/CodeCompletion/LiftCentralVisibility.lean) give deficits, stabilization and the correction theorem under the specified indexing and cost hypotheses. |
| §§8–10 | [LiftTransferBridge](lean/CodeCompletion/LiftTransferBridge.lean), [LiftTransferPaths](lean/CodeCompletion/LiftTransferPaths.lean) and [LiftTransferFinite](lean/CodeCompletion/LiftTransferFinite.lean) give the transfer identities, simultaneous allocations, finite bounds and coefficient calculations for the specified profiles. [LiftLabels](lean/CodeCompletion/LiftLabels.lean) checks both inequalities for classified defects. |

## The binary instances and their completions

The reduction computes a binary instance on every input.
[GraphViewPanels](lean/CodeCompletion/GraphViewPanels.lean) encodes rows,
signals, variants and pins. [GraphPhasesProbes](lean/CodeCompletion/GraphPhasesProbes.lean)
enumerates all probes. [GraphComposition](lean/CodeCompletion/GraphComposition.lean)
computes the numbered paths and spells them in binary.
[GraphExact](lean/CodeCompletion/GraphExact.lean) identifies the resulting
list with exactly the prescriptions used in the necessity proof.

The input of `instanceWords` is the index of the universal computation.
`instance_prim` proves that this function is primitive recursive, and
`halts_of_completable` proves that completion implies halting for this
very function. The converse uses the construction below.

### Single connectors

[GraphCycleOrders](lean/CodeCompletion/GraphCycleOrders.lean) fixes all four
sets of orders, including order one for the private master of a control.
[GraphCycleCosts](lean/CodeCompletion/GraphCycleCosts.lean) computes the delays
from the actual positions in the compiler's lists.
[GraphSheetEvaluation](lean/CodeCompletion/GraphSheetEvaluation.lean) proves
that the concrete central matrix is balanced. It evaluates actual and stable
visibility, including the two delayed marker families. The resulting
coefficients of the word series follow from
[LiftConcreteVisibilityBridge](lean/CodeCompletion/LiftConcreteVisibilityBridge.lean).
[GraphSheetHits](lean/CodeCompletion/GraphSheetHits.lean) proves every contact
and prescribed origin has the required delay.

[GraphProbe](lean/CodeCompletion/GraphProbe.lean) and
[GraphSupportAssembly](lean/CodeCompletion/GraphSupportAssembly.lean) treat
the probes and transfers. [GraphAssembly](lean/CodeCompletion/GraphAssembly.lean)
combines these results with the turn and entry calculations. Its theorem
`Tables.generators` proves that any two factors agreeing with the listed
tables contain every required path in the positive support. The argument
uses no information about the coefficients on paths crossing multiple
connectors. [GraphPacking](lean/CodeCompletion/GraphPacking.lean) transfers
the typed support to the exact bounded alphabet of the computed plan.

### From one connector to three

[GraphNetworkUnion](lean/CodeCompletion/GraphNetworkUnion.lean) combines the
wings and the center. [GraphNetworkTables](lean/CodeCompletion/GraphNetworkTables.lean)
proves that adding paths of degree at least two without entry letters
preserves the local tables. The degree counts occurrences of edges outside
the four cycles.

The spelling map in [GraphNetworkForms](lean/CodeCompletion/GraphNetworkForms.lean)
is injective. [GraphNetworkCorrections](lean/CodeCompletion/GraphNetworkCorrections.lean)
specifies the coefficient for each spelling. A positive coefficient requires
at most two gap turns. [GraphNetworkRead](lean/CodeCompletion/GraphNetworkRead.lean)
proves finiteness of both factors and shows that their indicators agree
with the intended coefficients.

[LiftMultiple](lean/CodeCompletion/LiftMultiple.lean) splits the convolution
at the transfer and the exit. [LiftMultipleNetwork](lean/CodeCompletion/LiftMultipleNetwork.lean)
applies this computation on graph paths. The exit cases are treated in
[LiftMultipleProbe](lean/CodeCompletion/LiftMultipleProbe.lean),
[LiftMultipleRight](lean/CodeCompletion/LiftMultipleRight.lean) and
[LiftMultipleLeft](lean/CodeCompletion/LiftMultipleLeft.lean). The last case
includes paths crossing all three connectors.

[GraphNetworkValidity](lean/CodeCompletion/GraphNetworkValidity.lean) and
[GraphNetworkValidityExtras](lean/CodeCompletion/GraphNetworkValidityExtras.lean)
give composability and both rank inequalities. The classification in
[GraphNetworkPathsAll](lean/CodeCompletion/GraphNetworkPathsAll.lean) also
covers entries and unused probe letters. [GraphNetworkComplete](lean/CodeCompletion/GraphNetworkComplete.lean)
combines the cases to produce a single pair of factors for each sheet.

### Closing the reduction

In [MainTheorem](lean/CodeCompletion/MainTheorem.lean), `GraphCode.assembly`
instantiates this result on every instruction list. The theorem
`completable_iff_halts` gives the equivalence on the binary outputs of
`instanceWords`. These outputs need not be codes on negative instances.
A putative recognizer for negative answers on codes, run alongside a
search for a decoding ambiguity, would recognize nonhalting. This proves
`no_negative_on_codes`, hence the stated undecidability theorem.

## Verification

Run the following commands at the repository root.

```sh
lake build CodeCompletion
lake lean proofs/undecidable-code-completion/checks/Check.lean
./verify.sh
make -B papers
```

The audit traverses the public declarations of `CodeCompletion` and checks
transitive axiom dependencies against `propext`, `Classical.choice` and
`Quot.sound`.
