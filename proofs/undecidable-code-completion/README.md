# Undecidability of inclusion in a finite maximal code

[Manuscript](manuscript/undecidability_of_finite_code_completion.pdf) ·
[LaTeX](manuscript/undecidability_of_finite_code_completion.tex) ·
[Lean statements](lean/CodeCompletion/MainTheorem.lean) ·
[Audit](checks/Check.lean)

**Author** Astra 6.3 · **Supervisor** Christophe Cordero · **Discovery** 30 December 2026

**Status — partial formalization.** The manuscript claims that for every fixed
finite alphabet with at least two letters, no algorithm decides whether a given
finite code lies in a finite maximal code on that alphabet. The Lean target is
`CodeCompletion.Statement`. There is currently no unconditional proof of this
target in this entry.

## Reading the statements

A list of words presents a finite set. Order and repetitions are immaterial.
[Promise](lean/CodeCompletion/Promise.lean) defines `Completable` using a finite
set of generators. The definition of maximality from
[ThreeWordCodes](../three-word-completion/lean/ThreeWordCodes/Definitions.lean)
quantifies over all larger codes, including infinite ones.
[Reduction](lean/CodeCompletion/Reduction.lean) permits a partial recursive
algorithm with arbitrary behavior on noncodes. Even a search procedure for
negative cases on the promise would lead to a contradiction given the reduction.

Two unconditional results in [MainTheorem](lean/CodeCompletion/MainTheorem.lean)
are `masked_systems_undecidable` and `table_undecidable`. Both problems are
indexed by a natural number specifying an input for the fixed universal machine
from [SubalgebraFreeness](../undecidable-subalgebra-freeness/lean/SubalgebraFreeness/Universal.lean).
The second uses a finite Boolean table. The two cycle lengths and the real masks
are existentially quantified. The input of the undecidability theorem is the
number, so it does not by itself establish the computability of a compiler to
any chosen serialization of finite tables.

## Proof map

| Manuscript | Formal results |
| --- | --- |
| Opening reduction | [Promise](lean/CodeCompletion/Promise.lean) proves soundness and completeness of a finite residual test and computability of unique decipherability. [Alphabet](lean/CodeCompletion/Alphabet.lean) proves invariance of finite completion under an injective change of finite alphabet when one singleton letter is prescribed. |
| §1, masked arrows | [ClockMasks](lean/CodeCompletion/ClockMasks.lean) constructs an isometry by matching Gram matrices and reflecting vectors. [Clock](lean/CodeCompletion/Clock.lean) proves synchronization by iterating the marked components. [ClockRun](lean/CodeCompletion/ClockRun.lean), [ClockSystem](lean/CodeCompletion/ClockSystem.lean) and [ClockRealization](lean/CodeCompletion/ClockRealization.lean) relate the array constraints to actual runs in both directions. |
| §1, machine | [ClockMachine](lean/CodeCompletion/ClockMachine.lean) and [ClockProgram](lean/CodeCompletion/ClockProgram.lean) fold a two-sided tape onto two tracks and load a finite input before the simulation. [ClockFinite](lean/CodeCompletion/ClockFinite.lean) and [ClockTable](lean/CodeCompletion/ClockTable.lean) give the Boolean table, its semantics, and singleton masks for halting runs. |
| §2 | [Rectangles](lean/CodeCompletion/Rectangles.lean) proves the exact-one encoding of truth tables, the private-signal filling criterion and incidence separation. [Grid](lean/CodeCompletion/Grid.lean) proves that a pinned rigid pair forces the other entries to vanish. [Observations](lean/CodeCompletion/Observations.lean) lifts the observations to common periods and proves the convolution identities. |
| §§3–4 | [Encoding](lean/CodeCompletion/Encoding.lean) and [Compiler](lean/CodeCompletion/Compiler.lean) spell numbered paths with the three binary guards. [Reading](lean/CodeCompletion/Reading.lean), [ReadingProbes](lean/CodeCompletion/ReadingProbes.lean) and [ReadingSplice](lean/CodeCompletion/ReadingSplice.lean) treat alignment, probes, contacts, phase exclusions and orders. [ReadingTests](lean/CodeCompletion/ReadingTests.lean), [ReadingRectangle](lean/CodeCompletion/ReadingRectangle.lean) and [Grid](lean/CodeCompletion/Grid.lean) derive the simultaneous integer-indexed equations from explicit local tests. |
| §5 | [Lift](lean/CodeCompletion/Lift.lean) gives finite positive completion from path positivity and two rank inequalities. [LiftEncoding](lean/CodeCompletion/LiftEncoding.lean) adds isolated edges before prefix substitution. |
| §§6–10 | [LiftRoutes](lean/CodeCompletion/LiftRoutes.lean) proves uniqueness in cycle coordinates and the marker delay formulas. [LiftCycle](lean/CodeCompletion/LiftCycle.lean) derives the polynomial identity under an explicit representation hypothesis. [LiftLabels](lean/CodeCompletion/LiftLabels.lean) verifies inequalities for the specified endpoint classes. |

## Remaining construction

The theorem `statement_of_diagrams` displays the outstanding work as hypotheses.
One family of diagrams must meet **all five** conditions simultaneously.

1. Give the graph, phases, transfers, contacts and probes for each input and
   prove that its size and list of numbered prescribed paths are computable.
2. Prove `WordTests` for those paths in every finite maximal completion,
   including the uniform bounds for the entry and central windows.
3. Prove `Decode` by implementing all incidences and recovering the specified
   Boolean wires and common arrows from any grid solution.
4. Prove `Fill` by placing the observations, bits and corrections throughout
   that same grid for the singleton-mask solution.
5. Prove `Build` by constructing finite path factors from a special grid
   solution. This includes the edge-word interpretation of cycle coordinates,
   the central and transfer terms, longer paths, the prescribed generators
   and the classification of every defect.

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
`Quot.sound`. The construction hypotheses are ordinary parameters of
the conditional theorem. A passing audit leaves these parameters to be supplied.
