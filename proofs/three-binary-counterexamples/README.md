# Three binary counterexamples to the commutative prefix conjecture

There exist three pairwise distinct finite maximal codes over $\{a,b\}$ with 253 words each. None admits a bijection onto a prefix code preserving the number of occurrences of each letter in each word.

Manuscript by Astra 6.3, supervised by Christophe Cordero. Date of discovery 26 December 2026. [PDF](manuscript/three_binary_counterexamples.pdf) · [LaTeX source](manuscript/three_binary_counterexamples.tex)

## Lean statement

[Definitions](lean/ThreeBinary/Definitions.lean) · [Main theorem](lean/ThreeBinary/MainTheorem.lean)

```lean
import ThreeBinary

open ThreeBinary

example : ∃ X Y Z : Finset W, X ≠ Y ∧ X ≠ Z ∧ Y ≠ Z ∧
    Counterexample X ∧ Counterexample Y ∧ Counterexample Z :=
  three_binary_counterexamples

example : ¬ ∀ X : Finset W, ThreeWordCodes.IsMaximalCode (X : Set W) →
    IsCommutativelyPrefix (X : Set W) :=
  not_all_commutatively_prefix
```

A word `W` is a list of Booleans with $a$ represented by `false` and $b$ by `true`. The predicate `Counterexample X` asserts that $X$ has cardinality 253, is a maximal code and is not commutatively prefix. The [definition of maximality](../three-word-completion/lean/ThreeWordCodes/Definitions.lean) uses Mathlib's `InformationTheory.IsUniquelyDecodable` and quantifies over all extensions on the same alphabet, including infinite ones. The proposed prefix code may be any prefix-free set of nonempty binary words. The bijection must preserve both coordinates of the composition.

## The three witnesses

For a target composition $(i,j)$, a word with $p$ letters $a$ and $q$ letters $b$ has $\binom{i-p+j-q}{i-p}$ possible suffixes completing it to the target, with zero possibilities if $p>i$ or $q>j$. A prefix rearrangement would give a distinct word for every pair of a codeword and such a suffix. There are only $\binom{i+j}{i}$ words available. In every row the excess is one, giving the coefficient $-1$ in equation (2).

| Code | Parameters in (3) | Maximum length | Target | Pairs | Available words |
| --- | --- | ---: | ---: | ---: | ---: |
| `X₁` | $W=aa\,t$ | 22 | $(5,6)$ | 463 | 462 |
| `X₂` | $W=ta\,t$ | 24 | $(6,7)$ | 1717 | 1716 |
| `X₃` | $W=U+V$ | 24 | $(5,5)$ | 253 | 252 |

The word $aabaa$ belongs to the first code and is absent from the second. Both contain $bbb$, which is absent from the third.

## From the manuscript to Lean

Lean evaluates the manuscript's signed polynomials. For unique decipherability and maximality it uses finite certificates for the three supports. The general signed-factor criterion on page 1 is not needed in this formal proof.

| Step | Lean declarations |
| --- | --- |
| Store integer coefficients at the nodes of a binary tree. Prove the product formula by summing over all cuts of each word. Enumerate the support without duplicates. | [`Poly.coeff_mul`, `Poly.mem_support`, `Poly.nodup_support`](lean/ThreeBinary/Polynomial.lean) |
| Substitute the factors in (1) and (3). Prove for every word that each coefficient is the indicator of membership in the corresponding list. | [`common`, `M₁`, `M₂`, `M₃`, `expansions_exact`](lean/ThreeBinary/Construction.lean) |
| Check a Sardinas–Patterson residual set disjoint from the code. Induction on the number of remaining codewords rules out an ambiguity of any length. | [`SardinasPatterson.Closed.no_match`, `checkUD_sound`](lean/ThreeBinary/Decoding.lean) |
| Clear the denominator $2^d$ of the Kraft sum using the maximum length $d$. Adding a word would violate the Kraft–McMillan inequality. | [`maximal_of_weight`](lean/ThreeBinary/Maximal.lean) |
| Count the words of a fixed composition by their first letter. Use injectivity of concatenation with a prefix code to bound the number of pairs. | [`slots`, `prefix_bound`](lean/ThreeBinary/Prefix.lean) |
| Construct the residual sets by removing selected prefixes. Check the closure rules, cardinalities, lengths, Kraft sums and excesses by kernel reduction. | [`check₁`–`check₃`, `counts₁`–`counts₃`, `of_certificates`](lean/ThreeBinary/Certificates.lean) |
| Separate the three sets and obtain the existential theorem and the negation of the conjecture. | [`distinct`, `three_binary_counterexamples`, `not_all_commutatively_prefix`](lean/ThreeBinary/MainTheorem.lean) |

To inspect the words, run this snippet in a Lean file after building the library.

```lean
import ThreeBinary
open ThreeBinary

#eval [X₁, X₂, X₃].map fun xs =>
  xs.map fun w => String.ofList (w.map fun c => if c then 'b' else 'a')
```

## Verification

Run `./verify.sh` from the repository root to build the collection, execute the [axiom audit](checks/Check.lean) and replay the proof modules through the Lean kernel. The finite computations use `decide +kernel`. The audit permits only `propext`, `Classical.choice` and `Quot.sound`.

To check the theorem, its corollary and the polynomial guarantees with the independent Nanoda kernel, run the following from the repository root.

```sh
lake build ThreeBinary
mkdir -p build
lake env leanexport ThreeBinary.MainTheorem -- \
  ThreeBinary.three_binary_counterexamples ThreeBinary.expansions_exact \
  ThreeBinary.Poly.coeff_mul ThreeBinary.not_all_commutatively_prefix \
  > build/three-binary-counterexamples.ndjson
lake env nanoda_bin proofs/three-binary-counterexamples/checks/nanoda.json
```

The LaTeX source was reconstructed from the supplied PDF. It builds with the collection's standard pdfLaTeX command. XeLaTeX with Lato installed also reproduces the original heading font.
