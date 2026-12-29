# Two-level sieving and weight-preserving reduction for odd distinct coverings

Companion arithmetic for the manuscript. Python 3.10 or newer; tested with
CPython 3.13.0. No packages, input files, network access or random seeds are
required. Use ordinary Python, not `-O` or `-OO`. The logs are examples of
output, never inputs to the calculations.

## Reproduce

From this directory, run either standalone verification, or use `compare.py`
to run both methods and check the traces against each other in memory:

```text
python -B verify.py
python -B dual.py
python -B compare.py
python -B blocks.py
```

Each run must exit with status zero and print `PASS`. The subset check is
slower; it may take several minutes. Both verifiers make all branching and
acceptance decisions using integers. `Fraction` orders exact output ratios.

- `verify.py` enumerates ranks separately. `charges` scales stage costs by
  later branching numbers. `branch_cost` and `anchored_cost` implement the
  depth-allocation recurrence of Section 4.2 of the paper.
- `dual.py` generates primes and exponent profiles separately from the first
  program. `axes` forms histograms by differences of powers. `options` and
  `dual` maximize over the two cardinalities of an excess subset. No search
  or allocation code is imported from `verify.py`.
- `compare.py` checks the profile lists, each ordinary score, the full set
  of triples per exceptional profile, the unrestricted scores and the final
  scores after any refinements. It checks the rank counts, the limiting
  triple, the first-layer caps and all eight rows of the worked example
  against the paper. This is a cross-check, not a third independent proof.
- `blocks.py` separately evaluates the two trimmed initial cases in Section 6,
  the ordered tail test at equality, the loss from increasing core heights,
  the rank-nine inequality and the eight-prime target divisible by the
  eighth standard period. Run it
  in addition to `compare.py`. Its integers bound survivor counts; they are
  not claimed to be the true minima.

## Expected results

For each exceptional profile, a standalone program prints the period, exponent
tuple, minimum returned lower bound, a minimizing `(r, I, J)`, number of
triples, and number of anchor refinements. Rows are not generated in the same
order by the two programs.

| Quantity | Value |
| --- | ---: |
| Period cutoff, exclusive | 2000000000000000 |
| Density denominator | 5000000 |
| Compressed profiles | 12427 |
| Passing the ordinary test | 12403 |
| Requiring the two-level test | 24 |
| Triples checked, including interior values | 80520 |
| Triples requiring shared anchors | 105 |
| Smallest returned ratio | 298881378 / 1421472473796375 |
| Minimizing triple at that period | (81, 31, 31) |

The test is `5000000 * lower_bound > period`, not merely positivity.
The limiting period uses the alternative threshold vector only during the
two-level test. A reported lower bound is not the actual minimum size of the
uncovered set. A negative intermediate value means that a relaxation was
insufficient, not that a cover exists.

## Scope and provenance

These calculations check finite inequalities in Sections 5 and 6. The
Python code does not verify the mathematical reductions or settle the
unbounded Erdos-Selfridge problem. The separate Lean development proves
the stated theorems, not a literal replay of these Python traces. See the
package README and Section 8. The derivation and implementations were
developed with OpenAI Codex. For the digit and
anchor comparisons see Schroeder, doi:10.5281/zenodo.22759614, and MathLab,
Hexagon 2612.01077v1, doi:10.5281/zenodo.25057272.
