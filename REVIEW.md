# Questions for a mathematical reviewer

Read `Challenge.lean` first, independently of the proofs. Each entry below
records what the local checks address and what still needs mathematical
judgment. No outside reviewer has signed off on this package.

| Question | Local evidence and point to inspect |
| --- | --- |
| Does the density refer to the original lcm? | Lemma 4 averages over all translations of the target. Empty pullbacks are allowed. `SieveCompression`, `SieveMain` and `OddCover.compressed_density` use increasing prime order, not sorted exponents. |
| Can a retained tree depend on earlier choices? | In Lemma 5 compress the test subset inside each fibre. Fixing the compressed suffix leaves the earlier condition unchanged or empty. The bound uses constant child counts, not common child labels. |
| Which triples are quantified over? | Proposition 8 concerns the triple of the actual configuration. Section 5 minimizes over all admissible triples. The subset-size vertex argument is not an endpoint rule for the triples. For each new depth the anchor is shared before maximization. |
| Why do the arithmetic paths differ? | `SieveRetest` changes parameters or exposure order; `SieveFive` reduces 21 cases to five; `SieveFirst` and `SieveBound` finish those. Python checks all triples for all 24 cases by two optimizations. The limiting numerical example belongs only to the Python trace. |
| Is trimming legitimate? | In Section 6 the excess after trimming is bounded by the full-set excess at the raised threshold plus a term charged only to retained points. Inspect the shared depth-one right-branch saving, including the `(R-r)` slack in Lemma 10. Compare `OddSieve.Fused.dichotomy` in `SieveFused.lean`. |
| Is the suffix unaltered? | `SieveSevenTail` and `SieveOrdered` compress only the first seven primes. The suffix includes full powers, is coprime to the core, and may be 1. Equality in the budget test is admitted. Corollary 11 bounds both remaining geometric sums by 59/58. |
| Does the exchange prove the original rank is at least nine? | No. Check `SieveExchange`, `SieveSpread` and `SieveEight`. The new prime replaces one top digit and increases the rank; the excluded period is B_8 alone. Termination uses weight minus rank. |
| Is the reverse implication at fixed weight exact? | `OddCover.fixed_weight` uses every divisor greater than one, including the period itself. The lcm equality and `period_weight` then give weight exactly m. For m below nine the candidate list is empty. |
| Is the result new? | The IEadCa1 draft reports a larger period exclusion. Its weighted bounds may have stronger density consequences after normalization. No priority claim is made. Check the literature again before release. |

## Review log

29 December 2026: internal AI review prompted clarifications of
the reverse induction, triple quantifiers, the heavy-case savings and exact
lcm. The fixed-weight equivalence and the nine-prime consequence were added
to the checked interface. The arithmetic comparison checks the worked table.
No external reports or replies have been received.

For future feedback record the source revision, the precise statement or
line at issue, the objection, any change and its verification, and whether
the reviewer considers it resolved. Do not treat a passing build as a
response to a question about the adequacy of the definitions.
