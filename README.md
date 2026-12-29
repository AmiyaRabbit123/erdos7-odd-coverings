# Two-level sieving and weight-preserving reduction for odd distinct coverings

PeiFeng Zeng. Partial results on Erdős problem 7, 29 December 2026.
This is not a proof of the unrestricted conjecture. Start with `paper/main.tex`,
`Challenge.lean` (Comparator statements) and `Solution.lean` (proved interface).
No registration, external certification or independent human review is implied.

## Results and conventions

Take any finite family of integer residue classes with distinct odd moduli
greater than one. Let Q be their actual lcm, rho the missed fraction modulo Q,
and Q* the product obtained by moving the prime factors in increasing order
to the first odd primes **without sorting the exponents**. Remove the full
powers of the first seven distinct prime factors of Q, or all if fewer, to
get q. Write T for the sum of 1/d over divisors d > 1 of q. An empty product
is 1. The Lean family may be empty (then Q = 1 and rho = 1).

All names below are in `OddCover`. Lean indices start at 0, so the eighth
prime factor has index 7. The paper starts at 1.

| Declaration | Statement | Paper |
| --- | --- | --- |
| `compressed_density` | Q* <= 2 x 10^15 implies rho > 1/5000000 | Thm. 1 |
| `period_bound` | A cover implies Q > 2 x 10^15 | Thm. 1 |
| `tail_density` | T <= 1/28 implies rho > 1/70000 | Thm. 2 |
| `tail_mass` | A cover implies T > 1/28 | Thm. 2 |
| `nine_density` | Exactly nine prime factors and eighth >= 59 imply rho > 1/70000 | Cor. 11 |
| `weight_preserving` | A cover has a capped replacement of the same weight with max(9, rank) <= K <= weight | Thm. 3 |
| `fixed_weight` | At every weight m a cover exists iff some capped candidate at weight m is coverable | Cor. 14 |
| `standard_periods` | Universal noncoverage iff all standard periods B_K for K >= 9 are noncoverable | Sec. 7 |

Here rank counts distinct primes; weight counts with multiplicity. At rank K
use the first K odd primes, with next prime D. The cap at p is floor((D-1)/p);
B_K uses all caps. A candidate uses any positive exponents up to the caps.
For the reverse direction at fixed weight, the full divisor family includes
the candidate N, so its lcm is N, not a proper divisor. Completing instead
to B_K may change the weight. Exchanging a digit can increase the rank and
numerical period. Excluding B_8 is not a proof for every rank-eight period.
The stronger original-rank result of Schroeder and the larger period bound
reported in the IEadCa1 draft are discussed in Section 1. No record claimed.

## Reproduce from the extracted root

Use the toolchain in `lean-toolchain` (Lean 4.36.0), Git, and Lake. The nine
Git revisions are pinned in `lake-manifest.json`; do not run `lake update`.
Mathlib is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. On a fresh machine
allow network access for dependencies. The optional `lake exe cache get`
can obtain prebuilt Mathlib artifacts. A build without that cache may be slow.
Set `LEAN_NUM_THREADS=2` to match the local run if memory is limited.

```sh
lake env lean --version
lake build Erdos7 Solution Specification Challenge
lake env lean -DwarningAsError=true checks/Match.lean
lake env lean -DwarningAsError=true checks/Headlines.lean
lake env lean -DwarningAsError=true checks/AxiomAudit.lean
python -B verification/compare.py
python -B verification/blocks.py
```

Run each command only if the previous one succeeded. The Python scripts need
Python 3.10+ with assertions enabled; no third-party modules. They are not
inputs to Lean. For the article, run the following command three times in
`paper/` (pdfLaTeX with Latin Modern, AMS, geometry, booktabs, microtype and
hyperref; no shell escape or bibliography tool required):

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

## What was checked

`Challenge.lean` imports Mathlib only. Its eight `sorry` placeholders are
for Comparator only and generate eight expected warnings. Do not import it
together with `Solution`: the two modules use the same theorem names.
`Specification.lean` instead defines the targets as propositions without
placeholders. `checks/Match.lean` places each proof directly at its specification type;
success is silent. This checks definitional agreement, not whether either
formulation captures the intended mathematics. `Solution` never imports
`Challenge` or `Specification`. `checks/Headlines.lean` prints dependencies for 15 declarations.
`checks/AxiomAudit.lean` inventories the 67 source modules, `Erdos7` and
`Solution`, requires their private views, checks a private sentinel, rejects
unapproved axioms and checks all theorem declarations, including generated
ones. It is not a complete audit of Lean, Mathlib or the compiler.

Local result: 69 proof modules, 1,728 theorem declarations (1,021 private),
dependencies within `propext`, `Classical.choice`, `Quot.sound`. See
`records/` for the transcript and verification notes. These are local Lean
checks, not a successful Comparator, registry or cloud verification.

## Registry checks

For a sandboxed local check on a suitable Linux host, run
`lake comparator --config comparator.json`. This is not the registry's
full verification workflow. PeiFeng Zeng is the responsible maintainer of
the formalization, as recorded in `formalization.yaml`.
The optional manual GitHub Actions workflow `Palomar full preflight` calls
the pinned pipeline for the selected public revision. Its role selection
must be truthful. It neither requests intake nor registers a record.

## Arithmetic

The finite Python comparison evaluates 12,427 profiles, 80,520 triples and
105 shared-anchor refinements. Lean handles the 24 exceptional profiles by
three retests, 16 linear certificates and five first-anchor certificates.
See `verification/README.md` for the distinction and `REVIEW.md` for a guide
to checking the mathematical reductions. The calculations are not two
independent proofs of the underlying sieve.

## Provenance

OpenAI Codex (AI) did most of the mathematical development, proof writing,
Lean formalization, computation and drafting. The work has not yet been
reviewed by a human. No external certification is claimed.

The manuscript and original project contributions are available under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) to the extent
licensable. Attribute them to PeiFeng Zeng, cite the title and source,
link to the license and indicate changes. The full text is in `LICENSE`.
Third-party materials retain their own terms. In particular, see
`PROVENANCE.md` and `third_party/centurion/LICENSE` for Apache-2.0 material.
