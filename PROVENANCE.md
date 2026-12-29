# Source provenance and modifications

PeiFeng Zeng, *Two-level sieving and weight-preserving reduction for odd
distinct coverings* (2026). The manuscript, documentation, and original
project contributions are offered under Creative Commons Attribution 4.0
International (`CC-BY-4.0`, root `LICENSE`) to the extent licensable. This
does not relicense third-party material. In the retained upstream notices
below, `LICENSE` refers to the original Apache-2.0 text and copyright notice
reproduced in `third_party/centurion/LICENSE`.

## Centurion

- Ibrahim Mian and Shayaan Siddique, *Centurion: kernel-checked exclusions
  for the Erdős-Selfridge odd covering problem*, Millennium Research, 2026.
- [Fixed source](https://github.com/ibrahimmian36/centurion/tree/76ed2325673ade215d8ce56e2c6d66bffd6d0ed4)
  and [accompanying article](https://arxiv.org/abs/2607.25628v1).
- Copyright 2026 Millennium Research (Ibrahim Mian, Shayaan Siddique).
  The upstream copyright, authorship and modification notices are retained
  in adapted files. No endorsement is implied.

`Erdos7/AbundancyFloor.lean`, `Bridge.lean`, `Capacity.lean`, `Density.lean`
and `Enumeration.lean` in the same directory adapt the corresponding
Centurion modules for Lean 4.36 and the public module interface. The
adaptation of its axiom audit is in `checks/AxiomAudit.lean`; it checks
the source inventory and private views as well as the theorem dependencies
of this project's proof modules and `Solution`.

The `Sieve*` series and the tensor, grid and weighted extensions are part
of this research project, not claims about the scope of Centurion. The
aggregation root, pinned package configuration, public statements and
proof wrappers, declaration matching, arithmetic checks and manuscript are
prepared for this review. Lean, Mathlib and other dependencies are not
bundled. Their upstream licenses continue to apply.

## Formal Conjectures

`Erdos7/Bridge.lean` also contains the `CoveringSystem` and
`StrictCoveringSystem` structures mirrored by Centurion, in a local namespace.
Copyright 2025 The Formal Conjectures Authors. See
[the source file](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesForMathlib/NumberTheory/CoveringSystem.lean).
Those definitions are under the Apache License, Version 2.0, reproduced in
`third_party/centurion/LICENSE`. No separate checkout of Formal Conjectures
is needed to build the project. The eight stated results use integer
congruences directly.

## Research and related work

The bibliography in `paper/main.tex` gives the research sources. Its citations
to Schroeder, MathLab, Hackmon and the IEadCa1 repository are particularly
relevant to prime compression, shared branches and the numerical comparison.
The proofs here do not assume those reported exclusions or use their computed
outputs as axioms. OpenAI Codex (AI) did most of the mathematical development,
proof writing, Lean formalization, computation and drafting. The work has
not yet been reviewed by a human. No external certification or priority is
asserted.
