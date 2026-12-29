# Local proof export | 29 December 2026

After building `Solution`, the eight `OddCover` declarations were exported
together from the registry candidate on Windows using the tools bundled
with Lean 4.36.0. The solution and proof sources are byte-identical in both
archives. No `Challenge` declarations were used to produce this stream.

Reproduction from either project root in a POSIX shell, with the pinned
toolchain binaries available on `PATH`:

```sh
export LEAN_NUM_THREADS=2
lake build Solution
lake env leanexport Solution -- \
  OddCover.period_bound OddCover.compressed_density \
  OddCover.tail_mass OddCover.tail_density OddCover.nine_density \
  OddCover.weight_preserving OddCover.fixed_weight OddCover.standard_periods \
  > solution.ndjson
con-ron --verified --jobs=2 --progress=2000 solution.ndjson
leanchecker --silent --from-export solution.ndjson
```

Stop on a nonzero exit status. On Windows use binary-preserving redirection
(tested with PowerShell 7.7). The export itself is not needed in the source
archives. The local 64,035,609-byte stream was accepted by `con-ron` in
verified mode, exit 0; see `con-ron.txt`. Its 12,113 accepted declarations
include transitive dependencies, not just project theorems. The whole-library
axiom inventory in `audit.txt` has a different scope. Lean's default kernel
also replayed the same stream using `leanchecker --silent --from-export`,
exit 0 with no output. These were separate local invocations of the two
bundled tools, not executions under the registry's runner or tool pins.

Kernel replay tests the exported proof objects. It neither compares the
Challenge and Solution in a sandbox nor substitutes for Palomar's pinned
pipeline. It does not assess novelty or the informal argument.
