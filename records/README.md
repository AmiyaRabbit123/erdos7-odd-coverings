# Local verification of the registry candidate | 29 December 2026

Windows x86_64, Lean 4.36.0, two Lean threads. The project used a local
copy of existing dependency and build caches from the reproduction run.
`build.txt` is the incremental build after separating `Specification` from
the protocol's `Challenge`. Its eight warnings are confined to the statement
template; no proof imports that template. See `../README.md` for commands.

`checks/Match.lean` exited successfully without warnings. A second local
check compared all eight declaration headers in the two modules, then
re-elaborated the statements from `Challenge.lean` as examples by applying
the corresponding `Solution` proof directly, without importing `Challenge`.
`headlines.txt` and `audit.txt` were byte-identical to the reproduction run.
`profiles.txt` and `blocks.txt` are the companion arithmetic transcripts.
See `export.md` and `con-ron.txt` for local replay of the eight exported proofs.

The sandboxed `lake comparator --config comparator.json` could not start
on Windows because it requires Linux namespaces. This is not a Comparator
verdict on the project. No Palomar cloud preflight, verification, editorial
review or registration is implied by these records.
