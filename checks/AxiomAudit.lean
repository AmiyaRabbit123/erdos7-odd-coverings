/-
Copyright (c) 2026 Millennium Research. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ibrahim Mian, Shayaan Siddique
Modified for this release: audit all proof modules and the Solution wrappers.
-/
module

import all Solution
import all Erdos7
import all Erdos7.AbundancyFloor
import all Erdos7.Bridge
import all Erdos7.Capacity
import all Erdos7.Density
import all Erdos7.Enumeration
import all Erdos7.PrimePowerGrid
import all Erdos7.SieveAnchor
import all Erdos7.SieveBound
import all Erdos7.SieveBranch
import all Erdos7.SieveCollapse
import all Erdos7.SieveComplete
import all Erdos7.SieveCompression
import all Erdos7.SieveCorners
import all Erdos7.SieveDeep
import all Erdos7.SieveDual
import all Erdos7.SieveEight
import all Erdos7.SieveElevenTests
import all Erdos7.SieveEnvelope
import all Erdos7.SieveExceptions
import all Erdos7.SieveExceptionTests
import all Erdos7.SieveExchange
import all Erdos7.SieveFirst
import all Erdos7.SieveFive
import all Erdos7.SieveFiveFloor
import all Erdos7.SieveFloor
import all Erdos7.SieveFused
import all Erdos7.SieveGrid
import all Erdos7.SieveHeight
import all Erdos7.SieveHistogram
import all Erdos7.SieveLayer
import all Erdos7.SieveLinear
import all Erdos7.SieveLinearTests
import all Erdos7.SieveMain
import all Erdos7.SieveMarks
import all Erdos7.SieveMiddleTests
import all Erdos7.SieveOrdered
import all Erdos7.SievePartition
import all Erdos7.SievePending
import all Erdos7.SievePointed
import all Erdos7.SievePrefix
import all Erdos7.SieveProfile
import all Erdos7.SieveRank
import all Erdos7.SieveRankBox
import all Erdos7.SieveReduction
import all Erdos7.SieveRetest
import all Erdos7.SieveRoots
import all Erdos7.SieveRun
import all Erdos7.SieveScan
import all Erdos7.SieveSevenTail
import all Erdos7.SieveShell
import all Erdos7.SieveSlots
import all Erdos7.SieveSmallTests
import all Erdos7.SieveSpread
import all Erdos7.SieveStep
import all Erdos7.SieveTargets
import all Erdos7.SieveTransfer
import all Erdos7.SieveTrim
import all Erdos7.SieveTriples
import all Erdos7.SieveTwelve
import all Erdos7.SieveTwelveTests
import all Erdos7.SieveTwo
import all Erdos7.SieveWitness
import all Erdos7.TensorBound
import all Erdos7.TensorClass
import all Erdos7.TensorGrid
import all Erdos7.TensorInteger
import all Erdos7.WeightedExact
import Lean.Util.CollectAxioms

/-! # Automated whole-library axiom audit

`Headlines.lean` prints the main declarations for the record. A list has one
failure mode: a theorem added later can be forgotten and never checked. This
file removes that failure mode mechanically. At elaboration time it walks
every imported proof module under `Erdos7` and `Solution`, finds every theorem (and any `axiom`
declaration, which would be worse), queries Lean's axiom dependencies in the
compiled environment, and refuses to compile unless everything depends on at
most `propext`, `Classical.choice`, and `Quot.sound`.

`sorry` (`sorryAx`) and `native_decide` (`Lean.ofReduceBool`,
`Lean.ofReduceNat`) lie outside that set, so either one fails this file by
construction. Ordinary transitive imports do not load all private views.
The explicit imports above are checked against the on-disk inventory,
including modules that export no theorems. Run from the package root.
The separate statement-only Challenge is not an input.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut expected : Array Name := #[`Erdos7, `Solution]
  for entry in ← System.FilePath.readDir "Erdos7" do
    if entry.path.extension == some "lean" then
      let some stem := entry.path.fileStem | throwError "Missing module name"
      expected := expected.push (`Erdos7 ++ Name.mkSimple stem)
    else if ← entry.path.isDir then
      throwError "Nested proof sources require updating the module inventory: {entry.path}"
  let mut scanned : Array Name := #[]
  let mut checked : Nat := 0
  let mut privateCount : Nat := 0
  let mut sentinel := false
  let mut offenders : Array (Name × Array Name) := #[]
  let mut axiomDecls : Array Name := #[]
  for modInfo in env.header.modules, modData in env.header.moduleData do
    let modName := modInfo.module
    if Name.isPrefixOf `Challenge modName then throwError "The solution imported the challenge"
    unless Name.isPrefixOf `Erdos7 modName || modName == `Solution do continue
    unless modInfo.importAll && expected.contains modName do
      throwError "Incomplete or unexpected module: {modName}"
    scanned := scanned.push modName
    let start := checked
    for decl in modData.constants do
      let declName := decl.name
      match decl with
      | .thmInfo _ =>
        if isPrivateName declName then
          privateCount := privateCount + 1
          if privateToUserName declName == `OddCover.primes_eq then sentinel := true
        let axs ← collectAxioms declName
        let bad := axs.filter (fun ax => !allowed.contains ax)
        checked := checked + 1
        unless bad.isEmpty do offenders := offenders.push (declName, bad)
      | .axiomInfo _ =>
        unless allowed.contains declName do axiomDecls := axiomDecls.push declName
      | _ => pure ()
    logInfo m!"{modName}: {checked - start} theorems"
  for name in expected do
    unless scanned.contains name do throwError "Proof source not audited: {name}"
  unless scanned.size == expected.size && expected.size > 2 && sentinel do
    throwError "Incomplete module inventory or missing private sentinel"
  unless axiomDecls.isEmpty do
    throwError "AXIOM AUDIT: FAIL: axiom declarations in Erdos7 modules: {axiomDecls}"
  unless offenders.isEmpty do
    throwError
      "AXIOM AUDIT: FAIL: {offenders.size} theorem(s) beyond the allowed axioms: {offenders}"
  if checked == 0 then
    throwError "AXIOM AUDIT: FAIL: scanned zero theorems, the module filter is broken"
  logInfo
    m!"AXIOM AUDIT: PASS: {scanned.size} modules, {checked} theorem declarations ({privateCount} private), axioms within {allowed}"
