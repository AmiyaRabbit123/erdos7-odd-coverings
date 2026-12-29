module

public import Erdos7.SieveRun

@[expose] public section

/-! The five maximal rank-twelve profiles. All five closed computations
are reduced by the kernel, not by a native evaluator. -/

namespace OddSieve.Twelve

def axes (a b c d e : ℕ) : List Axis :=
  [⟨3,a,0⟩, ⟨5,b,0⟩, ⟨7,c,1⟩, ⟨11,d,3⟩, ⟨13,e,5⟩, ⟨17,1,7⟩,
   ⟨19,1,7⟩, ⟨23,1,11⟩, ⟨29,1,15⟩, ⟨31,1,15⟩, ⟨37,1,19⟩, ⟨41,1,23⟩]

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
theorem test3 : check (axes 3 1 1 1 1) 1369126185872445 259279102081 = true := by
  decide +kernel

theorem test5 : check (axes 1 2 1 1 1) 760625658818025 346053836663 = true := by
  decide +kernel

theorem test7 : check (axes 1 1 2 1 1) 1064875922345235 526376806615 = true := by
  decide +kernel

theorem test11 : check (axes 1 1 1 2 1) 1673376449399655 867016810475 = true := by
  decide +kernel

theorem test13 : check (axes 1 1 1 1 2) 1977626712926865 1013230587957 = true := by
  decide +kernel

end OddSieve.Twelve
