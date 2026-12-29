module

public import Erdos7.SieveExceptions

@[expose] public section

namespace OddSieve

set_option Elab.async false
set_option maxHeartbeats 128000000
set_option maxRecDepth 8192

private theorem splitPower {p n R : ℕ} {f : ℕ → ℕ → Bool} (ha : f 0 R = true)
    (hb : allPowers p n (R / p) (fun j => f (j+1)) = true) : allPowers p (n+1) R f = true := by
  simp [allPowers, ha, hb]

private theorem stopPower {p n R : ℕ} {f : ℕ → ℕ → Bool} (h : R = 0) :
    allPowers p n R f = true := by
  cases n <;> simp [allPowers, h]

local macro "checkRow" : tactic => `(tactic| (
  rw [List.ofFn_succ, partialScan]
  repeat' first | (apply stopPower; decide) | (apply splitPower; · decide +kernel)))

local macro "checkPairs" : tactic => `(tactic| (
  unfold partialRank plan
  rw [List.ofFn_succ, partialScan]
  repeat' first | (apply stopPower; decide) | (apply splitPower; · checkRow)))

theorem scan_ten : partialRank 10 = true := by checkPairs
theorem scan_nine : partialRank 9 = true := by checkPairs
theorem scan_eight : partialRank 8 = true := by checkPairs

end OddSieve
