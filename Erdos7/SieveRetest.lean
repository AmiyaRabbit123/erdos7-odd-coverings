module

public import Erdos7.SieveReduction

@[expose] public section

/-! Three default-scan exceptions admit ordinary certificates after
changing the thresholds, or the order in which the coordinates are exposed.
The ordered prime compression itself is unchanged. -/

namespace OddSieve
open Finset

section
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem retest8 : check
    [⟨3,4,0⟩, ⟨5,3,0⟩, ⟨7,2,1⟩, ⟨11,2,3⟩, ⟨13,2,4⟩, ⟨17,2,7⟩, ⟨19,1,8⟩, ⟨23,1,11⟩]
    1281275336966625 16296822400 = true := by decide +kernel

theorem retest9 : check
    [⟨3,5,0⟩, ⟨5,2,0⟩, ⟨7,2,1⟩, ⟨11,2,3⟩, ⟨13,1,5⟩, ⟨19,1,7⟩, ⟨17,2,7⟩, ⟨23,1,11⟩,
     ⟨29,1,15⟩] 1714937758709175 1590641409 = true := by decide +kernel

theorem retest10 : check
    [⟨3,4,0⟩, ⟨5,2,0⟩, ⟨7,2,1⟩, ⟨11,1,3⟩, ⟨13,2,3⟩, ⟨17,1,7⟩, ⟨19,1,7⟩, ⟨23,1,11⟩,
     ⟨29,1,15⟩, ⟨31,1,15⟩] 1231942810623525 8077054684 = true := by decide +kernel

end

def retested : List ℕ := [1281275336966625, 1714937758709175, 1231942810623525]
def residual := exceptions.filter (fun N => decide (N ∉ retested))

theorem residual_count : residual.length = 21 ∧ residual.Nodup := by decide

theorem retested_density {N : ℕ} (h : N ∈ retested) (r : ℕ → ℕ) :
    N < 5000000 * (TowerGrid.missed N (divis N) r).card := by
  simp only [retested, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact lt_of_lt_of_le (by decide : 1281275336966625 < 5000000 * 16296822400)
      (Nat.mul_le_mul_left _ ((check_sound retest8).missed r))
  · exact lt_of_lt_of_le (by decide : 1714937758709175 < 5000000 * 1590641409)
      (Nat.mul_le_mul_left _ ((check_sound retest9).missed r))
  · exact lt_of_lt_of_le (by decide : 1231942810623525 < 5000000 * 8077054684)
      (Nat.mul_le_mul_left _ ((check_sound retest10).missed r))

theorem bounded_density_iff_21 :
    (∀ Q : ℕ, Odd Q → Q ≤ 2000000000000000 → DensityAt Q) ↔
    (∀ N ∈ residual, ∀ r, N < 5000000 * (TowerGrid.missed N (divis N) r).card) := by
  rw [bounded_density_iff_24]
  constructor
  · exact fun h N hN => h N (List.mem_filter.mp hN).1
  · intro h N hN r
    by_cases hr : N ∈ retested
    · exact retested_density hr r
    · exact h N (List.mem_filter.mpr ⟨hN, decide_eq_true hr⟩) r

theorem odd_covering_reduces_to_21 {ι : Type} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hn : ∀ i, 1 < n i) (hodd : ∀ i, Odd (n i)) (hinj : Function.Injective n)
    (hcov : ∀ x : ℤ, ∃ i, (n i : ℤ) ∣ x - a i) (hb : univ.lcm n ≤ 2000000000000000) :
    (8 ≤ (univ.lcm n).primeFactors.card ∧ (univ.lcm n).primeFactors.card ≤ 10) ∧
      ∃ N ∈ residual, ∃ r, TowerGrid.missed N (divis N) r = ∅ := by
  obtain ⟨hr,N,hN,r,hm⟩ := odd_covering_reduces_to_24 n a hn hodd hinj hcov hb
  refine ⟨hr,N,List.mem_filter.mpr ⟨hN,decide_eq_true ?_⟩,r,hm⟩
  intro h
  have hg := retested_density h r
  rw [hm,card_empty,mul_zero] at hg
  exact Nat.not_lt_zero _ hg

end OddSieve
