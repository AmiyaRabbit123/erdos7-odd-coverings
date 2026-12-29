module

public import Erdos7.SieveLinearTests
public import Erdos7.SieveTargets

@[expose] public section

/-! Removing the sixteen periods certified by the linear two-level bound. -/

namespace OddSieve
open Finset

def linearSolved : List ℕ :=
  [1042413147450675,1311422991954075,1990061463314925,1849442680960875,
   1390903173284625,852883484277825,779517163049625,993502266631875,
   840655764073125,678322237217625,962932966120125,1130537062029375,
   1604888276866875,1095751306274625,687809261514375,1826252177124375]

def five : List ℕ :=
  [1176918069702375,1421472473796375,1513180375331625,1582751886841125,1788304079937375]

theorem five_partition : five.length = 5 ∧ five.Nodup ∧ linearSolved.length = 16 ∧
    linearSolved.Nodup ∧ (∀ N ∈ five, N ∈ residual) ∧
    (∀ N ∈ residual, N ∈ five ∨ N ∈ linearSolved) := by decide

theorem linear_solved : linearSolved.all linearTest = true := by
  simp only [linearSolved,List.all_cons,List.all_nil,linear_1042,linear_1311,linear_1990,
    linear_1849,linear_1390,linear_852,linear_779,linear_993,linear_840,linear_678,linear_962,
    linear_1130,linear_1604,linear_1095,linear_687,linear_1826,Bool.and_true]

theorem solved_density {N : ℕ} (hn : N ∈ linearSolved) (r : ℕ → ℕ) :
    N < 5000000 * (TowerGrid.missed N (divis N) r).card :=
  linearTest_sound (List.all_eq_true.mp linear_solved N hn) r

theorem bounded_density_iff_five :
    (∀ Q : ℕ, Odd Q → Q ≤ 2000000000000000 → DensityAt Q) ↔
    (∀ N ∈ five, ∀ r, N < 5000000 * (TowerGrid.missed N (divis N) r).card) := by
  rw [bounded_density_iff_21]
  constructor
  · exact fun h N hN => h N (five_partition.2.2.2.2.1 N hN)
  · intro h N hN r
    exact (five_partition.2.2.2.2.2 N hN).elim (fun hh => h N hh r) (fun hh => solved_density hh r)

theorem covering_bound_iff_five :
    (∀ {ι : Type} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ),
      (∀ i, 1 < n i) → (∀ i, Odd (n i)) → Function.Injective n →
      (∀ x : ℤ, ∃ i, (n i : ℤ) ∣ x - a i) → 2000000000000000 < univ.lcm n) ↔
    (∀ N ∈ five, ∀ r, (TowerGrid.missed N (divis N) r).Nonempty) := by
  rw [covering_bound_iff_21]
  constructor
  · exact fun h N hN => h N (five_partition.2.2.2.2.1 N hN)
  · intro h N hN r
    rcases five_partition.2.2.2.2.2 N hN with hh | hh
    · exact h N hh r
    · have := solved_density hh r
      exact card_pos.mp (by omega)

theorem odd_covering_reduces_to_five {ι : Type} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hn : ∀ i, 1 < n i) (hodd : ∀ i, Odd (n i)) (hinj : Function.Injective n)
    (hcov : ∀ x : ℤ, ∃ i, (n i : ℤ) ∣ x - a i) (hb : univ.lcm n ≤ 2000000000000000) :
    (8 ≤ (univ.lcm n).primeFactors.card ∧ (univ.lcm n).primeFactors.card ≤ 10) ∧
      ∃ N ∈ five, ∃ r, TowerGrid.missed N (divis N) r = ∅ := by
  obtain ⟨hr,N,hN,r,hm⟩ := odd_covering_reduces_to_21 n a hn hodd hinj hcov hb
  rcases five_partition.2.2.2.2.2 N hN with hh | hh
  · exact ⟨hr,N,hh,r,hm⟩
  · have hg := solved_density hh r
    rw [hm,card_empty,mul_zero] at hg
    exact (Nat.not_lt_zero _ hg).elim

end OddSieve
