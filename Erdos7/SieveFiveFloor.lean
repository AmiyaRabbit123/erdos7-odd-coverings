module

public import Erdos7.SieveFive

@[expose] public section

/-! A lower bound which does not assume any of the five remaining cases.
The exponent cut must be justified for the compressed period, not the
original one. -/

namespace OddSieve
open Finset Twelve

def fiveCut (N : ℕ) : ℕ := if N = 1513180375331625 then 2 else 1

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem five_smaller : (five.all fun N => linearTest (N / 3^(fiveCut N))) = true := by
  decide +kernel

def FullDensity (N : ℕ) := ∀ r, N < 5000000 * (TowerGrid.missed N (divis N) r).card

theorem smaller_full {U : ℕ} (hu : U < 504393458443875) (he : Exceptional U) :
    ∃ N, U ∣ N ∧ FullDensity N := by
  obtain ⟨j,hj⟩ := he
  have hd : U ∣ U*3^j := dvd_mul_right _ _
  by_cases ht : U*3^j ∈ retested
  · exact ⟨_,hd,retested_density ht⟩
  have hr : U*3^j ∈ residual := List.mem_filter.mpr ⟨hj,decide_eq_true ht⟩
  rcases five_partition.2.2.2.2.2 _ hr with hh | hh
  · have hmin : ∀ N ∈ five, 1176918069702375 ≤ N := by decide
    have hlow := hmin _ hh
    have hcut : fiveCut (U*3^j) ≤ j := by
      unfold fiveCut
      split
      · by_contra! h
        have hle := Nat.mul_le_mul_left U (Nat.pow_le_pow_right (by decide : 0 < 3)
          (show j ≤ 1 by omega))
        rw [pow_one] at hle
        omega
      · by_contra! h
        rw [show j = 0 by omega,pow_zero,mul_one] at hlow
        omega
    refine ⟨_,?_,linearTest_sound (List.all_eq_true.mp five_smaller _ hh)⟩
    rw [Nat.mul_div_assoc _ (Nat.pow_dvd_pow 3 hcut)]
    exact dvd_mul_right _ _
  · exact ⟨_,hd,solved_density hh⟩

theorem density_below_504393458443875 {Q : ℕ} (ho : Odd Q) (hb : Q < 504393458443875) :
    DensityAt Q := by
  intro ι _ n a hn hinj hd
  by_cases hr : 8 ≤ Q.primeFactors.card ∧ Q.primeFactors.card ≤ 10
  · have hQ : Q ≠ 0 := by rw [Nat.odd_iff] at ho; omega
    obtain ⟨P,e,hs,hp,hgt,he,hfact⟩ := sorted_factors hQ ho rfl
    have hk : Q.primeFactors.card ≤ 12 := by omega
    have hle (i : Fin Q.primeFactors.card) : basis _ i ≤ P i := rank_lower hs hp hgt i (by omega)
    have hm : period (basis _) e ≤ period P e := finset_prod_le_exact
      fun i _ => Nat.pow_le_pow_left (hle i) (e i)
    have ht : ∀ i : Fin 12, 1 < base i := by decide
    have hu := hm.trans_lt (hfact.symm.trans_lt hb)
    rcases reduce_rank (by omega : 0 < Q.primeFactors.card) (partial_ranks hr) e he
        (fun i => ht ⟨i.val, i.isLt.trans_le hk⟩) (by omega) with hv | hexc
    · exact verified_density hk hs hp hgt hQ hfact hv n a hn hinj hd
    obtain ⟨N,hdiv,hfull⟩ := smaller_full hu hexc
    have hN : N ≠ 0 := by
      have hg := hfull (fun _ => 0)
      have hm : (TowerGrid.missed N (divis N) (fun _ => 0)).card ≤ (range N).card :=
        card_le_card (filter_subset _ _)
      rw [card_range] at hm
      omega
    obtain ⟨r,hpull⟩ := pullback_witness hk hs hp hgt hQ hfact hN hdiv n a hn hinj hd
    exact density_strict (Nat.pos_of_ne_zero hQ) (hfull r) hpull
  · exact ordinary_density n a hn hinj hd ho (by omega) hr

theorem odd_covering_lcm_ge_504393458443875 {ι : Type} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hn : ∀ i, 1 < n i) (hodd : ∀ i, Odd (n i)) (hinj : Function.Injective n)
    (hcov : ∀ x : ℤ, ∃ i, (n i : ℤ) ∣ x - a i) : 504393458443875 ≤ univ.lcm n := by
  by_contra! hb
  have hg := density_below_504393458443875 (odd_lcm hodd) hb n a hn hinj
    (fun i => dvd_lcm (mem_univ i))
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (survivors (univ.lcm n) n a).card by omega)
  obtain ⟨i,hi⟩ := hcov x
  exact (mem_filter.mp hx).2 i hi

theorem compressed_floor_five {k : ℕ} {P e : Fin k → ℕ} (hk : k ≤ 12) (hs : StrictMono P)
    (hp : ∀ i, Nat.Prime (P i)) (hgt : ∀ i, 2 < P i)
    (hb : period (basis k) e < 504393458443875) : DensityAt (period P e) :=
  transfer_density_at hk hs hp hgt (density_below_504393458443875 (basis_odd hk e) hb)

end OddSieve
