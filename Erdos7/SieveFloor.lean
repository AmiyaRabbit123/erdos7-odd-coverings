module

public import Erdos7.SieveRetest

@[expose] public section

/-! Unconditional bound below the first unresolved compressed period.
For each exception test a smaller 3-part. The computed factorization is
only a proposal: acceptance requires exact equality of the period. -/

namespace OddSieve
open Finset Twelve

def divisorDepth (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, N => if N % p = 0 then divisorDepth p k (N / p) + 1 else 0

def propose (N : ℕ) : List Axis := (plan 10).map fun pt =>
  ⟨pt.1, divisorDepth pt.1 8 N, pt.2⟩

def passes (N : ℕ) : Bool :=
  let s := run (propose N)
  s.ok && s.N == N && decide (N < 5000000 * s.G)

theorem passes_sound {N : ℕ} (h : passes N = true) : Verified N := by
  simp only [passes, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨_, _, _, run_sound _ h.1.1, dvd_of_eq h.1.2.symm, h.1.2.trans_lt h.2⟩

def cut (N : ℕ) := if 1513180375331625 ≤ N then 3 else 2

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem smaller_tests : (exceptions.all fun N => passes (N / 3^(cut N))) = true := by
  decide +kernel

theorem smaller_verified {U : ℕ} (hu : U < 168131152814625) (he : Exceptional U) :
    Verified U := by
  obtain ⟨j,hj⟩ := he
  have hmin : ∀ N ∈ exceptions, 678322237217625 ≤ N := by decide
  have hlow := hmin _ hj
  have hd : cut (U*3^j) ≤ j := by
    unfold cut
    split
    · by_contra! h
      have hle := Nat.pow_le_pow_right (by decide : 0 < 3) (show j ≤ 2 by omega)
      have hmu := Nat.mul_le_mul_left U hle
      simp only [show (3:ℕ)^2 = 9 by decide] at hmu
      omega
    · by_contra! h
      have hle := Nat.pow_le_pow_right (by decide : 0 < 3) (show j ≤ 1 by omega)
      have hmu := Nat.mul_le_mul_left U hle
      rw [pow_one] at hmu
      omega
  have hpass := List.all_eq_true.mp smaller_tests _ hj
  apply (passes_sound hpass).of_dvd
  rw [Nat.mul_div_assoc _ (Nat.pow_dvd_pow 3 hd)]
  exact dvd_mul_right _ _

theorem density_below_168131152814625 {Q : ℕ} (ho : Odd Q) (hb : Q < 168131152814625) :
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
    have hc := reduce_rank (by omega : 0 < Q.primeFactors.card) (partial_ranks hr) e he
      (fun i => ht ⟨i.val, i.isLt.trans_le hk⟩) (by omega)
    exact verified_density hk hs hp hgt hQ hfact (hc.elim id (smaller_verified hu)) n a hn hinj hd
  · exact ordinary_density n a hn hinj hd ho (by omega) hr

theorem odd_covering_lcm_ge_168131152814625 {ι : Type} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hn : ∀ i, 1 < n i) (hodd : ∀ i, Odd (n i)) (hinj : Function.Injective n)
    (hcov : ∀ x : ℤ, ∃ i, (n i : ℤ) ∣ x - a i) : 168131152814625 ≤ univ.lcm n := by
  by_contra! hb
  have hg := density_below_168131152814625 (odd_lcm hodd) hb n a hn hinj
    (fun i => dvd_lcm (mem_univ i))
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (survivors (univ.lcm n) n a).card by omega)
  obtain ⟨i,hi⟩ := hcov x
  exact (mem_filter.mp hx).2 i hi

end OddSieve
