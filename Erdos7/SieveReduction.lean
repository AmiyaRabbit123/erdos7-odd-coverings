module

public import Erdos7.SieveWitness
public import Erdos7.SieveExceptionTests

@[expose] public section

/-! Unconditional finite reduction. No result for the residual list is
assumed by the equivalence or by the counterexample theorem. -/

namespace OddSieve
open Finset Twelve

theorem partial_ranks {k : ℕ} (hr : 8 ≤ k ∧ k ≤ 10) : partialRank k = true := by
  have h : k = 8 ∨ k = 9 ∨ k = 10 := by omega
  rcases h with rfl | rfl | rfl
  · exact scan_eight
  · exact scan_nine
  · exact scan_ten

variable {ι : Type} [Fintype ι] {Q : ℕ}

theorem density_or_24 (n : ι → ℕ) (a : ι → ℤ) (hn : ∀ i, 1 < n i)
    (hinj : Function.Injective n) (hd : ∀ i, n i ∣ Q) (ho : Odd Q)
    (hb : Q ≤ 2000000000000000) :
    Q < 5000000 * (survivors Q n a).card ∨
    ((8 ≤ Q.primeFactors.card ∧ Q.primeFactors.card ≤ 10) ∧ ∃ N ∈ exceptions, ∃ r,
      Q * (TowerGrid.missed N (divis N) r).card ≤ N * (survivors Q n a).card) := by
  by_cases hr : 8 ≤ Q.primeFactors.card ∧ Q.primeFactors.card ≤ 10
  · have hQ : Q ≠ 0 := by rw [Nat.odd_iff] at ho; omega
    obtain ⟨P,e,hs,hp,hgt,he,hfact⟩ := sorted_factors hQ ho rfl
    have hk : Q.primeFactors.card ≤ 12 := by omega
    have hle (i : Fin Q.primeFactors.card) : basis _ i ≤ P i := rank_lower hs hp hgt i (by omega)
    have hm : period (basis _) e ≤ period P e := finset_prod_le_exact
      fun i _ => Nat.pow_le_pow_left (hle i) (e i)
    have ht : ∀ i : Fin 12, 1 < base i := by decide
    rcases reduce_rank (by omega : 0 < Q.primeFactors.card) (partial_ranks hr) e he
        (fun i => ht ⟨i.val, i.isLt.trans_le hk⟩) (hm.trans (hfact.ge.trans hb)) with hv | ⟨j,hj⟩
    · exact Or.inl (verified_density hk hs hp hgt hQ hfact hv n a hn hinj hd)
    · exact Or.inr ⟨hr,_,hj,pullback_witness hk hs hp hgt hQ hfact
        (exception_properties _ hj).1.ne' (dvd_mul_right _ (3^j)) n a hn hinj hd⟩
  · exact Or.inl (ordinary_density n a hn hinj hd ho hb hr)

theorem bounded_density_iff_24 :
    (∀ Q : ℕ, Odd Q → Q ≤ 2000000000000000 → DensityAt Q) ↔
    (∀ N ∈ exceptions, ∀ r, N < 5000000 * (TowerGrid.missed N (divis N) r).card) := by
  constructor
  · intro h N hN r
    obtain ⟨_,ho,hb⟩ := exception_properties N hN
    exact DensityAt.completed (h N (Nat.odd_iff.mpr ho) hb) r
  · intro h Q ho hb ι _ n a hn hinj hd
    rcases density_or_24 n a hn hinj hd ho hb with hg | ⟨_,N,hN,r,hr⟩
    · exact hg
    · exact density_strict (by rw [Nat.odd_iff] at ho; omega) (h N hN r) hr

/-- A cover below the proposed bound would give a *full* cover by the
nonunit divisors of one of the 24 periods, not just a small deficit. -/
theorem odd_covering_reduces_to_24 (n : ι → ℕ) (a : ι → ℤ) (hn : ∀ i, 1 < n i)
    (hodd : ∀ i, Odd (n i)) (hinj : Function.Injective n)
    (hcov : ∀ x : ℤ, ∃ i, (n i : ℤ) ∣ x - a i) (hb : univ.lcm n ≤ 2000000000000000) :
    (8 ≤ (univ.lcm n).primeFactors.card ∧ (univ.lcm n).primeFactors.card ≤ 10) ∧
      ∃ N ∈ exceptions, ∃ r, TowerGrid.missed N (divis N) r = ∅ := by
  have hs : survivors (univ.lcm n) n a = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨i, hi⟩ := hcov x
    exact (mem_filter.mp hx).2 i hi
  have h := density_or_24 n a hn hinj (fun i => dvd_lcm (mem_univ i)) (odd_lcm hodd) hb
  rw [hs, card_empty, mul_zero] at h
  obtain ⟨hr,N,hN,r,hm⟩ := h.resolve_left (Nat.not_lt_zero _)
  have hne : univ.lcm n ≠ 0 := lcm_ne_zero_iff.mpr fun i _ => (lt_trans Nat.zero_lt_one (hn i)).ne'
  rw [mul_zero, Nat.le_zero, mul_eq_zero] at hm
  exact ⟨hr, N, hN, r, card_eq_zero.mp (hm.resolve_left hne)⟩

end OddSieve
