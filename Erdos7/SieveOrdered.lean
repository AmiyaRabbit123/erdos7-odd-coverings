module

public import Erdos7.SieveSevenTail

@[expose] public section

namespace OddSieve.SevenTail
open Finset

variable {k : ℕ} {P e : Fin k → ℕ} {ι : Type} [Fintype ι]

def suffix (P e : Fin k → ℕ) := ∏ i ∈ univ.filter (fun i : Fin k => 7 ≤ i.val), P i ^ e i

def afterSeven (Q : ℕ) := suffix (rankedFactor Q) (fun i => Q.factorization (rankedFactor Q i))

theorem ordered_density (n : ι → ℕ) (a : ι → ℤ) (hn : ∀ i, 1 < n i)
    (hi : Function.Injective n) (hs : StrictMono P) (hp : ∀ i, Nat.Prime (P i))
    (ho : ∀ i, 2 < P i) (hd : ∀ i, n i ∣ period P e)
    (ht : 28 * budget (suffix P e) ≤ suffix P e) :
    univ.lcm n < 70000 * (survivors (univ.lcm n) n a).card := by
  let q := suffix P e
  let p := fun i : Fin k => if h : i.val < 7 then basis 7 ⟨i.val,h⟩ else P i
  let f := fun j : Fin 7 => max (height j) (if h : j.val < k then e ⟨j.val,h⟩ else 0)
  have hb := basis_primes (by decide : 7 ≤ 13)
  have hq : q ≠ 0 := prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hp i).ne_zero
  have lt (j : Fin 7) (i : Fin k) (h : 7 ≤ i.val) : basis 7 j < P i := by
    have hl : ∀ j, basis 7 j ≤ 19 := by decide
    have h7 : oddPrimeAt 7 = 23 := Fused.primes_nine ⟨7,by decide⟩
    exact (hl j).trans_lt ((show 19 < oddPrimeAt 7 by rw [h7]; decide).trans_le
      ((oddPrimeAt_strict.monotone h).trans (oddPrimeAt_le hs hp ho i)))
  have co (g : Fin 7 → ℕ) : (period (basis 7) g).Coprime q := by
    apply Nat.Coprime.prod_left
    intro j _
    apply Nat.Coprime.prod_right
    exact fun i h => ((Nat.coprime_primes (hb j) (hp i)).mpr (lt j i (mem_filter.mp h).2).ne).pow _ _
  have pp (i : Fin k) : (p i).Prime := by unfold p; split; exact hb _; exact hp _
  have ple (i : Fin k) : p i ≤ P i := by
    unfold p
    split
    · exact rank_lower hs hp ho i (by omega)
    · exact le_rfl
  have pinj : Function.Injective p := by
    intro i j he
    unfold p at he
    split at he <;> split at he
    · exact Fin.ext (congrArg (@Fin.val 7) ((basis_inj (by decide)).eq_iff.mp he))
    · exact ((lt _ j (by omega)).ne he).elim
    · exact ((lt _ i (by omega)).ne he.symm).elim
    · exact hs.injective he
  have pair : Pairwise fun i j => Nat.Coprime (p i) (p j) := fun i j hij =>
    (Nat.coprime_primes (pp i) (pp j)).mpr (pinj.ne hij)
  let M := period (basis 7) f * q
  have hsmall : period p e ∣ M := by
    apply prod_dvd_of_pairwise_coprime_exact
    · intro i _
      unfold p
      split
      · rename_i h
        let j : Fin 7 := ⟨i.val,h⟩
        have hle : e i ≤ f j := by simp [j,f,i.isLt]
        exact (Nat.pow_dvd_pow _ hle).trans ((dvd_prod_of_mem (fun j => basis 7 j ^ f j)
          (mem_univ j)).trans (dvd_mul_right _ q))
      · exact (dvd_prod_of_mem (fun i => P i ^ e i) (mem_filter.mpr ⟨mem_univ i,by omega⟩ :
          i ∈ univ.filter (fun j : Fin k => 7 ≤ j.val))).trans (dvd_mul_left q _)
    · exact fun _ _ _ _ h => (pair h).pow _ _
  have hcore : core ∣ period (basis 7) f := prod_dvd_prod_of_dvd _ _ fun j _ =>
    Nat.pow_dvd_pow _ (le_max_left _ _)
  have hmiss (r : ℕ → ℕ) : M/70000+1 ≤ (holes M r).card := by
    have h : M < 70000 * (holes M r).card := block f hcore hq co ht r
    omega
  have hQ : univ.lcm n ≠ 0 := lcm_ne_zero_iff.mpr fun i _ => (Nat.zero_lt_one.trans (hn i)).ne'
  exact density_strict (Nat.pos_of_ne_zero hQ) (show M < 70000 * (M/70000+1) by omega)
    (compressed_density e (fun i => (pp i).one_lt) ple hp pair
      (fun i j h => (Nat.coprime_primes (hp i) (hp j)).mpr (hs.injective.ne h))
      n a hQ (mul_ne_zero (nz f) hq) hn hi (fun i => dvd_lcm (mem_univ i))
      (lcm_dvd (fun i _ => hd i)) hsmall hmiss)

theorem necessary (n : ι → ℕ) (a : ι → ℤ) (hn : ∀ i, 1 < n i) (ho : ∀ i, Odd (n i))
    (hi : Function.Injective n) (hc : ∀ z : ℤ, ∃ i, (n i : ℤ) ∣ z - a i) :
    afterSeven (univ.lcm n) < 28 * budget (afterSeven (univ.lcm n)) := by
  obtain ⟨hs,hp,hgt,he⟩ := ranked_data (odd_lcm ho)
  by_contra! ht
  have hd (i : ι) := (dvd_lcm (s := univ) (f := n) (mem_univ i)).trans (dvd_of_eq he)
  have hg := ordered_density n a hn hi hs hp hgt hd ht
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (survivors (univ.lcm n) n a).card by omega)
  obtain ⟨i,hit⟩ := hc x
  exact (mem_filter.mp hx).2 i hit

theorem reciprocal (n : ι → ℕ) (a : ι → ℤ) (hn : ∀ i, 1 < n i) (ho : ∀ i, Odd (n i))
    (hi : Function.Injective n) (hc : ∀ z : ℤ, ∃ i, (n i : ℤ) ∣ z - a i) :
    (1 : ℚ) / 28 < ∑ d ∈ divis (afterSeven (univ.lcm n)), (1 : ℚ) / d := by
  let q := afterSeven (univ.lcm n)
  have h : q < 28 * budget q := necessary n a hn ho hi hc
  have hq : q ≠ 0 := by intro h0; rw [h0] at h; exact (by decide : ¬ 0 < 28 * budget 0) h
  have hpos : (0 : ℚ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  have hs : (budget q : ℚ) ≤ (q : ℚ) * ∑ d ∈ divis q, (1 : ℚ) / d := by
    rw [mul_sum]
    unfold budget
    push_cast
    exact sum_le_sum fun d _ => by rw [mul_one_div]; exact Nat.cast_div_le
  apply lt_of_mul_lt_mul_left _ hpos.le
  rw [mul_one_div,div_lt_iff₀ (by norm_num : (0 : ℚ) < 28)]
  exact lt_of_lt_of_le (show (q : ℚ) < (budget q : ℚ) * 28 by rw [mul_comm]; exact_mod_cast h)
    (mul_le_mul_of_nonneg_right hs (by norm_num))

theorem eight_support (n : ι → ℕ) (a : ι → ℤ) (hn : ∀ i, 1 < n i) (ho : ∀ i, Odd (n i))
    (hi : Function.Injective n) (hc : ∀ z : ℤ, ∃ i, (n i : ℤ) ∣ z - a i)
    (hk : (univ.lcm n).primeFactors.card = 8) :
    (univ.lcm n).primeFactors = {3,5,7,11,13,17,19,23} := by
  have bound {b : ℕ} (hb : b = 8) (R u : Fin b → ℕ) (hs : StrictMono R)
      (hp : ∀ i, Nat.Prime (R i)) (hgt : ∀ i, 2 < R i)
      (ht : suffix R u < 28 * budget (suffix R u)) :
      ∀ i, R i ∈ ({3,5,7,11,13,17,19,23} : Finset ℕ) := by
    subst b
    have hh : (univ.filter (fun i : Fin 8 => 7 ≤ i.val)) = {7} := by decide
    rw [suffix,hh,prod_singleton,budget_pow (hp 7)] at ht
    have hlt : R 7 < 29 := by
      by_contra! h
      have hm := Nat.mul_le_mul_left (geom (R 7) (u 7)) (show 28 ≤ R 7 - 1 by omega)
      have he := geometric_identity (hp 7) (u 7)
      omega
    have tab : ∀ p < 29, 2 < p → Nat.Prime p → p ∈ ({3,5,7,11,13,17,19,23} : Finset ℕ) := by decide
    exact fun i => tab (R i) ((hs.monotone (show i ≤ 7 from Fin.le_last i)).trans_lt hlt) (hgt i) (hp i)
  obtain ⟨hs,hp,hgt,_⟩ := ranked_data (odd_lcm ho)
  have hb := bound hk _ _ hs hp hgt (necessary n a hn ho hi hc)
  apply eq_of_subset_of_card_le _ (by rw [hk]; decide)
  intro p hp'
  rw [← image_orderEmbOfFin_univ (univ.lcm n).primeFactors rfl] at hp'
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp'
  exact hb i

end OddSieve.SevenTail
