module

public import Erdos7
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Rat.Lemmas

public section

/-!
# Partial results for the odd distinct covering problem

Each index selects one integer residue class. The least common multiple is
over all indices. The recursion starting at 3 selects the least prime strictly
above the preceding prime, so the first prime has index 0. The last theorem
is a reduction to an infinite family of finite problems, not its solution.
-/

namespace OddCover
open Finset

private theorem primes_eq :
    (Nat.rec 3 (fun _ p => Nat.find (Nat.exists_infinite_primes (p+1))) : ℕ → ℕ) =
      OddSieve.oddPrimeAt := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [OddSieve.oddPrimeAt]
    exact congrArg (fun p : ℕ => Nat.find (Nat.exists_infinite_primes (p+1))) ih

/-- Any odd distinct covering has least common multiple above two quadrillion. -/
theorem period_bound {ι : Type} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hn : ∀ i, 1 < n i) (ho : ∀ i, Odd (n i)) (hi : Function.Injective n)
    (hc : ∀ z : ℤ, ∃ i, (n i : ℤ) ∣ z - a i) :
    2000000000000000 < univ.lcm n := by
  exact OddSieve.odd_covering_lcm_gt_2000000000000000 n a hn ho hi hc

/-- Preserve the exponents in increasing prime order and replace each prime
by the corresponding smallest odd prime. The cutoff applies to this smaller
product; the uncovered fraction is counted in the original period. -/
theorem compressed_density {ι : Type} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hn : ∀ i, 1 < n i) (ho : ∀ i, Odd (n i)) (hi : Function.Injective n) :
    let Q := univ.lcm n
    let P : ℕ → ℕ := Nat.rec 3 (fun _ p => Nat.find (Nat.exists_infinite_primes (p+1)))
    let R : Fin Q.primeFactors.card → ℕ := Q.primeFactors.orderEmbOfFin rfl
    (∏ i : Fin Q.primeFactors.card, P i.val ^ Q.factorization (R i)) ≤ 2000000000000000 →
    (1 : ℚ) / 5000000 <
      (((range Q).filter fun x : ℕ => ∀ i, ¬ (n i : ℤ) ∣ (x : ℤ) - a i).card : ℚ) / Q := by
  intro Q P R hb
  have hp : P = OddSieve.oddPrimeAt := primes_eq
  rw [hp] at hb
  exact OddSieve.odd_distinct_uncovered_fraction n a hn ho hi hb

/-- Remove the full powers of the seven smallest distinct prime factors of
the lcm (or all of them if fewer). For a cover the remaining nonunit divisors have reciprocal
sum strictly greater than 1/28. An empty product is one. -/
theorem tail_mass {ι : Type} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hn : ∀ i, 1 < n i) (ho : ∀ i, Odd (n i)) (hi : Function.Injective n)
    (hc : ∀ z : ℤ, ∃ i, (n i : ℤ) ∣ z - a i) :
    let Q := univ.lcm n
    let R : Fin Q.primeFactors.card → ℕ := Q.primeFactors.orderEmbOfFin rfl
    let q := ∏ i ∈ univ.filter (fun i : Fin Q.primeFactors.card => 7 ≤ i.val),
      R i ^ Q.factorization (R i)
    (1 : ℚ) / 28 < ∑ d ∈ q.divisors.erase 1, (1 : ℚ) / d := by
  exact OddSieve.SevenTail.reciprocal n a hn ho hi hc

/-- The tail test gives a quantitative bound, including equality at 1/28. -/
theorem tail_density {ι : Type} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hn : ∀ i, 1 < n i) (ho : ∀ i, Odd (n i)) (hi : Function.Injective n) :
    let Q := univ.lcm n
    let R : Fin Q.primeFactors.card → ℕ := Q.primeFactors.orderEmbOfFin rfl
    let q := ∏ i ∈ univ.filter (fun i : Fin Q.primeFactors.card => 7 ≤ i.val),
      R i ^ Q.factorization (R i)
    (∑ d ∈ q.divisors.erase 1, (1 : ℚ) / d) ≤ (1 : ℚ) / 28 →
      (1 : ℚ) / 70000 <
        (((range Q).filter fun x : ℕ => ∀ i, ¬ (n i : ℤ) ∣ (x : ℤ) - a i).card : ℚ) / Q := by
  intro Q R q ht
  have ha : (OddSieve.budget q : ℚ) ≤ (q : ℚ) * ∑ d ∈ q.divisors.erase 1, (1 : ℚ) / d := by
    rw [mul_sum]
    unfold OddSieve.budget OddSieve.divis
    push_cast
    exact sum_le_sum fun d _ => by rw [mul_one_div]; exact Nat.cast_div_le
  have hb : 28 * OddSieve.budget q ≤ q := by
    have h := ha.trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg q))
    rw [mul_one_div, le_div_iff₀ (by norm_num : (0 : ℚ) < 28), mul_comm] at h
    exact_mod_cast h
  have hodd : Odd Q := OddSieve.odd_lcm ho
  obtain ⟨hs,hp,hgt,he⟩ := OddSieve.ranked_data hodd
  have hd (i : ι) := (dvd_lcm (s := univ) (f := n) (mem_univ i)).trans (dvd_of_eq he)
  have hg := OddSieve.SevenTail.ordered_density n a hn hi hs hp hgt hd hb
  have hpos : 0 < Q := by rw [Nat.odd_iff] at hodd; omega
  rw [div_lt_div_iff₀ (by norm_num) (by exact_mod_cast hpos),one_mul,mul_comm]
  exact_mod_cast hg

open OddSieve in
private theorem nine_budget {k : ℕ} (hk : k = 9) (P e : Fin k → ℕ)
    (hs : StrictMono P) (hp : ∀ i, Nat.Prime (P i)) (hl : 59 ≤ P ⟨7, by omega⟩) :
    28 * budget (SevenTail.suffix P e) ≤ SevenTail.suffix P e := by
  subst k
  have inds : univ.filter (fun i : Fin 9 => 7 ≤ i.val) = {7, 8} := by decide
  rw [SevenTail.suffix, inds, prod_insert (by decide), prod_singleton]
  have bound (i : Fin 9) (hi : 7 ≤ i) :
      58 * capacity (P i ^ e i) ≤ 59 * P i ^ e i := by
    have h : 59 ≤ P i := hl.trans (hs.monotone hi)
    have hq : capacity (P i ^ e i) = budget (P i ^ e i) + P i ^ e i :=
      budget_all (pow_ne_zero _ (hp i).ne_zero)
    rw [hq, budget_pow (hp i)]
    have := Nat.mul_le_mul_left (geom (P i) (e i)) (show 58 ≤ P i - 1 by omega)
    have hg := geometric_identity (hp i) (e i)
    omega
  have co := (Nat.coprime_primes (hp 7) (hp 8)).mpr (hs.injective.ne (by decide))
  have h7 := pow_ne_zero (e 7) (hp 7).ne_zero
  have h8 := pow_ne_zero (e 8) (hp 8).ne_zero
  have h := Nat.mul_le_mul (bound 7 le_rfl) (bound 8 (by decide))
  rw [mul_mul_mul_comm, mul_mul_mul_comm 59, ← capacity_mul h7 h8 (co.pow _ _)] at h
  have he : capacity (P 7 ^ e 7 * P 8 ^ e 8) =
      budget (P 7 ^ e 7 * P 8 ^ e 8) + P 7 ^ e 7 * P 8 ^ e 8 := budget_all (mul_ne_zero h7 h8)
  rw [he] at h
  omega

/-- At rank nine, an eighth prime at least 59 suffices regardless of heights. -/
theorem nine_density {ι : Type} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hn : ∀ i, 1 < n i) (ho : ∀ i, Odd (n i)) (hi : Function.Injective n) :
    let Q := univ.lcm n
    let R : Fin Q.primeFactors.card → ℕ := Q.primeFactors.orderEmbOfFin rfl
    ∀ hk : Q.primeFactors.card = 9,
    59 ≤ R ⟨7, lt_of_lt_of_eq (Nat.lt_succ_of_le (Nat.le_succ 7)) hk.symm⟩ →
    (1 : ℚ) / 70000 <
      (((range Q).filter fun x : ℕ => ∀ i, ¬ (n i : ℤ) ∣ (x : ℤ) - a i).card : ℚ) / Q := by
  intro Q R hk hl
  have hodd : Odd Q := OddSieve.odd_lcm ho
  obtain ⟨hs, hp, hgt, he⟩ := OddSieve.ranked_data hodd
  have hd (i : ι) := (dvd_lcm (s := univ) (f := n) (mem_univ i)).trans (dvd_of_eq he)
  have hg := OddSieve.SevenTail.ordered_density n a hn hi hs hp hgt hd
    (nine_budget hk _ _ hs hp hl)
  have hpos : 0 < Q := by rw [Nat.odd_iff] at hodd; omega
  rw [div_lt_div_iff₀ (by norm_num) (by exact_mod_cast hpos),one_mul,mul_comm]
  exact_mod_cast hg

/-- A hypothetical cover can be replaced by one of the same total exponent
weight, with bounded individual exponents. K need not be the original rank. -/
theorem weight_preserving {ι : Type} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hn : ∀ i, 1 < n i) (ho : ∀ i, Odd (n i)) (hi : Function.Injective n)
    (hc : ∀ z : ℤ, ∃ i, (n i : ℤ) ∣ z - a i) :
    let Q := univ.lcm n
    let W := ∑ p ∈ Q.primeFactors, Q.factorization p
    let P : ℕ → ℕ := Nat.rec 3 (fun _ p => Nat.find (Nat.exists_infinite_primes (p+1)))
    ∃ K : ℕ, max 9 Q.primeFactors.card ≤ K ∧ K ≤ W ∧ ∃ b : Fin K → ℕ,
      (∑ i, b i) = W ∧ (∀ i, 1 ≤ b i ∧ b i ≤ (P K - 1) / P i.val) ∧
      let N := ∏ i : Fin K, P i.val ^ b i
      ∃ r : ℕ → ℕ, ((range N).filter fun x => ∀ d ∈ N.divisors.erase 1,
        x % d ≠ r d % d) = ∅ := by
  intro Q W P
  have hp : P = OddSieve.oddPrimeAt := primes_eq
  rw [hp]
  have h8 : 8 ≤ Q.primeFactors.card := OddSieve.odd_covering_eight_primes n a hn ho hi hc
  obtain ⟨K,hK,hW,b,hb,he,hs⟩ := OddSieve.Spread.from_cover
    (OddSieve.admits_of_cover n a hn ho hi hc)
  have h9 : 9 ≤ K := by
    have hk : 8 ≤ K := h8.trans hK
    rcases hk.eq_or_lt with h | h
    · subst K
      have hd : OddSieve.period (OddSieve.Shell.primes 8) b ∣ OddSieve.Spread.boxAt 8 :=
        prod_dvd_prod_of_dvd _ _ fun i _ => Nat.pow_dvd_pow _ (he i).2
      obtain ⟨_,r,hr⟩ := OddSieve.Spread.raise hb hd (OddSieve.Spread.boxAt_odd 8)
      exact ((OddSieve.Fused.eight_holes r).ne_empty hr).elim
    · exact h
  exact ⟨K,max_le h9 hK,hW,b,hs,he,hb.2⟩

private theorem period_weight {k : ℕ} (b : Fin k → ℕ) (hb : ∀ i, 1 ≤ b i) :
    OddSieve.Spread.weight (OddSieve.period (OddSieve.Shell.primes k) b) = ∑ i, b i := by
  let P := OddSieve.Shell.primes k
  let N := ∏ i, P i ^ b i
  have hp (i : Fin k) : (P i).Prime := OddSieve.Spread.isPrime i
  have hn (i : Fin k) (_ : i ∈ univ) : P i ^ b i ≠ 0 := pow_ne_zero _ (hp i).ne_zero
  have hN : N ≠ 0 := prod_ne_zero_iff.mpr hn
  have hv (p : ℕ) : N.factorization p = ∑ i, (P i ^ b i).factorization p :=
    Nat.factorization_prod_apply hn
  change (∑ p ∈ N.primeFactors, N.factorization p) = _
  simp_rw [hv]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have hi : P i ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp i,
    (dvd_pow_self _ (Nat.ne_of_gt (hb i))).trans
      (dvd_prod_of_mem (fun j => P j ^ b j) (mem_univ i)),hN⟩
  rw [sum_eq_single_of_mem (P i) hi, Nat.factorization_pow_self (hp i)]
  intro p _ he
  simp [Nat.factorization_pow, (hp i).factorization, Finsupp.single_eq_of_ne he]

/-- At each fixed total weight this is an equivalence, with equality for
the actual lcm, not just an ambient period containing the moduli. -/
theorem fixed_weight (m : ℕ) :
    (∃ (ι : Type) (_inst : Fintype ι) (n : ι → ℕ) (a : ι → ℤ),
      (∀ i, 1 < n i) ∧ (∀ i, Odd (n i)) ∧ Function.Injective n ∧
      (∀ z : ℤ, ∃ i, (n i : ℤ) ∣ z - a i) ∧
      (∑ p ∈ (univ.lcm n).primeFactors, (univ.lcm n).factorization p) = m) ↔
    (let P : ℕ → ℕ := Nat.rec 3 (fun _ p => Nat.find (Nat.exists_infinite_primes (p+1)))
     ∃ K : ℕ, 9 ≤ K ∧ K ≤ m ∧ ∃ b : Fin K → ℕ,
       (∑ i, b i) = m ∧ (∀ i, 1 ≤ b i ∧ b i ≤ (P K - 1) / P i.val) ∧
       let N := ∏ i : Fin K, P i.val ^ b i
       ∃ r : ℕ → ℕ, ((range N).filter fun x => ∀ d ∈ N.divisors.erase 1,
         x % d ≠ r d % d) = ∅) := by
  constructor
  · rintro ⟨ι,inst,n,a,hn,ho,hi,hc,rfl⟩
    obtain ⟨K,hk,hm,b,hw,hb,hr⟩ := weight_preserving n a hn ho hi hc
    exact ⟨K,(le_max_left _ _).trans hk,hm,b,hw,hb,hr⟩
  rw [primes_eq]
  rintro ⟨K,_,_,b,hw,hb,r,hr⟩
  let N := OddSieve.period (OddSieve.Shell.primes K) b
  have ho : Odd N := prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
    (fun i _ => (OddSieve.Spread.isOdd i).pow)
  have hn : N ≠ 0 := by rw [Nat.odd_iff] at ho; omega
  have full := (OddSieve.Shell.full_iff (r := r) hn).mp hr
  let n : ↥(OddSieve.divis N) → ℕ := Subtype.val
  let a := fun i : ↥(OddSieve.divis N) => (r (n i) : ℤ)
  have hd (i : ↥(OddSieve.divis N)) : n i ∣ N :=
    (Nat.mem_divisors.mp (mem_erase.mp i.property).2).1
  have he : univ.lcm n = N := by
    obtain ⟨d,hd',_⟩ := full 0
    have hne : N ≠ 1 := by
      intro h
      exact (mem_erase.mp hd').1 (Nat.eq_one_of_dvd_one (h ▸ hd ⟨d,hd'⟩ : d ∣ 1))
    let j : ↥(OddSieve.divis N) := ⟨N,mem_erase.mpr ⟨hne,Nat.mem_divisors.mpr ⟨dvd_refl N,hn⟩⟩⟩
    exact Nat.dvd_antisymm (lcm_dvd fun i _ => hd i) (dvd_lcm (f := n) (mem_univ j))
  refine ⟨_,inferInstance,n,a,?_,?_,Subtype.val_injective,?_,?_⟩
  · intro i
    obtain ⟨hne,hi⟩ := mem_erase.mp i.property
    exact lt_of_le_of_ne (Nat.pos_of_mem_divisors hi) (Ne.symm hne)
  · intro i
    rw [Nat.odd_iff] at ho ⊢
    by_contra h
    have ht : 2 ∣ n i := by omega
    have := ht.trans (hd i)
    omega
  · apply (Erdos7.coversInt_iff_forall_lt (r := a) hn hd).mpr
    intro x hx _
    obtain ⟨d,hd',hit⟩ := full x.toNat
    have hu := Nat.modEq_iff_dvd.mp hit.symm
    rw [Int.toNat_of_nonneg hx] at hu
    exact ⟨⟨d,hd'⟩,hu⟩
  · rw [he]
    exact (period_weight b (fun i => (hb i).1)).trans hw

/-- Noncoverage for all such systems is equivalent to noncoverage for one
period per k at least nine. On the right a residue may be chosen for every
nonunit divisor, independently. The operation may increase the prime count. -/
theorem standard_periods :
    (∀ {ι : Type} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ),
      (∀ i, 1 < n i) → (∀ i, Odd (n i)) → Function.Injective n →
      ∃ z : ℤ, ∀ i, ¬ (n i : ℤ) ∣ z - a i) ↔
    (let P : ℕ → ℕ := Nat.rec 3 (fun _ p => Nat.find (Nat.exists_infinite_primes (p+1)))
     ∀ k ≥ 9, ∀ r : ℕ → ℕ,
       let B := ∏ i : Fin k, P i.val ^ ((P k - 1) / P i.val)
       ((range B).filter fun x => ∀ d ∈ B.divisors.erase 1, x % d ≠ r d % d).Nonempty) := by
  rw [primes_eq]
  exact OddSieve.Fused.erdos7_iff_from_nine

end OddCover
