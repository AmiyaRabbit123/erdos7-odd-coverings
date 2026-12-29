module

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
# Odd distinct coverings: density bounds and reductions

Can finitely many residue classes with pairwise distinct odd moduli greater than one
cover the integers? These are partial results on the Erdős-Selfridge problem. The
last equivalence leaves infinitely many finite covering problems to decide. Neither
an unrestricted solution nor a claim of priority is intended.

## Conventions

Each index `i` specifies one class `a i` modulo `n i`. The representatives are arbitrary
integers. Only the moduli must be distinct; the classes need not be disjoint. A cover
meets every integer, including negative integers. Write `Q` for the actual least common
multiple of the moduli and `ρ` for the number of integers `0 ≤ x < Q` in none of the
classes, divided by `Q`. Unlike the manuscript's initial convention, Lean also allows
the empty family: `Q = 1`, `ρ = 1`, and there is no cover.

The rank of `Q` counts its distinct prime factors; its weight counts prime factors
with multiplicity. `R` lists the distinct prime factors of `Q` in increasing order.
`P` lists all odd primes in increasing order, starting at `P 0 = 3`. Both lists use
zero-based indices, whereas the manuscript starts at one. For `i < K` the cap is
`floor((P K - 1) / P i)`, where `P K` is the first odd prime after the first `K`.

A period `N` is coverable if one can choose a class modulo each positive divisor
`d > 1` of `N` so that their union contains every integer in `[0, N)`. Only the
residues `r d % d` at those divisors matter. The choices may be made independently.

## References and scope

* Problem: T. F. Bloom (ed.), [Erdős Problem 7](https://www.erdosproblems.com/7).
* Statement numbers below refer to the companion manuscript, *Two-level sieving and
  weight-preserving reduction for odd distinct coverings*, Sections 1, 6 and 7.
  Section 8 relates the statements to the Lean development.
* For background on uncovered density, see Balister, Bollobás, Morris, Sahasrabudhe
  and Tiba, *On the Erdős covering problem: the density of the uncovered set*,
  Inventiones Mathematicae 228 (2022), 377-414, doi:10.1007/s00222-021-01087-5.
  The proof development adapts parts of Mian and Siddique's *Centurion*
  (arXiv:2607.25628v1); its numerical exclusion is not a hypothesis here.

The eight proof holes below belong only to the Comparator specification. The separate
`Solution` module proves the same statements without importing this module. The only
permitted axioms for those proofs are `propext`, `Quot.sound` and `Classical.choice`.
-/

namespace OddCover
open Finset

/-- Theorem 1, covering consequence. If one integer residue class for each of finitely
many distinct odd moduli greater than one covers all integers, then the least common
multiple of those moduli is strictly greater than `2 × 10^15`. -/
theorem period_bound {ι : Type} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hn : ∀ i, 1 < n i) (ho : ∀ i, Odd (n i)) (hi : Function.Injective n)
    (hc : ∀ z : ℤ, ∃ i, (n i : ℤ) ∣ z - a i) :
    2000000000000000 < univ.lcm n := by
  sorry

/-- Theorem 1, density bound. Replace each distinct prime factor `R i` of `Q` by
the corresponding odd prime `P i`, retaining its full exponent in that position.
Do not sort the exponents. If the resulting product is at most `2 × 10^15`, then
for every choice of classes the uncovered fraction in the original period `Q`
is strictly greater than `1/5000000`. The cutoff need not hold for `Q` itself. -/
theorem compressed_density {ι : Type} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hn : ∀ i, 1 < n i) (ho : ∀ i, Odd (n i)) (hi : Function.Injective n) :
    let Q := univ.lcm n
    let P : ℕ → ℕ := Nat.rec 3 (fun _ p => Nat.find (Nat.exists_infinite_primes (p+1)))
    let R : Fin Q.primeFactors.card → ℕ := Q.primeFactors.orderEmbOfFin rfl
    (∏ i : Fin Q.primeFactors.card, P i.val ^ Q.factorization (R i)) ≤ 2000000000000000 →
    (1 : ℚ) / 5000000 <
      (((range Q).filter fun x : ℕ => ∀ i, ¬ (n i : ℤ) ∣ (x : ℤ) - a i).card : ℚ) / Q := by
  sorry

/-- Theorem 2, necessary condition for a cover. Remove from `Q` the full powers
of its seven smallest distinct prime factors, or of all its prime factors if fewer.
For a cover, the sum of `1/d` over all positive divisors `d > 1` of the remaining
product `q` must exceed `1/28`. The empty product gives `q = 1` and sum zero. -/
theorem tail_mass {ι : Type} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hn : ∀ i, 1 < n i) (ho : ∀ i, Odd (n i)) (hi : Function.Injective n)
    (hc : ∀ z : ℤ, ∃ i, (n i : ℤ) ∣ z - a i) :
    let Q := univ.lcm n
    let R : Fin Q.primeFactors.card → ℕ := Q.primeFactors.orderEmbOfFin rfl
    let q := ∏ i ∈ univ.filter (fun i : Fin Q.primeFactors.card => 7 ≤ i.val),
      R i ^ Q.factorization (R i)
    (1 : ℚ) / 28 < ∑ d ∈ q.divisors.erase 1, (1 : ℚ) / d := by
  sorry

/-- Theorem 2, density bound. Let `q` be the product of the full prime powers of
`Q` from the eighth smallest distinct prime factor onward, or `1` if there are none.
If the sum of reciprocals of the positive divisors of `q` greater than one is at
most `1/28`, including equality, then `ρ > 1/70000` for every choice of classes.
There is no separate upper bound on any exponent in `Q`. -/
theorem tail_density {ι : Type} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hn : ∀ i, 1 < n i) (ho : ∀ i, Odd (n i)) (hi : Function.Injective n) :
    let Q := univ.lcm n
    let R : Fin Q.primeFactors.card → ℕ := Q.primeFactors.orderEmbOfFin rfl
    let q := ∏ i ∈ univ.filter (fun i : Fin Q.primeFactors.card => 7 ≤ i.val),
      R i ^ Q.factorization (R i)
    (∑ d ∈ q.divisors.erase 1, (1 : ℚ) / d) ≤ (1 : ℚ) / 28 →
      (1 : ℚ) / 70000 <
        (((range Q).filter fun x : ℕ => ∀ i, ¬ (n i : ℤ) ∣ (x : ℤ) - a i).card : ℚ) / Q := by
  sorry

/-- Corollary 11. If `Q` has exactly nine distinct prime factors and the eighth
smallest (index `7`) is at least `59`, then the fraction of residues modulo `Q`
missed by all classes exceeds `1/70000`, regardless of the nine exponents. -/
theorem nine_density {ι : Type} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hn : ∀ i, 1 < n i) (ho : ∀ i, Odd (n i)) (hi : Function.Injective n) :
    let Q := univ.lcm n
    let R : Fin Q.primeFactors.card → ℕ := Q.primeFactors.orderEmbOfFin rfl
    ∀ hk : Q.primeFactors.card = 9,
    59 ≤ R ⟨7, lt_of_lt_of_eq (Nat.lt_succ_of_le (Nat.le_succ 7)) hk.symm⟩ →
    (1 : ℚ) / 70000 <
      (((range Q).filter fun x : ℕ => ∀ i, ¬ (n i : ℤ) ∣ (x : ℤ) - a i).card : ℚ) / Q := by
  sorry

/-- Theorem 3. Given a cover whose least common multiple `Q` has weight `W`,
there is a coverable product `N` of powers of the first `K` odd primes, with
`max(9, rank(Q)) ≤ K ≤ W`. Its exponents sum to `W` and each satisfies
`1 ≤ b i ≤ floor((P K - 1) / P i)`. The rank and numerical period can increase:
the lower bound of nine applies to the replacement, not to the original rank. -/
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
  sorry

/-- Corollary 14. For every natural number `m`, a cover with actual lcm of weight
exactly `m` exists if and only if some product of powers of the first `K` odd primes
is coverable, with `9 ≤ K ≤ m`, positive exponents at most their caps and exponent
sum `m`. The candidate list is finite and empty for `m < 9`. In the reverse direction
the divisor moduli include `N` itself, so their lcm equals `N`, not just a divisor. -/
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
  sorry

/-- Section 7, after Corollary 14. Every finite family with distinct odd moduli
greater than one misses an integer if and only if, for every `k ≥ 9`, the standard
period `B` formed from the first `k` odd primes with all exponents at their caps
is not coverable. That is, every assignment of one class per divisor `d > 1` of `B`
misses some `x` in `[0, B)`. Passing to the full caps need not preserve weight.
This equivalence proves neither side separately. -/
theorem standard_periods :
    (∀ {ι : Type} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ),
      (∀ i, 1 < n i) → (∀ i, Odd (n i)) → Function.Injective n →
      ∃ z : ℤ, ∀ i, ¬ (n i : ℤ) ∣ z - a i) ↔
    (let P : ℕ → ℕ := Nat.rec 3 (fun _ p => Nat.find (Nat.exists_infinite_primes (p+1)))
     ∀ k ≥ 9, ∀ r : ℕ → ℕ,
       let B := ∏ i : Fin k, P i.val ^ ((P k - 1) / P i.val)
       ((range B).filter fun x => ∀ d ∈ B.divisors.erase 1, x % d ≠ r d % d).Nonempty) := by
  sorry

end OddCover
