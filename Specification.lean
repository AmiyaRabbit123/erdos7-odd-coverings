module

public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Rat.Lemmas

@[expose] public section

/-! Independent statement vocabulary. Each target is a proposition, not an
assumption. See checks/Match.lean for the proofs applied at these types. -/
namespace Specification
open Finset

noncomputable def prime : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 3 (fun _ p => Nat.find (Nat.exists_infinite_primes (p+1)))

def factor (Q : ℕ) : Fin Q.primeFactors.card → ℕ := Q.primeFactors.orderEmbOfFin rfl

noncomputable def compressed (Q : ℕ) :=
  ∏ i : Fin Q.primeFactors.card, prime i.val ^ Q.factorization (factor Q i)

def tail (Q : ℕ) :=
  ∏ i ∈ univ.filter (fun i : Fin Q.primeFactors.card => 7 ≤ i.val),
    factor Q i ^ Q.factorization (factor Q i)

def mass (q : ℕ) := ∑ d ∈ q.divisors.erase 1, (1 : ℚ) / d

def misses (N : ℕ) (r : ℕ → ℕ) :=
  (range N).filter fun x => ∀ d ∈ N.divisors.erase 1, x % d ≠ r d % d

noncomputable def cap (k : ℕ) (i : Fin k) : ℕ := (prime k - 1) / prime i.val

def family (conclusion : ∀ {ι : Type} [Fintype ι], (ι → ℕ) → (ι → ℤ) → Prop) : Prop :=
  ∀ {ι : Type} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ),
    (∀ i, 1 < n i) → (∀ i, Odd (n i)) → Function.Injective n → conclusion n a

def covers {ι : Type} (n : ι → ℕ) (a : ι → ℤ) : Prop :=
  ∀ z : ℤ, ∃ i, (n i : ℤ) ∣ z - a i

def density {ι : Type} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ) : ℚ :=
  let Q := univ.lcm n
  (((range Q).filter fun x : ℕ => ∀ i, ¬ (n i : ℤ) ∣ (x : ℤ) - a i).card : ℚ) / Q

def period_bound := family fun n a => covers n a → 2000000000000000 < univ.lcm n

def compressed_density := family fun n a =>
  compressed (univ.lcm n) ≤ 2000000000000000 → (1 : ℚ) / 5000000 < density n a

def tail_mass := family fun n a => covers n a → (1 : ℚ) / 28 < mass (tail (univ.lcm n))

def tail_density := family fun n a =>
  mass (tail (univ.lcm n)) ≤ (1 : ℚ) / 28 → (1 : ℚ) / 70000 < density n a

def nine_density := family fun n a =>
  let Q := univ.lcm n
  ∀ hk : Q.primeFactors.card = 9, 59 ≤ factor Q ⟨7, by omega⟩ → (1 : ℚ) / 70000 < density n a

def weight_preserving := family fun n a => covers n a →
  let Q := univ.lcm n
  let W := ∑ p ∈ Q.primeFactors, Q.factorization p
  ∃ K : ℕ, max 9 Q.primeFactors.card ≤ K ∧ K ≤ W ∧ ∃ b : Fin K → ℕ,
    (∑ i, b i) = W ∧ (∀ i, 1 ≤ b i ∧ b i ≤ cap K i) ∧
    ∃ r : ℕ → ℕ, misses (∏ i : Fin K, prime i.val ^ b i) r = ∅

def fixed_weight (m : ℕ) :=
  (∃ (ι : Type) (_inst : Fintype ι) (n : ι → ℕ) (a : ι → ℤ),
    (∀ i, 1 < n i) ∧ (∀ i, Odd (n i)) ∧ Function.Injective n ∧ covers n a ∧
    (∑ p ∈ (univ.lcm n).primeFactors, (univ.lcm n).factorization p) = m) ↔
  ∃ K : ℕ, 9 ≤ K ∧ K ≤ m ∧ ∃ b : Fin K → ℕ,
    (∑ i, b i) = m ∧ (∀ i, 1 ≤ b i ∧ b i ≤ cap K i) ∧
    ∃ r : ℕ → ℕ, misses (∏ i : Fin K, prime i.val ^ b i) r = ∅

def standard_periods :=
  (family fun n a => ∃ z : ℤ, ∀ i, ¬ (n i : ℤ) ∣ z - a i) ↔
  ∀ k ≥ 9, ∀ r : ℕ → ℕ, (misses (∏ i : Fin k, prime i.val ^ cap k i) r).Nonempty

end Specification
