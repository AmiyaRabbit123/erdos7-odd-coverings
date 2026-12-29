module

public import Erdos7.SieveBound

@[expose] public section

/-! Canonical compression of the actual period, with no rank assumption.
The i-th smallest prime factor retains its own exponent. -/

namespace OddSieve
open Finset

noncomputable def oddPrimeAt : ℕ → ℕ
  | 0 => 3
  | i+1 => Nat.find (Nat.exists_infinite_primes (oddPrimeAt i + 1))

theorem oddPrimeAt_prime (i : ℕ) : (oddPrimeAt i).Prime := by
  cases i with
  | zero => exact Nat.prime_three
  | succ i => exact (Nat.find_spec (Nat.exists_infinite_primes (oddPrimeAt i + 1))).2

theorem oddPrimeAt_strict : StrictMono oddPrimeAt := by
  apply strictMono_nat_of_lt_succ
  intro i
  exact (Nat.find_spec (Nat.exists_infinite_primes (oddPrimeAt i + 1))).1

theorem oddPrimeAt_gt (i : ℕ) : 2 < oddPrimeAt i :=
  lt_of_lt_of_le (show 2 < oddPrimeAt 0 by change 2 < 3; decide)
    (oddPrimeAt_strict.monotone (Nat.zero_le i))

theorem oddPrimeAt_le {k : ℕ} {P : Fin k → ℕ} (hs : StrictMono P)
    (hp : ∀ i, Nat.Prime (P i)) (hgt : ∀ i, 2 < P i) (i : Fin k) : oddPrimeAt i.val ≤ P i := by
  obtain ⟨i,hi⟩ := i
  induction i with
  | zero => exact hgt ⟨0,hi⟩
  | succ i ih =>
    have hi' : i < k := by omega
    have hle := (ih hi').trans_lt (hs (show (⟨i,hi'⟩ : Fin k) < ⟨i+1,hi⟩ from Nat.lt_succ_self i))
    exact Nat.find_min' (Nat.exists_infinite_primes (oddPrimeAt i + 1)) ⟨hle,hp _⟩

def rankedFactor (Q : ℕ) : Fin Q.primeFactors.card → ℕ := Q.primeFactors.orderEmbOfFin rfl

noncomputable def compressedPeriod (Q : ℕ) :=
  period (fun i : Fin Q.primeFactors.card => oddPrimeAt i.val)
    (fun i => Q.factorization (rankedFactor Q i))

theorem ranked_data {Q : ℕ} (ho : Odd Q) :
    StrictMono (rankedFactor Q) ∧ (∀ i, Nat.Prime (rankedFactor Q i)) ∧
    (∀ i, 2 < rankedFactor Q i) ∧ Q = period (rankedFactor Q) (fun i => Q.factorization (rankedFactor Q i)) := by
  have hm (i) : rankedFactor Q i ∈ Q.primeFactors := orderEmbOfFin_mem _ rfl i
  have hp (i) := Nat.prime_of_mem_primeFactors (hm i)
  have hs : StrictMono (rankedFactor Q) := (Q.primeFactors.orderEmbOfFin rfl).strictMono
  refine ⟨hs,hp,?_,?_⟩
  · intro i
    have hd := Nat.dvd_of_mem_primeFactors (hm i)
    rw [Nat.odd_iff] at ho
    exact lt_of_le_of_ne (hp i).two_le (fun he => by rw [← he] at hd; omega)
  · calc
      Q = ∏ p ∈ Q.primeFactors, p ^ Q.factorization p := Nat.prod_primeFactors_pow_factorization
        (by rw [Nat.odd_iff] at ho; omega)
      _ = _ := by
        unfold period
        conv_lhs => rw [← image_orderEmbOfFin_univ Q.primeFactors rfl,
          prod_image (Q.primeFactors.orderEmbOfFin rfl).injective.injOn]
        rfl

theorem compressedPeriod_le {Q : ℕ} (ho : Odd Q) : compressedPeriod Q ≤ Q := by
  obtain ⟨hs,hp,hgt,he⟩ := ranked_data ho
  refine le_trans ?_ he.ge
  unfold compressedPeriod period
  exact finset_prod_le_exact fun i _ => Nat.pow_le_pow_left (oddPrimeAt_le hs hp hgt i) _

theorem compressedPeriod_odd (Q : ℕ) : Odd (compressedPeriod Q) := by
  unfold compressedPeriod period
  exact prod_induction _ Odd (fun _ _ => Odd.mul) odd_one (fun i _ =>
    ((oddPrimeAt_prime i.val).odd_of_ne_two (oddPrimeAt_gt i.val).ne').pow)

theorem density_of_compressedPeriod {Q : ℕ} (ho : Odd Q)
    (hb : compressedPeriod Q ≤ 2000000000000000) : DensityAt Q := by
  intro ι _ n a hn hinj hd
  obtain ⟨hs,hp,hgt,he⟩ := ranked_data ho
  have hQ : 0 < Q := by rw [Nat.odd_iff] at ho; omega
  have hN := compressedPeriod_odd Q
  have hpos : compressedPeriod Q ≠ 0 := by rw [Nat.odd_iff] at hN; omega
  let G := compressedPeriod Q / 5000000 + 1
  have hgap : compressedPeriod Q < 5000000 * G := by unfold G; omega
  have hmiss (r : ℕ → ℕ) : G ≤ (TowerGrid.missed (compressedPeriod Q) (divis (compressedPeriod Q)) r).card := by
    have := DensityAt.completed (bounded_density _ hN hb) r
    unfold G
    omega
  refine density_strict hQ hgap (compressed_density (fun i => Q.factorization (rankedFactor Q i))
    (p := fun i => oddPrimeAt i.val) (fun i => (oddPrimeAt_prime i.val).one_lt)
    (oddPrimeAt_le hs hp hgt) hp ?_ ?_ n a hQ.ne' hpos hn hinj hd (dvd_of_eq he) dvd_rfl hmiss)
  · intro i j hij
    exact (Nat.coprime_primes (oddPrimeAt_prime _) (oddPrimeAt_prime _)).mpr
      (fun eq => hij (Fin.ext (oddPrimeAt_strict.injective eq)))
  · exact fun i j hij => (Nat.coprime_primes (hp i) (hp j)).mpr (hs.injective.ne hij)

variable {ι : Type} [Fintype ι]

theorem odd_distinct_uncovered_fraction (n : ι → ℕ) (a : ι → ℤ)
    (hn : ∀ i, 1 < n i) (hodd : ∀ i, Odd (n i)) (hinj : Function.Injective n)
    (hb : compressedPeriod (univ.lcm n) ≤ 2000000000000000) :
    (1 : ℚ) / 5000000 < ((survivors (univ.lcm n) n a).card : ℚ) / univ.lcm n := by
  have ho := odd_lcm hodd
  have hg := density_of_compressedPeriod ho hb n a hn hinj (fun i => dvd_lcm (mem_univ i))
  have hpos : 0 < univ.lcm n := by rw [Nat.odd_iff] at ho; omega
  rw [div_lt_div_iff₀ (by norm_num) (by exact_mod_cast hpos),one_mul,mul_comm]
  exact_mod_cast hg

theorem odd_covering_compressed_bound (n : ι → ℕ) (a : ι → ℤ)
    (hn : ∀ i, 1 < n i) (hodd : ∀ i, Odd (n i)) (hinj : Function.Injective n)
    (hcov : ∀ x : ℤ, ∃ i, (n i : ℤ) ∣ x - a i) :
    2000000000000000 < compressedPeriod (univ.lcm n) ∧ compressedPeriod (univ.lcm n) ≤ univ.lcm n := by
  refine ⟨?_,compressedPeriod_le (odd_lcm hodd)⟩
  by_contra! hb
  have hg := density_of_compressedPeriod (odd_lcm hodd) hb n a hn hinj (fun i => dvd_lcm (mem_univ i))
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (survivors (univ.lcm n) n a).card by omega)
  obtain ⟨i,hi⟩ := hcov x
  exact (mem_filter.mp hx).2 i hi

end OddSieve
