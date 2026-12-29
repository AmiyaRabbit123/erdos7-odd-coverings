module

public import Erdos7.SieveTwelve
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

/-! Sort the actual prime divisors and compare them by rank. This file
does not assume any factorization or compressed profile as input. -/

namespace OddSieve
open Finset Twelve

variable {k Q : ℕ}

theorem sorted_factors (hQ : Q ≠ 0) (ho : Odd Q) (hk : Q.primeFactors.card = k) :
    ∃ P e : Fin k → ℕ, StrictMono P ∧ (∀ i, Nat.Prime (P i)) ∧ (∀ i, 2 < P i) ∧
      (∀ i, 1 ≤ e i) ∧ Q = period P e := by
  let P := Q.primeFactors.orderEmbOfFin hk
  have hm (i : Fin k) : P i ∈ Q.primeFactors := orderEmbOfFin_mem _ hk i
  have hp (i : Fin k) := Nat.prime_of_mem_primeFactors (hm i)
  have hd (i : Fin k) := Nat.dvd_of_mem_primeFactors (hm i)
  refine ⟨P, fun i => Q.factorization (P i), P.strictMono, hp, ?_, ?_, ?_⟩
  · intro i
    have hlo := (hp i).two_le
    have hh := hd i
    rw [Nat.odd_iff] at ho
    exact lt_of_le_of_ne hlo (fun he => by rw [← he] at hh; omega)
  · exact fun i => (hp i).factorization_pos_of_dvd hQ (hd i)
  · calc
      Q = ∏ p ∈ Q.primeFactors, p ^ Q.factorization p := Nat.prod_primeFactors_pow_factorization hQ
      _ = period P (fun i => Q.factorization (P i)) := by
        unfold period
        rw [← image_orderEmbOfFin_univ Q.primeFactors hk, prod_image]
        exact P.injective.injOn

theorem rank_lower {P : Fin k → ℕ} (hs : StrictMono P) (hp : ∀ i, Nat.Prime (P i))
    (ho : ∀ i, 2 < P i) (i : Fin k) (hi : i.val < 13) : small i.val ≤ P i := by
  have tab : ∀ j : Fin 13,
      ((range (small j.val)).filter fun n => 2 < n ∧ n.Prime).card ≤ j.val := by decide
  by_contra! h
  let g (j : Fin (i.val+1)) : Fin k := ⟨j.val, lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) i.isLt⟩
  have hb : (univ : Finset (Fin (i.val+1))).card ≤
      ((range (small i.val)).filter fun n => 2 < n ∧ n.Prime).card := by
    apply card_le_card_of_injOn (fun j => P (g j))
    · intro j _
      have hj : g j ≤ i := Nat.le_of_lt_succ j.isLt
      exact mem_filter.mpr ⟨mem_range.mpr ((hs.monotone hj).trans_lt h), ho _, hp _⟩
    · exact fun _ _ _ _ he => Fin.ext (congrArg (@Fin.val k) (hs.injective he))
  have hh : i.val + 1 ≤ i.val := by simpa using hb.trans (tab ⟨i.val,hi⟩)
  omega

theorem rank_max (ho : Odd Q) (hb : Q ≤ 2000000000000000) : Q.primeFactors.card ≤ 12 := by
  have hQ : Q ≠ 0 := by rw [Nat.odd_iff] at ho; omega
  obtain ⟨P, e, hs, hp, hgt, he, hfact⟩ := sorted_factors hQ ho rfl
  by_contra! hk
  let f := fun i : Fin 13 => (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin Q.primeFactors.card)
  have hd : ∏ i, P (f i) ∣ Q := by
    apply prod_dvd_of_pairwise_coprime_exact
    · intro i _
      exact dvd_trans (dvd_pow_self _ (Nat.ne_of_gt (he (f i))))
        ((dvd_prod_of_mem (fun j => P j ^ e j) (mem_univ (f i))).trans (dvd_of_eq hfact.symm))
    · intro i _ j _ hij
      apply (Nat.coprime_primes (hp _) (hp _)).mpr
      exact fun heq => hij (Fin.ext (congrArg (@Fin.val Q.primeFactors.card) (hs.injective heq)))
  have hbig : 2000000000000000 < ∏ i : Fin 13, small i.val := by decide
  exact (not_lt_of_ge hb) (hbig.trans_le ((finset_prod_le_exact
    (fun i _ => rank_lower hs hp hgt (f i) i.isLt)).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hQ) hd)))

variable {ι : Type} [Fintype ι]

theorem rank_ge_twelve_density (n : ι → ℕ) (a : ι → ℤ) (hn : ∀ i, 1 < n i)
    (hinj : Function.Injective n) (hd : ∀ i, n i ∣ Q) (ho : Odd Q)
    (hb : Q ≤ 2000000000000000) (hk : 12 ≤ Q.primeFactors.card) :
    Q < 5000000 * (survivors Q n a).card := by
  have hQ : Q ≠ 0 := by rw [Nat.odd_iff] at ho; omega
  obtain ⟨P, e, hs, hp, hgt, he, hfact⟩ := sorted_factors hQ ho (le_antisymm (rank_max ho hb) hk)
  have hle (i : Fin 12) : base i ≤ P i := rank_lower hs hp hgt i (by omega)
  have hm : period base e ≤ period P e := finset_prod_le_exact
    fun i _ => Nat.pow_le_pow_left (hle i) (e i)
  exact Twelve.compressed P e hp hs.injective hle he hQ (dvd_of_eq hfact)
    (hm.trans (hfact.ge.trans hb)) n a hn hinj hd

theorem odd_covering_rank_ge_twelve (n : ι → ℕ) (a : ι → ℤ) (hn : ∀ i, 1 < n i)
    (hodd : ∀ i, Odd (n i)) (hinj : Function.Injective n)
    (hcov : ∀ x : ℤ, ∃ i, (n i : ℤ) ∣ x - a i)
    (hk : 12 ≤ (univ.lcm n).primeFactors.card) : 2000000000000000 < univ.lcm n := by
  by_contra! hb
  have hd : univ.lcm n ∣ ∏ i, n i := lcm_dvd fun i _ => dvd_prod_of_mem n (mem_univ i)
  have ho : Odd (univ.lcm n) := by
    have hprod : Odd (∏ i, n i) := prod_induction _ Odd (fun _ _ => Odd.mul) odd_one (fun i _ => hodd i)
    rw [Nat.odd_iff] at hprod ⊢
    by_contra h
    have ht : 2 ∣ univ.lcm n := by omega
    have := ht.trans hd
    omega
  have hg := rank_ge_twelve_density n a hn hinj (fun i => dvd_lcm (mem_univ i)) ho hb hk
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (survivors (univ.lcm n) n a).card by omega)
  obtain ⟨i, hi⟩ := hcov x
  exact (mem_filter.mp hx).2 i hi

end OddSieve
