module

public import Erdos7.SieveExceptions
public import Erdos7.SieveSmallTests
public import Erdos7.SieveMiddleTests
public import Erdos7.SieveElevenTests

@[expose] public section

namespace OddSieve
open Finset Twelve

theorem ordinary_ranks {k : ℕ} (hk : k ≤ 11) (h0 : 0 < k) (hs : ¬ (8 ≤ k ∧ k ≤ 10)) :
    runRank k = true := by
  have h : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 11 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact scan_one
  · exact scan_two
  · exact scan_three
  · exact scan_four
  · exact scan_five
  · exact scan_six
  · exact scan_seven
  · exact scan_eleven

theorem ordinary_density {ι : Type} [Fintype ι] {Q : ℕ} (n : ι → ℕ) (a : ι → ℤ)
    (hn : ∀ i, 1 < n i) (hinj : Function.Injective n) (hd : ∀ i, n i ∣ Q) (ho : Odd Q)
    (hb : Q ≤ 2000000000000000) (hr : ¬ (8 ≤ Q.primeFactors.card ∧ Q.primeFactors.card ≤ 10)) :
    Q < 5000000 * (survivors Q n a).card := by
  by_cases h : 12 ≤ Q.primeFactors.card
  · exact rank_ge_twelve_density n a hn hinj hd ho hb h
  by_cases hz : Q.primeFactors.card = 0
  · have hQ : Q ≠ 0 := by rw [Nat.odd_iff] at ho; omega
    obtain ⟨P,e,_,_,_,_,hfact⟩ := sorted_factors hQ ho hz
    have h1 : Q = 1 := by simpa [period] using hfact
    subst Q
    have hcount := start.integer n a hn hinj (lcm_dvd (fun i _ => hd i))
    exact lt_of_lt_of_le (by decide : 1 < 5000000 * 1) (Nat.mul_le_mul_left _ hcount)
  exact scan_density n a hn hinj hd ho hb rfl (Nat.pos_of_ne_zero hz)
    (ordinary_ranks (by omega) (by omega) hr)

/-- Transfer a counterexample without assuming that the infimum over the
infinitely many residue functions is attained. -/
theorem pullback_witness {ι : Type} [Fintype ι] {k Q N : ℕ} {P e : Fin k → ℕ}
    (hk : k ≤ 12) (hs : StrictMono P) (hp : ∀ i, Nat.Prime (P i)) (hgt : ∀ i, 2 < P i)
    (hQ : Q ≠ 0) (hfact : Q = period P e) (hN : N ≠ 0) (hdN : period (basis k) e ∣ N)
    (n : ι → ℕ) (a : ι → ℤ) (hn : ∀ i, 1 < n i) (hinj : Function.Injective n)
    (hd : ∀ i, n i ∣ Q) : ∃ r,
      Q * (TowerGrid.missed N (divis N) r).card ≤ N * (survivors Q n a).card := by
  by_contra! h
  let G := N * (survivors Q n a).card / Q + 1
  have hm (r : ℕ → ℕ) : G ≤ (TowerGrid.missed N (divis N) r).card := by
    apply Nat.succ_le_of_lt
    exact (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hQ)).mpr
      ((h r).trans_eq (mul_comm _ _))
  have ht : ∀ i : Fin 12, 1 < base i := by decide
  have hc : ∀ i j, i ≠ j → (base i).Coprime (base j) := by decide
  let f (i : Fin k) : Fin 12 := ⟨i.val, i.isLt.trans_le hk⟩
  have hc' : Pairwise fun i j => Nat.Coprime (basis k i) (basis k j) := by
    intro i j hij
    exact hc (f i) (f j) fun he => hij (Fin.ext (congrArg (@Fin.val 12) he))
  have hh := compressed_density e (p := basis k) (fun i => ht (f i))
    (fun i => rank_lower hs hp hgt i (by omega)) hp hc'
    (fun i j hij => (Nat.coprime_primes (hp i) (hp j)).mpr (hs.injective.ne hij))
    n a hQ hN hn hinj hd (dvd_of_eq hfact) hdN hm
  rw [mul_comm] at hh
  exact (Nat.not_succ_le_self _) ((Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hQ)).mpr hh)

theorem exception_properties : ∀ N ∈ exceptions, 0 < N ∧ N % 2 = 1 ∧ N ≤ 2000000000000000 := by
  decide

def DensityAt (Q : ℕ) : Prop := ∀ {ι : Type} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ),
  (∀ i, 1 < n i) → Function.Injective n → (∀ i, n i ∣ Q) → Q < 5000000 * (survivors Q n a).card

theorem DensityAt.completed {N : ℕ} (h : DensityAt N) (r : ℕ → ℕ) :
    N < 5000000 * (TowerGrid.missed N (divis N) r).card := by
  let n : ↥(divis N) → ℕ := Subtype.val
  have hn (i : ↥(divis N)) : 1 < n i := by
    obtain ⟨hne, hi⟩ := mem_erase.mp i.property
    have hpos := Nat.pos_of_mem_divisors hi
    exact lt_of_le_of_ne hpos (Ne.symm hne)
  have hg := h n (fun i => (r (n i) : ℤ)) hn Subtype.val_injective
    (fun i => (Nat.mem_divisors.mp (mem_erase.mp i.property).2).1)
  refine hg.trans_le (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro x hx
  obtain ⟨hx,hmiss⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hx, fun d hd he => hmiss ⟨d,hd⟩ ?_⟩
  exact Nat.modEq_iff_dvd.mp (show x ≡ r d [MOD d] from he).symm

theorem odd_lcm {ι : Type} [Fintype ι] {n : ι → ℕ} (hodd : ∀ i, Odd (n i)) :
    Odd (univ.lcm n) := by
  have hd : univ.lcm n ∣ ∏ i, n i := lcm_dvd fun i _ => dvd_prod_of_mem n (mem_univ i)
  have hprod : Odd (∏ i, n i) := prod_induction _ Odd (fun _ _ => Odd.mul) odd_one (fun i _ => hodd i)
  rw [Nat.odd_iff] at hprod ⊢
  by_contra h
  have ht : 2 ∣ univ.lcm n := by omega
  have := ht.trans hd
  omega

end OddSieve
