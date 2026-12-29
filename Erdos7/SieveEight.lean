module

public import Erdos7.SieveFused

@[expose] public section

/-! The first five heights are unrestricted. The last three coordinates
are squarefree. This also settles the first weight-preserving spread box. -/

namespace OddSieve.Fused
open Finset

def num (i : Fin 8) := if 5 ≤ i.val then basis 8 i + 1 else basis 8 i
def den (i : Fin 8) := if 5 ≤ i.val then basis 8 i else basis 8 i - 1

theorem growth (f : Fin 8 → ℕ) (hf : ∀ i, 5 ≤ i.val → f i = 1) :
    capacity (period (basis 8) f) * (∏ i, den i) ≤ period (basis 8) f * (∏ i, num i) := by
  have hp := basis_primes (by decide : 8 ≤ 13)
  rw [capacity_period hp (basis_inj (by decide)),period,← prod_mul_distrib,← prod_mul_distrib]
  apply finset_prod_le_exact
  intro i _
  by_cases hi : 5 ≤ i.val
  · simp only [num,den,hi,ite_true,hf i hi,geom,pow_zero,pow_one,add_zero]
    exact le_of_eq (by ring)
  · simp only [num,den,hi,ite_false]
    have hg := geometric_identity (hp i) (f i)
    have he : basis 8 i ^ f i * basis 8 i =
        basis 8 i ^ f i * (basis 8 i - 1) + basis 8 i ^ f i := by
      rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (hp i).one_lt.le]
    rw [add_mul,he]
    omega

theorem gap : target * ((∏ i, den i) + 60000 * (∏ i, num i)) <
    60000 * (∏ i, den i) * (lower + capacity target) := by
  rw [target,capacity_period (basis_primes (by decide : 8 ≤ 13)) (basis_inj (by decide))]
  decide +kernel

theorem cone (e : Fin 8 → ℕ) (he : ∀ i, 5 ≤ i.val → e i ≤ 1) :
    ∃ M, M ≠ 0 ∧ period (basis 8) e ∣ M ∧ ∀ r, M < 60000 * (holes M r).card := by
  let f (i : Fin 8) := max (cut i) (e i)
  have hf (i : Fin 8) (hi : 5 ≤ i.val) : f i = 1 := by
    have ht : ∀ j : Fin 8, 5 ≤ j.val → cut j = 1 := by decide
    rw [show f i = max (cut i) (e i) from rfl,ht i hi,max_eq_left (he i hi)]
  have hn (a : Fin 8 → ℕ) : period (basis 8) a ≠ 0 := prod_ne_zero_iff.mpr fun i _ =>
    pow_ne_zero _ (basis_primes (by decide) i).ne_zero
  have hd : target ∣ period (basis 8) f := prod_dvd_prod_of_dvd _ _ fun i _ =>
    Nat.pow_dvd_pow _ (le_max_left _ _)
  exact ⟨_,hn f,prod_dvd_prod_of_dvd _ _ (fun i _ => Nat.pow_dvd_pow _ (le_max_right _ _)),
    height_certificate (N := target) (G := lower) (D := 60000) (hn cut) (hn f) hd
      (growth f hf) target_bound gap⟩

theorem eight_density {ι : Type} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hn : ∀ i, 1 < n i) (hinj : Function.Injective n) (P e : Fin 8 → ℕ)
    (hs : StrictMono P) (hp : ∀ i, Nat.Prime (P i)) (ho : ∀ i, 2 < P i)
    (hd : ∀ i, n i ∣ period P e) (he : ∀ i, 5 ≤ i.val → e i ≤ 1) :
    univ.lcm n < 60000 * (survivors (univ.lcm n) n a).card := by
  have hQ : univ.lcm n ≠ 0 := lcm_ne_zero_iff.mpr fun i _ => (Nat.zero_lt_one.trans (hn i)).ne'
  have hb := basis_primes (by decide : 8 ≤ 13)
  obtain ⟨M,hM,hdm,hmiss⟩ := cone e he
  have hg (r : ℕ → ℕ) : M / 60000 + 1 ≤ (holes M r).card := by
    exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (by decide : 0 < 60000)).mpr
      ((hmiss r).trans_eq (mul_comm _ _)))
  have hgap : M < 60000 * (M / 60000 + 1) := by omega
  exact density_strict (Nat.pos_of_ne_zero hQ) hgap (compressed_density e
    (fun i => (hb i).one_lt) (fun i => rank_lower hs hp ho i (by omega)) hp
    (fun i j h => (Nat.coprime_primes (hb i) (hb j)).mpr ((basis_inj (by decide)).ne h))
    (fun i j h => (Nat.coprime_primes (hp i) (hp j)).mpr (hs.injective.ne h))
    n a hQ hM hn hinj (fun i => dvd_lcm (mem_univ i)) (lcm_dvd (fun i _ => hd i)) hdm hg)

theorem eight_obstruction {ι : Type} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hn : ∀ i, 1 < n i) (ho : ∀ i, Odd (n i)) (hi : Function.Injective n)
    (hc : ∀ z : ℤ, ∃ i, (n i : ℤ) ∣ z - a i) (hk : (univ.lcm n).primeFactors.card = 8) :
    ∃ i : Fin (univ.lcm n).primeFactors.card, 5 ≤ i.val ∧
      2 ≤ (univ.lcm n).factorization (rankedFactor (univ.lcm n) i) := by
  by_contra! h
  obtain ⟨hs,hp,hgt,hq⟩ := ranked_data (odd_lcm ho)
  have apply8 {k : ℕ} (hk' : k = 8) (P e : Fin k → ℕ) (hs' : StrictMono P)
      (hp' : ∀ i, Nat.Prime (P i)) (ho' : ∀ i, 2 < P i) (heq : univ.lcm n = period P e)
      (he : ∀ i, 5 ≤ i.val → e i < 2) : False := by
    subst k
    have hd (i : ι) : n i ∣ period P e := heq ▸ dvd_lcm (mem_univ i)
    have hg := eight_density n a hn hi P e hs' hp' ho' hd (fun i h => Nat.le_of_lt_succ (he i h))
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (survivors (univ.lcm n) n a).card by omega)
    obtain ⟨i,hit⟩ := hc x
    exact (mem_filter.mp hx).2 i hit
  exact apply8 hk _ _ hs hp hgt hq h

theorem primes_nine (i : Fin 9) : oddPrimeAt i.val = basis 9 i := by
  have hs : StrictMono (basis 9) := by
    have h : ∀ j k : Fin 9, j < k → basis 9 j < basis 9 k := by decide
    exact fun {j k} => h j k
  exact le_antisymm (oddPrimeAt_le hs (basis_primes (by decide)) (by decide) i)
    (rank_lower (P := Shell.primes 9) (fun {_ _} h => oddPrimeAt_strict h)
      Spread.isPrime (fun j => oddPrimeAt_gt j.val) i (by omega))

theorem box_eight : Spread.boxAt 8 = 22435507995972946875 := by
  have he : Shell.primes 8 = basis 8 := funext fun i => primes_nine ⟨i.val,by omega⟩
  have hd : oddPrimeAt 8 = 29 := primes_nine ⟨8,by decide⟩
  unfold Spread.boxAt Spread.cap
  rw [he,hd]
  decide +kernel

theorem eight_holes (r : ℕ → ℕ) : (holes (Spread.boxAt 8) r).Nonempty := by
  have hd : Spread.boxAt 8 ∣ target := by rw [box_eight]; decide +kernel
  by_contra! h
  obtain ⟨_,f,hf⟩ := Spread.raise ⟨Spread.boxAt_odd 8,r,h⟩ hd
    (basis_odd (by decide) cut)
  have hg := target_bound f
  rw [hf,card_empty] at hg
  exact (by decide : ¬ lower ≤ 0) hg

theorem erdos7_iff_from_nine :
    (∀ {ι : Type} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ),
      (∀ i, 1 < n i) → (∀ i, Odd (n i)) → Function.Injective n →
      ∃ z : ℤ, ∀ i, ¬ (n i : ℤ) ∣ z - a i) ↔
    (∀ k ≥ 9, ∀ r, (holes (Spread.boxAt k) r).Nonempty) := by
  rw [Spread.erdos7_iff_spread]
  refine ⟨fun h k hk => h k (by omega),fun h k hk => ?_⟩
  rcases hk.eq_or_lt with rfl | hl
  · exact eight_holes
  · exact h k hl

end OddSieve.Fused
