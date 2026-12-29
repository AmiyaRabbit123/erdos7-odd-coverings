module

public import Erdos7.SieveExchange

@[expose] public section

/-! Transfer just one repeated digit to a fresh prime. The numerical
period can grow. Instead the number of prime digits stays fixed, while
the support grows by one, so the transfer must eventually stop. -/

namespace OddSieve.Spread
open Finset Shell

variable {k : ℕ} {a : Fin k → ℕ}

noncomputable def cap (k : ℕ) (i : Fin k) : ℕ := (oddPrimeAt k - 1) / primes k i
noncomputable def boxAt (k : ℕ) : ℕ := period (primes k) (cap k)

theorem isPrime (i : Fin k) : (primes k i).Prime := oddPrimeAt_prime i.val

theorem isOdd (i : Fin k) : Odd (primes k i) :=
  (isPrime i).odd_of_ne_two (oddPrimeAt_gt i.val).ne'

theorem cap_pos (i : Fin k) : 1 ≤ cap k i := by
  apply (Nat.le_div_iff_mul_le (isPrime i).pos).mpr
  rw [one_mul]
  exact Nat.le_pred_of_lt (oddPrimeAt_strict i.isLt)

theorem boxAt_odd (k : ℕ) : Odd (boxAt k) := by
  unfold boxAt period
  exact prod_induction _ Odd (fun _ _ => Odd.mul) odd_one fun i _ => (isOdd i).pow

theorem raise {A B : ℕ} (hc : AdmitsCover A) (hd : A ∣ B) (ho : Odd B) : AdmitsCover B := by
  obtain ⟨ha,r,hr⟩ := hc
  have hb : B ≠ 0 := by rw [Nat.odd_iff] at ho; omega
  refine ⟨ho,r,(full_iff hb).mpr ?_⟩
  intro x
  obtain ⟨d,hd',hit⟩ := (full_iff (show A ≠ 0 by rw [Nat.odd_iff] at ha; omega)).mp hr x
  obtain ⟨hne,hdiv⟩ := mem_erase.mp hd'
  exact ⟨d,mem_erase.mpr ⟨hne,Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hdiv).1.trans hd,hb⟩⟩,hit⟩

theorem transfer (hc : AdmitsCover (period (primes k) a)) (ha : ∀ j, 1 ≤ a j)
    (i : Fin k) (hi : cap k i < a i) :
    ∃ b : Fin (k+1) → ℕ, AdmitsCover (period (primes (k+1)) b) ∧
      (∀ j, 1 ≤ b j) ∧ (∑ j, b j) = ∑ j, a j := by
  let p := primes k i
  let D := oddPrimeAt k
  let f := a i - 1
  let M := ∏ j ∈ univ.erase i, primes k j ^ a j
  have hpos := cap_pos i
  have he : a i = f + 1 := by unfold f; omega
  have hm : Odd M := prod_induction _ Odd (fun _ _ => Odd.mul) odd_one fun j _ => (isOdd j).pow
  have co : M.Coprime p := by
    apply Nat.Coprime.prod_left
    intro j hj
    exact ((Nat.coprime_primes (isPrime j) (isPrime i)).mpr
      (fun h => (mem_erase.mp hj).1 (Fin.ext (oddPrimeAt_strict.injective h)))).pow_left _
  have hD : D.Prime := oddPrimeAt_prime k
  have cop (j : Fin k) : D.Coprime (primes k j) :=
    (Nat.coprime_primes hD (isPrime j)).mpr (oddPrimeAt_strict j.isLt).ne'
  have cd : D.Coprime (M*p^f) :=
    (Nat.Coprime.prod_right fun j _ => (cop j).pow_right _).mul_right ((cop i).pow_right _)
  have hs : Exchange.slots p D 1 ≤ f+1 := by
    simp only [Exchange.slots,zero_add,pow_one]
    change cap k i + 1 ≤ f+1
    omega
  have hfact : period (primes k) a = M * p^(f+1) := by
    rw [← he]; exact (prod_erase_mul _ _ (mem_univ i)).symm
  obtain ⟨_,r,hr⟩ := hc
  rw [hfact] at hr
  have hnew := Exchange.replace (isPrime i) hm (isOdd i) hD.one_lt
    (hD.odd_of_ne_two (oddPrimeAt_gt k).ne') co cd hs hr
  let u := Function.update a i f
  let b : Fin (k+1) → ℕ := Fin.snoc u 1
  have hb (j : Fin k) : b j.castSucc = u j := by simp [b]
  have hl : b (Fin.last k) = 1 := by simp [b]
  have hu : u i = f := Function.update_self ..
  have hu' (j : Fin k) (hj : j ∈ univ.erase i) : u j = a j :=
    Function.update_of_ne (mem_erase.mp hj).1 ..
  have hprod : period (primes k) u = M*p^f := by
    unfold period
    rw [← prod_erase_mul _ _ (mem_univ i),hu]
    exact congrArg (· * p^f) (prod_congr rfl fun j hj => by rw [hu' j hj])
  refine ⟨b,?_,?_,?_⟩
  · unfold period
    rw [Fin.prod_univ_castSucc,hl,pow_one,mul_comm]
    simp_rw [hb]
    change AdmitsCover (D * period (primes k) u)
    rwa [hprod]
  · intro j
    refine Fin.lastCases (by rw [hl]) (fun t => ?_) j
    rw [hb]
    by_cases ht : t = i
    · rw [ht,hu]; omega
    · rw [hu' t (mem_erase.mpr ⟨ht,mem_univ t⟩)]; exact ha t
  · rw [Fin.sum_univ_castSucc,hl]
    simp_rw [hb]
    rw [← sum_erase_add _ u (mem_univ i),← sum_erase_add _ a (mem_univ i),hu,
      sum_congr (s₁ := univ.erase i) rfl hu',add_assoc,← he]

theorem stabilize {k : ℕ} {a : Fin k → ℕ}
    (hc : AdmitsCover (period (primes k) a)) (ha : ∀ j, 1 ≤ a j) :
    ∃ K ≥ k, ∃ b : Fin K → ℕ, AdmitsCover (period (primes K) b) ∧
      (∀ j, 1 ≤ b j ∧ b j ≤ cap K j) ∧ (∑ j, b j) = ∑ j, a j := by
  by_cases h : ∀ i, a i ≤ cap k i
  · exact ⟨k,le_rfl,a,hc,fun i => ⟨ha i,h i⟩,rfl⟩
  push Not at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨b,hb,hpos,hs⟩ := transfer hc ha i hi
  have hsize' : k+1 ≤ ∑ j, b j := by
    simpa using (sum_le_sum (s := univ) (fun j _ => hpos j))
  obtain ⟨K,hK,c,hc',hle,hs'⟩ := stabilize hb hpos
  exact ⟨K,(Nat.le_succ k).trans hK,c,hc',hle,hs'.trans hs⟩
termination_by (∑ j, a j) - k
decreasing_by omega

def weight (Q : ℕ) : ℕ := ∑ p ∈ Q.primeFactors, Q.factorization p

/-- A cover of weight m produces a capped cover of the very same weight,
with at least as many distinct primes and at most m of them. -/
theorem from_cover {Q : ℕ} (hq : AdmitsCover Q) :
    ∃ K ≥ Q.primeFactors.card, K ≤ weight Q ∧ ∃ b : Fin K → ℕ,
      AdmitsCover (period (primes K) b) ∧ (∀ i, 1 ≤ b i ∧ b i ≤ cap K i) ∧
      (∑ i, b i) = weight Q := by
  let a := fun i => Q.factorization (rankedFactor Q i)
  have ha (j) : 1 ≤ a j := by
    have hj : rankedFactor Q j ∈ Q.primeFactors := orderEmbOfFin_mem _ rfl j
    obtain ⟨hp,hd,hz⟩ := Nat.mem_primeFactors.mp hj
    exact hp.factorization_pos_of_dvd hz hd
  have hw : (∑ i, a i) = weight Q := by
    unfold weight
    conv_rhs => rw [← image_orderEmbOfFin_univ Q.primeFactors rfl,
      sum_image (Q.primeFactors.orderEmbOfFin rfl).injective.injOn]
    rfl
  obtain ⟨K,hK,b,hb,hpos,hs⟩ := stabilize (a := a) hq.compress ha
  have hle : K ≤ ∑ j, b j := by
    simpa using (sum_le_sum (s := univ) (fun j _ => (hpos j).1))
  exact ⟨K,hK,hle.trans_eq (hs.trans hw),b,hb,hpos,hs.trans hw⟩

theorem box_of_cover {Q : ℕ} (hq : AdmitsCover Q) :
    ∃ K ≥ Q.primeFactors.card, K ≤ weight Q ∧ AdmitsCover (boxAt K) := by
  obtain ⟨K,hK,hwt,b,hb,hpos,_⟩ := from_cover hq
  refine ⟨K,hK,hwt,raise hb ?_ (boxAt_odd K)⟩
  exact prod_dvd_prod_of_dvd _ _ fun i _ => Nat.pow_dvd_pow _ (hpos i).2

theorem spread_iff : (∀ Q, ¬ AdmitsCover Q) ↔ ∀ k ≥ 8, ∀ r, (holes (boxAt k) r).Nonempty := by
  refine ⟨fun h k _ r => nonempty_iff_ne_empty.mpr (fun hr => h _ ⟨boxAt_odd k,r,hr⟩),?_⟩
  intro h Q hq
  classical
  have hex : ∃ N, AdmitsCover N := ⟨Q,hq⟩
  have hn := Nat.find_spec hex
  have hrank := (Shell.minimal_rankBox hn (fun _ hlt => Nat.find_min hex hlt)).1
  obtain ⟨K,hK,_,_,r,hr⟩ := box_of_cover hn
  exact (h K (hrank.trans hK) r).ne_empty hr

theorem erdos7_iff_spread :
    (∀ {ι : Type} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ),
      (∀ i, 1 < n i) → (∀ i, Odd (n i)) → Function.Injective n →
      ∃ z : ℤ, ∀ i, ¬ (n i : ℤ) ∣ z - a i) ↔
    (∀ k ≥ 8, ∀ r, (holes (boxAt k) r).Nonempty) := by
  rw [Exchange.erdos7_iff_sharpBoxes,← Exchange.sharpBox_iff,spread_iff]

theorem eight_caps : (List.map (fun p => (29-1 : ℕ) / p) [3,5,7,11,13,17,19,23]) =
    [9,5,4,2,2,1,1,1] := by decide +kernel

end OddSieve.Spread
