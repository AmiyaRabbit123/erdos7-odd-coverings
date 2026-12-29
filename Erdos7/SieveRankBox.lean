module

public import Erdos7.SieveCollapse
public import Erdos7.SieveTrim

@[expose] public section

/-! A height bound for a globally least odd covering period. The extra
prime is used in the comparison cover only, not in the final test box. -/

namespace OddSieve.Shell
open Finset

variable {k Q D B m t : ℕ} {p : Fin k → ℕ} {a : Vec k}

theorem square_le_three (n : ℕ) : n^2 ≤ 3^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases h : n < 2
    · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> decide
    · rw [pow_succ 3]
      nlinarith

theorem self_bound (ht : 0 < t) (hm : B + 1 ≤ 3^m)
    (hl : 3^(t-1) ≤ B*t+1) : t ≤ 2*m+2 := by
  have h : 3^(t-1) ≤ 3^m*t := hl.trans (by
    have h1 := Nat.mul_le_mul_right t hm
    rw [add_mul,one_mul] at h1
    omega)
  have hpow : 3^((t-1)*2) ≤ 3^(m*2+t) := by
    rw [pow_add,pow_mul,pow_mul]
    refine (Nat.pow_le_pow_left h 2).trans ?_
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (square_le_three t)
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hpow
  omega

theorem bounded_coordinates (hp : ∀ i, 2 < p i) (heq : Q = period p a)
    (hQ : Q ≠ 0) (hb : Q ≤ 3^B) (i : Fin k) : a i ≤ B := by
  have hd : p i ^ a i ∣ Q := heq.symm ▸ dvd_prod_of_mem (fun j => p j ^ a j) (mem_univ i)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp
    ((Nat.pow_le_pow_left (hp i) (a i)).trans ((Nat.le_of_dvd (Nat.pos_of_ne_zero hQ) hd).trans hb))

theorem divisor_count (hp : ∀ i, Nat.Prime (p i)) (heq : Q = period p a)
    (ha : ∀ i, a i ≤ B) : (divis Q).card ≤ (B+1)^k := by
  classical
  have sub : divis Q ⊆ (Fintype.piFinset (fun _ : Fin k => range (B+1))).image (period p) := by
    intro d hd
    obtain ⟨s,hs,h⟩ := exponent_vector hp a
      ((Nat.mem_divisors.mp (mem_erase.mp hd).2).1.trans (dvd_of_eq heq))
    exact mem_image.mpr ⟨s,Fintype.mem_piFinset.mpr fun i => mem_range.mpr
      (Nat.lt_succ_of_le ((hs i).trans (ha i))),h.symm⟩
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

def scale (k D : ℕ) := k * (k * (D * 2))

/-- A trial shell has width k*t. A least counterexample is no larger than
the new cover, even though that cover has one additional prime. -/
theorem trial_bound (hQ : Q ≠ 0) {r : ℕ → ℕ} (hc : holes Q r = ∅)
    (hmin : ∀ n < Q, ¬ AdmitsCover n) (hk : 0 < k) (hp : ∀ i, Nat.Prime (p i))
    (hodd : ∀ i, 2 < p i) (hinj : Function.Injective p) (heq : Q = period p a)
    (hD : 1 < D) (ho : Odd D) (co : ∀ i, D.Coprime (p i))
    (hb : D * (∏ i, p i) ^ scale k D ≤ 3 ^ B)
    (ht : 0 < t) (hs : (divis Q).card < 3^(t*k)) : Q ≤ 3^(B*t) := by
  let h := scale k D * t - 1
  have hpos : 0 < scale k D * t := by unfold scale; positivity
  have hh : h+1 = t*k * (k * (D * 2)) := by
    rw [show h+1 = scale k D*t from Nat.sub_add_cancel hpos,scale]; ac_rfl
  have hco : D.Coprime (box p h) := by
    unfold box period
    exact Nat.Coprime.prod_right fun i _ => (co i).pow_right h
  have hnew := collapse hQ hc hk hp hodd hinj heq hD ho hco (Nat.mul_pos ht hk) hh hs
  have hle : Q ≤ D * (∏ i, p i)^h := le_of_not_gt fun hlt => hmin _ hlt hnew
  have hr : 0 < ∏ i, p i := finset_prod_pos_exact fun i _ => (hp i).pos
  calc
    _ ≤ D * (∏ i, p i)^h := hle
    _ ≤ D^t * (∏ i, p i)^(scale k D * t) := Nat.mul_le_mul
      (by simpa using Nat.pow_le_pow_right (Nat.zero_lt_one.trans hD) (show 1 ≤ t from ht))
      (Nat.pow_le_pow_right hr (Nat.sub_le _ _))
    _ = (D * (∏ i, p i)^scale k D)^t := by rw [mul_pow,pow_mul]
    _ ≤ 3^(B*t) := by rw [pow_mul]; exact Nat.pow_le_pow_left hb _

theorem minimal_height (hQ : Q ≠ 0) {r : ℕ → ℕ} (hc : holes Q r = ∅)
    (hmin : ∀ n < Q, ¬ AdmitsCover n) (hk : 0 < k) (hp : ∀ i, Nat.Prime (p i))
    (hodd : ∀ i, 2 < p i) (hinj : Function.Injective p) (heq : Q = period p a)
    (hD : 1 < D) (ho : Odd D) (co : ∀ i, D.Coprime (p i))
    (hb : D * (∏ i, p i) ^ scale k D ≤ 3 ^ B) (hm : B+1 ≤ 3^m) :
    Q ≤ 3^(B * (2*m+2)) ∧ Q ∣ box p (B * (2*m+2)) := by
  have hex : ∃ t : ℕ, (divis Q).card < 3^(t*k) := by
    refine ⟨(divis Q).card,(Nat.lt_pow_self (by decide : 1 < 3)).trans_le ?_⟩
    exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hk)
  let t := Nat.find hex
  have hs : (divis Q).card < 3^(t*k) := Nat.find_spec hex
  have ht : 0 < t := by
    obtain ⟨d,hd,_⟩ := (full_iff hQ).mp hc 0
    have hpos := card_pos.mpr (show (divis Q).Nonempty from ⟨d,hd⟩)
    by_contra! hh
    rw [show t = 0 by omega,zero_mul,pow_zero] at hs
    omega
  have hle := trial_bound hQ hc hmin hk hp hodd hinj heq hD ho co hb ht hs
  have ha := bounded_coordinates hodd heq hQ hle
  have hl : 3^((t-1)*k) ≤ (divis Q).card := le_of_not_gt
    (Nat.find_min hex (show t-1 < t by omega))
  rw [pow_mul] at hl
  have hbound := self_bound ht hm ((Nat.pow_le_pow_iff_left hk.ne').mp (hl.trans (divisor_count hp heq ha)))
  exact ⟨hle.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left B hbound)),
    (dvd_of_eq heq).trans (box_dvd fun i => (ha i).trans (Nat.mul_le_mul_left B hbound))⟩

noncomputable def size3 (n : ℕ) := Nat.find (show ∃ j : ℕ, n < 3^j from
  ⟨n,Nat.lt_pow_self (by decide)⟩)

theorem size3_bound (n : ℕ) : n + 1 ≤ 3 ^ size3 n :=
  Nat.find_spec (show ∃ j : ℕ, n < 3^j from ⟨n,Nat.lt_pow_self (by decide)⟩)

noncomputable def primes (k : ℕ) (i : Fin k) := oddPrimeAt i.val
noncomputable def bits (k : ℕ) := size3 (oddPrimeAt k * (∏ i, primes k i) ^ scale k (oddPrimeAt k))
noncomputable def height (k : ℕ) := bits k * (2 * size3 (bits k) + 2)
noncomputable def rankBox (k : ℕ) := box (primes k) (height k)

theorem rankBox_odd (k : ℕ) : Odd (rankBox k) := by
  unfold rankBox box period primes
  exact prod_induction _ Odd (fun _ _ => Odd.mul) odd_one fun i _ =>
    ((oddPrimeAt_prime i.val).odd_of_ne_two (oddPrimeAt_gt i.val).ne').pow

theorem minimal_rankBox (hq : AdmitsCover Q) (hmin : ∀ n < Q, ¬ AdmitsCover n) :
    8 ≤ Q.primeFactors.card ∧ Q ≤ 3^(height Q.primeFactors.card) ∧ Q ∣ rankBox Q.primeFactors.card := by
  have hcomp : compressedPeriod Q = Q := le_antisymm (compressedPeriod_le hq.1)
    (le_of_not_gt fun hlt => hmin _ hlt hq.compress)
  obtain ⟨ho,r,hr⟩ := hq
  have hQ : Q ≠ 0 := by rw [Nat.odd_iff] at ho; omega
  have hk : 8 ≤ Q.primeFactors.card := by
    by_contra! h
    let n : ↥(divis Q) → ℕ := Subtype.val
    have hn (i : ↥(divis Q)) : 1 < n i := by
      obtain ⟨hne,hi⟩ := mem_erase.mp i.property
      exact lt_of_le_of_ne (Nat.pos_of_mem_divisors hi) (Ne.symm hne)
    have hle := Trim.seven_uniform.density (by decide) ho (by omega) n
      (fun i => (r (n i) : ℤ)) hn Subtype.val_injective
      (fun i => (Nat.mem_divisors.mp (mem_erase.mp i.property).2).1)
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt hle))
    obtain ⟨d,hd,hit⟩ := (full_iff hQ).mp hr x
    exact (mem_filter.mp hx).2 ⟨d,hd⟩ (Nat.modEq_iff_dvd.mp hit.symm)
  let k := Q.primeFactors.card
  have hp (i : Fin k) : (primes k i).Prime := oddPrimeAt_prime i.val
  have heq : Q = period (primes k) (fun i => Q.factorization (rankedFactor Q i)) := hcomp.symm
  refine ⟨hk,minimal_height (B := bits k) (m := size3 (bits k)) hQ hr hmin
    (show 0 < k by unfold k; omega) hp (fun i => oddPrimeAt_gt i.val)
    (fun i j h => Fin.ext (oddPrimeAt_strict.injective h)) heq (oddPrimeAt_prime k).one_lt
    ((oddPrimeAt_prime k).odd_of_ne_two (oddPrimeAt_gt k).ne') ?_ ?_ (size3_bound _)⟩
  · exact fun i => (Nat.coprime_primes (oddPrimeAt_prime k) (hp i)).mpr (oddPrimeAt_strict i.isLt).ne'
  · exact Nat.le_of_lt (size3_bound _)

/-- The remaining quantifier over the number of primes is unbounded. -/
theorem rankBox_iff : (∀ Q, ¬ AdmitsCover Q) ↔ ∀ k ≥ 8, ¬ AdmitsCover (rankBox k) := by
  refine ⟨fun h k _ => h _,?_⟩
  intro h Q hq
  classical
  have hex : ∃ N, AdmitsCover N := ⟨Q,hq⟩
  let N := Nat.find hex
  have hn : AdmitsCover N := Nat.find_spec hex
  obtain ⟨hk,_,hd⟩ := minimal_rankBox hn (fun _ hl => Nat.find_min hex hl)
  obtain ⟨ho,r,hr⟩ := hn
  have hb := rankBox_odd N.primeFactors.card
  have hz : rankBox N.primeFactors.card ≠ 0 := by rw [Nat.odd_iff] at hb; omega
  apply h _ hk
  refine ⟨hb,r,(full_iff hz).mpr ?_⟩
  intro x
  obtain ⟨d,hd',hit⟩ := (full_iff (show N ≠ 0 by rw [Nat.odd_iff] at ho; omega)).mp hr x
  obtain ⟨hne,hdiv⟩ := mem_erase.mp hd'
  exact ⟨d,mem_erase.mpr ⟨hne,Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hdiv).1.trans hd,hz⟩⟩,hit⟩

/-- The statement on arbitrary signed residues is equivalent to a single
specified finite period at each rank. This is a reduction, not exclusion. -/
theorem erdos7_iff_rankBoxes :
    (∀ {ι : Type} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ),
      (∀ i, 1 < n i) → (∀ i, Odd (n i)) → Function.Injective n →
      ∃ z : ℤ, ∀ i, ¬ (n i : ℤ) ∣ z - a i) ↔
    (∀ k ≥ 8, ∀ r, (holes (rankBox k) r).Nonempty) := by
  constructor
  · intro h k _ r
    let N := rankBox k
    have ho : Odd N := rankBox_odd k
    have hn : N ≠ 0 := by rw [Nat.odd_iff] at ho; omega
    let n : ↥(divis N) → ℕ := Subtype.val
    let a := fun i : ↥(divis N) => (r (n i) : ℤ)
    have hd (i : ↥(divis N)) : n i ∣ N := (Nat.mem_divisors.mp (mem_erase.mp i.property).2).1
    have hg (i : ↥(divis N)) : 1 < n i := by
      obtain ⟨hne,hi⟩ := mem_erase.mp i.property
      exact lt_of_le_of_ne (Nat.pos_of_mem_divisors hi) (Ne.symm hne)
    have hodd (i : ↥(divis N)) : Odd (n i) := by
      rw [Nat.odd_iff] at ho ⊢
      by_contra hne
      have ht : 2 ∣ n i := by omega
      have := ht.trans (hd i)
      omega
    obtain ⟨z,hz⟩ := h n a hg hodd Subtype.val_injective
    by_contra hempty
    suffices Erdos7.CoversInt n a by
      obtain ⟨i,hit⟩ := this z
      exact hz i hit
    apply (Erdos7.coversInt_iff_forall_lt (r := a) hn hd).mpr
    intro x hx _
    obtain ⟨d,hd',hit⟩ := (full_iff hn).mp (not_nonempty_iff_eq_empty.mp hempty) x.toNat
    have hu := Nat.modEq_iff_dvd.mp hit.symm
    rw [Int.toNat_of_nonneg hx] at hu
    exact ⟨⟨d,hd'⟩,hu⟩
  · intro h ι _ n a hn ho hi
    have he : ∀ Q, ¬ AdmitsCover Q := rankBox_iff.mpr (fun k hk hc => by
      obtain ⟨_,r,hr⟩ := hc
      exact (h k hk r).ne_empty hr)
    have hQ : univ.lcm n ≠ 0 := lcm_ne_zero_iff.mpr fun i _ => (Nat.zero_lt_one.trans (hn i)).ne'
    have hb := TowerGrid.missed_int_ge (k := 1) n a hn hi hQ dvd_rfl (fun r =>
      card_pos.mpr (nonempty_iff_ne_empty.mpr (fun hr => he _ ⟨odd_lcm ho,r,hr⟩)))
    obtain ⟨x,hx⟩ := card_pos.mp hb
    exact ⟨x,(mem_filter.mp hx).2⟩

end OddSieve.Shell
