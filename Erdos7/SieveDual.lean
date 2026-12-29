module

public import Erdos7.SieveMain

@[expose] public section

/-! A weighted necessary condition for a cover, after removing any coprime
block. The weights on missed prefix rows need not be uniform. -/

namespace OddSieve
open Finset

def holes (N : ℕ) (r : ℕ → ℕ) := TowerGrid.missed N (divis N) r

def rowMass (X : Finset ℕ) (w : ℕ → ℕ) := ∑ x ∈ X, w x

def classMass (X : Finset ℕ) (w : ℕ → ℕ) (d : ℕ) :=
  (range d).sup fun z => ∑ x ∈ X, if x % d = z then w x else 0

def demand (N : ℕ) (X : Finset ℕ) (w : ℕ → ℕ) :=
  ∑ d ∈ N.divisors, classMass X w d

def rowHits (N : ℕ) (r : ℕ → ℕ) (b x : ℕ) :=
  N.divisors.filter fun d => x % d = r (d*b) % d

variable {N q p e : ℕ} {r : ℕ → ℕ} {X : Finset ℕ} {x : ℕ}

/-- Each suffix class can pay for at most one prefix class per divisor. -/
theorem weighted_hits (N : ℕ) (r : ℕ → ℕ) (b : ℕ) (X : Finset ℕ) (w : ℕ → ℕ) :
    (∑ x ∈ X, w x * (rowHits N r b x).card) ≤ demand N X w := by
  simp only [rowHits,card_filter,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  exact sum_le_sum fun d hd => le_sup (f := fun z => ∑ x ∈ X, if x % d = z then w x else 0)
    (mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_mem_divisors hd)))

/-- The same suffix assignments must service every missed prefix row. -/
theorem row_necessary (co : N.Coprime q) (hn : N ≠ 0) (hq : q ≠ 0)
    (h : holes (N*q) r = ∅) (hx : x ∈ holes N r) :
    q ≤ ∑ b ∈ divis q, q / b * (rowHits N r b x).card := by
  let C := fun b => (rowHits N r b x).biUnion fun d => band q b (r (d*b))
  have cover : range q ⊆ (divis q).biUnion C := by
    intro y hy
    have hz : crt co x y ∉ holes (N*q) r := by rw [h]; simp
    have hh : ∃ d ∈ divis (N*q), crt co x y % d = r d % d := by
      by_contra! hm
      exact hz (mem_filter.mpr ⟨mem_range.mpr (Nat.chineseRemainder_lt_mul co x y hn hq),hm⟩)
    obtain ⟨d,hd,hit⟩ := hh
    obtain ⟨hd1,hd⟩ := mem_erase.mp hd
    obtain ⟨a,b,ha,hb,hab⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp hd).1
    subst d
    have he : crt co x y ≡ r (a*b) [MOD a*b] := hit
    have hp := (Nat.chineseRemainder co x y).prop
    have hxa := (hp.1.of_dvd ha).symm.trans (he.of_dvd (dvd_mul_right a b))
    have hyb := (hp.2.of_dvd hb).symm.trans (he.of_dvd (dvd_mul_left b a))
    have hb1 : b ≠ 1 := by
      intro heq
      subst b
      rw [mul_one] at hxa hd1
      exact (mem_filter.mp hx).2 a (mem_erase.mpr ⟨hd1,Nat.mem_divisors.mpr ⟨ha,hn⟩⟩) hxa
    exact mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨hb1,Nat.mem_divisors.mpr ⟨hb,hq⟩⟩,
      mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨ha,hn⟩,hxa⟩,mem_filter.mpr ⟨hy,hyb⟩⟩⟩
  have hh := (card_le_card cover).trans card_biUnion_le
  rw [card_range] at hh
  refine hh.trans (sum_le_sum fun b hb => card_biUnion_le.trans ?_)
  rw [mul_comm,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun a _ => band_le (Nat.mem_divisors.mp (mem_erase.mp hb).2).1 _

theorem block_necessary (co : N.Coprime q) (hn : N ≠ 0) (hq : q ≠ 0)
    (h : holes (N*q) r = ∅) (hx : X ⊆ holes N r) (w : ℕ → ℕ) :
    q * rowMass X w ≤ budget q * demand N X w := by
  rw [rowMass,mul_sum,budget,sum_mul]
  calc
    _ ≤ ∑ x ∈ X, w x * ∑ b ∈ divis q, q / b * (rowHits N r b x).card := by
      refine sum_le_sum fun x hx' => ?_
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ (row_necessary co hn hq h (hx hx'))
    _ ≤ _ := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_le_sum fun b _ => le_trans ?_ (Nat.mul_le_mul_left _ (weighted_hits N r b X w))
      rw [mul_sum]
      exact sum_le_sum fun x _ => (mul_left_comm _ _ _).le

theorem geometric_identity (hp : p.Prime) (e : ℕ) :
    geom p e * (p-1) + 1 = p^e := by
  induction e with
  | zero => simp [geom]
  | succ e ih =>
    rw [geom,add_mul,add_assoc,ih,← Nat.mul_succ,Nat.succ_eq_add_one,
      Nat.sub_add_cancel hp.one_lt.le,pow_succ]

/-- A strict dual obstruction, independent of the exponent of the removed prime. -/
theorem prime_necessary (hp : p.Prime) (co : N.Coprime p) (hn : N ≠ 0)
    (h : holes (N*p^e) r = ∅) (hx : X ⊆ holes N r) (w : ℕ → ℕ) (hw : 0 < rowMass X w) :
    (p-1) * rowMass X w < demand N X w := by
  have hb := block_necessary (co.pow_right e) hn (pow_ne_zero e hp.ne_zero) h hx w
  rw [budget_pow hp,← geometric_identity hp e,add_mul,one_mul,mul_assoc] at hb
  by_contra! hle
  have := Nat.mul_le_mul_left (geom p e) hle
  omega

def AdmitsCover (Q : ℕ) := Odd Q ∧ ∃ f, holes Q f = ∅

theorem admits_of_cover {ι : Type} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hn : ∀ i, 1 < n i) (ho : ∀ i, Odd (n i)) (hi : Function.Injective n)
    (hcov : ∀ z : ℤ, ∃ i, (n i : ℤ) ∣ z - a i) : AdmitsCover (univ.lcm n) := by
  refine ⟨odd_lcm ho,?_⟩
  by_contra! h
  have hQ : univ.lcm n ≠ 0 := lcm_ne_zero_iff.mpr fun i _ => (Nat.zero_lt_one.trans (hn i)).ne'
  have hm := TowerGrid.missed_int_ge (k := 1) n a hn hi hQ dvd_rfl
    (fun f => card_pos.mpr (h f))
  obtain ⟨z,hz⟩ := card_pos.mp hm
  obtain ⟨i,hit⟩ := hcov z
  exact (mem_filter.mp hz).2 i hit

theorem AdmitsCover.compress {Q : ℕ} (h : AdmitsCover Q) : AdmitsCover (compressedPeriod Q) := by
  obtain ⟨ho,r,hr⟩ := h
  refine ⟨compressedPeriod_odd Q,?_⟩
  by_contra! hmiss
  obtain ⟨hs,hp,hgt,he⟩ := ranked_data ho
  have hQ : Q ≠ 0 := by rw [Nat.odd_iff] at ho; omega
  have hN : compressedPeriod Q ≠ 0 := by
    have hodd := compressedPeriod_odd Q
    rw [Nat.odd_iff] at hodd
    omega
  let n : ↥(divis Q) → ℕ := Subtype.val
  have hd (i : ↥(divis Q)) : n i ∣ Q := (Nat.mem_divisors.mp (mem_erase.mp i.property).2).1
  have hn (i : ↥(divis Q)) : 1 < n i := by
    obtain ⟨hne,hi⟩ := mem_erase.mp i.property
    exact lt_of_le_of_ne (Nat.pos_of_mem_divisors hi) (Ne.symm hne)
  have bound : Q * 1 ≤ compressedPeriod Q * (survivors Q n (fun i => r (n i))).card := by
    refine compressed_density (fun i => Q.factorization (rankedFactor Q i))
      (p := fun i => oddPrimeAt i.val) (fun i => (oddPrimeAt_prime i.val).one_lt)
      (oddPrimeAt_le hs hp hgt) hp ?_ ?_ n _ hQ hN hn Subtype.val_injective hd (dvd_of_eq he)
      dvd_rfl (fun f => card_pos.mpr (hmiss f))
    · intro i j hij
      exact (Nat.coprime_primes (oddPrimeAt_prime _) (oddPrimeAt_prime _)).mpr
        (fun eq => hij (Fin.ext (oddPrimeAt_strict.injective eq)))
    · exact fun i j hij => (Nat.coprime_primes (hp i) (hp j)).mpr (hs.injective.ne hij)
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_mul_pos_left
    ((Nat.mul_pos (Nat.pos_of_ne_zero hQ) Nat.one_pos).trans_le bound))
  have hem : x ∈ holes Q r := by
    obtain ⟨hx,hh⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx,fun d hd' he' => hh ⟨d,hd'⟩ ?_⟩
    exact Nat.modEq_iff_dvd.mp (show x ≡ r d [MOD d] from he').symm
  rw [hr] at hem
  exact notMem_empty _ hem

/-- For the same assignment, deleting *any* prime power leaves a nonempty
set on which every positive weighting violates the dual certificate. -/
def Rigid (N p : ℕ) (r : ℕ → ℕ) : Prop :=
  (holes N r).Nonempty ∧ ∀ w, 0 < rowMass (holes N r) w →
    (p-1) * rowMass (holes N r) w < demand N (holes N r) w

theorem minimal_rigid {Q : ℕ} (ho : Odd Q) (hr : holes Q r = ∅)
    (hmin : ∀ n < Q, ¬ AdmitsCover n) (hpQ : p ∈ Q.primeFactors) :
    Rigid (ordCompl[p] Q) p r := by
  have hp := Nat.prime_of_mem_primeFactors hpQ
  have hQ : Q ≠ 0 := by rw [Nat.odd_iff] at ho; omega
  have hn := Nat.ordCompl_pos p hQ
  have hd := Nat.ordCompl_dvd Q p
  have he : ordCompl[p] Q * p^(Q.factorization p) = Q := by
    rw [mul_comm]; exact Nat.ordProj_mul_ordCompl_eq_self Q p
  have hlo : 1 < p^(Q.factorization p) := one_lt_pow₀ hp.one_lt
    (Nat.ne_of_gt (hp.factorization_pos_of_dvd hQ (Nat.dvd_of_mem_primeFactors hpQ)))
  have hlt : ordCompl[p] Q < Q := by
    have hm := Nat.mul_lt_mul_of_pos_left hlo hn
    rw [mul_one,he] at hm
    exact hm
  have hodd : Odd (ordCompl[p] Q) := by
    rw [Nat.odd_iff] at ho ⊢
    by_contra h
    have h2 : 2 ∣ ordCompl[p] Q := by omega
    have := h2.trans hd
    omega
  refine ⟨nonempty_iff_ne_empty.mpr (fun h => hmin _ hlt ⟨hodd,r,h⟩),?_⟩
  exact fun w hw => prime_necessary (e := Q.factorization p) hp (Nat.coprime_ordCompl hp hQ).symm
    hn.ne' (by rw [he]; exact hr) (Subset.refl _) w hw

theorem odd_covering_forces_rigidity {ι : Type} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hn : ∀ i, 1 < n i) (ho : ∀ i, Odd (n i)) (hi : Function.Injective n)
    (hcov : ∀ z : ℤ, ∃ i, (n i : ℤ) ∣ z - a i) :
    ∃ Q r, Odd Q ∧ 2000000000000000 < Q ∧ Q ≤ univ.lcm n ∧ compressedPeriod Q = Q ∧
      ∀ p ∈ Q.primeFactors, Rigid (ordCompl[p] Q) p r := by
  classical
  have hex : ∃ Q, AdmitsCover Q := ⟨_,admits_of_cover n a hn ho hi hcov⟩
  let Q := Nat.find hex
  have hq : AdmitsCover Q := Nat.find_spec hex
  have hmin : ∀ k < Q, ¬ AdmitsCover k := fun _ hk => Nat.find_min hex hk
  have hc : compressedPeriod Q = Q := le_antisymm (compressedPeriod_le hq.1)
    (Nat.find_min' hex hq.compress)
  obtain ⟨hodd,r,hr⟩ := hq
  refine ⟨Q,r,hodd,?_,Nat.find_min' hex (admits_of_cover n a hn ho hi hcov),hc,
    fun _ hp => minimal_rigid hodd hr hmin hp⟩
  by_contra! hb
  have hg := DensityAt.completed (bounded_density Q hodd hb) r
  change Q < 5000000 * (holes Q r).card at hg
  rw [hr,card_empty,mul_zero] at hg
  exact Nat.not_lt_zero _ hg

end OddSieve
