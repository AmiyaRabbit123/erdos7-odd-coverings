module

public import Erdos7.SieveRankBox

@[expose] public section

/-! Exchange the highest v digits of one prime p for a single fresh
coordinate D. A residue at depth f+j fixes the low j digits of that
coordinate. The possible quotients use disjoint intervals of exponents. -/

namespace OddSieve.Exchange
open Finset

variable {M p D v f j y Q : ℕ} {r : ℕ → ℕ}

def slots (p D : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => slots p D j + ((D-1) / p^(j+1) + 1)

theorem slots_strict (p D : ℕ) : StrictMono (slots p D) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [slots]; exact Nat.lt_add_of_pos_right (Nat.succ_pos _)

abbrev Task (M p D v : ℕ) := ↥M.divisors × (j : Fin v) × Fin ((D-1)/p^(j.val+1)+1)

def slot (a : Task M p D v) := slots p D a.2.1.val + a.2.2.val
def newMod (a : Task M p D v) := D * (a.1.val * p ^ slot a)
def oldMod (f : ℕ) (a : Task M p D v) := a.1.val * p ^ (f + (a.2.1.val+1))
def digit (r : ℕ → ℕ) (f : ℕ) (a : Task M p D v) :=
  r (oldMod f a) / p^f % p^(a.2.1.val+1) + p^(a.2.1.val+1) * a.2.2.val

theorem slot_lt (a : Task M p D v) : slot a < slots p D (a.2.1.val+1) := by
  rw [slot,slots]; exact Nat.add_lt_add_left a.2.2.isLt _

theorem slot_unique {a b : Task M p D v} (ha : a.1 = b.1) (hs : slot a = slot b) : a = b := by
  have order (u w : Task M p D v) (h : u.2.1 < w.2.1) : slot u < slot w :=
    (slot_lt u).trans_le (((slots_strict p D).monotone (show u.2.1.val+1 ≤ w.2.1.val from h)).trans
      (Nat.le_add_right _ _))
  have hj : a.2.1 = b.2.1 := le_antisymm
    (le_of_not_gt fun h => (order b a h).ne hs.symm) (le_of_not_gt fun h => (order a b h).ne hs)
  obtain ⟨a,⟨i,s⟩⟩ := a
  obtain ⟨b,⟨j,t⟩⟩ := b
  change a = b at ha
  change i = j at hj
  subst b j
  have ht : s = t := Fin.ext (Nat.add_left_cancel hs)
  subst t
  rfl

theorem newMod_inj (hp : p.Prime) (hd : 0 < D) (co : M.Coprime p) :
    Function.Injective (newMod (M := M) (p := p) (D := D) (v := v)) := by
  intro a b he
  have eq : a.1.val * p^slot a = b.1.val * p^slot b := Nat.eq_of_mul_eq_mul_left hd he
  have dv (u w : Task M p D v) (h : u.1.val * p^slot u = w.1.val * p^slot w) :
      u.1.val ∣ w.1.val := by
    have hc := (co.coprime_dvd_left (Nat.mem_divisors.mp u.1.property).1).pow_right (slot w)
    exact hc.dvd_of_dvd_mul_right (h ▸ dvd_mul_right u.1.val (p^slot u))
  have ha := Nat.dvd_antisymm (dv a b eq) (dv b a eq.symm)
  rw [← ha] at eq
  have heq := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors a.1.property) eq
  exact slot_unique (Subtype.ext ha) ((pow_right_strictMono₀ hp.one_lt).injective heq)

theorem read_high (hp : p.Prime) (x y z f j : ℕ)
    (he : x % p^f + p^f*y ≡ z [MOD p^(f+j)]) : y ≡ z / p^f [MOD p^j] := by
  have hlo : x % p^f = z % p^f := by
    simpa only [Nat.ModEq,Nat.add_mul_mod_self_left,Nat.mod_mod] using
      he.of_dvd (Nat.pow_dvd_pow p (Nat.le_add_right f j))
  rw [pow_add,hlo] at he
  have h : z % p^f + p^f*y ≡ z % p^f + p^f*(z/p^f) [MOD p^f*p^j] := by
    rw [Nat.mod_add_div]; exact he
  exact Nat.ModEq.mul_left_cancel' (pow_ne_zero _ hp.ne_zero) (Nat.ModEq.add_left_cancel' _ h)

theorem replace (hp : p.Prime) (hm : Odd M) (hop : Odd p) (hd : 1 < D) (ho : Odd D)
    (co : M.Coprime p) (cd : D.Coprime (M*p^f)) (hs : slots p D v ≤ f+1)
    (hc : holes (M*p^(f+v)) r = ∅) : AdmitsCover (D * (M*p^f)) := by
  have hz : M ≠ 0 := by rw [Nat.odd_iff] at hm; omega
  have hD := Nat.zero_lt_one.trans hd
  have hnew := ho.mul (hm.mul (hop.pow (n := f)))
  have hN : D*(M*p^f) ≠ 0 := mul_ne_zero hD.ne' (mul_ne_zero hz (pow_ne_zero _ hp.ne_zero))
  let R (a : Task M p D v) := (Nat.chineseRemainder cd (digit r f a) (r (oldMod f a))).val
  let b := Function.extend newMod R r
  refine ⟨hnew,b,(Shell.full_iff hN).mpr ?_⟩
  intro x
  let y := x % D
  let z := x % p^f + p^f*y
  let w := Nat.chineseRemainder (co.pow_right (f+v)) x z
  obtain ⟨d,hd',hit⟩ := (Shell.full_iff (mul_ne_zero hz (pow_ne_zero _ hp.ne_zero))).mp hc w.val
  obtain ⟨hd1,hdi⟩ := mem_erase.mp hd'
  obtain ⟨a,c,ha,hc',hac⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp hdi).1
  obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow hp).mp hc'
  subst d c
  have hbase : x ≡ r (a * p^i) [MOD a] :=
    (w.prop.1.of_dvd ha).symm.trans (hit.of_dvd (dvd_mul_right _ _))
  have hpow : z ≡ r (a * p^i) [MOD p^i] :=
    (w.prop.2.of_dvd (Nat.pow_dvd_pow p hi)).symm.trans (hit.of_dvd (dvd_mul_left _ _))
  have low (l : ℕ) (hl : l ≤ f) (hl' : l ≤ i) : x ≡ r (a * p^i) [MOD a*p^l] := by
    have hx : x ≡ z [MOD p^f] := by simp [z,Nat.ModEq]
    exact (Nat.modEq_and_modEq_iff_modEq_mul ((co.coprime_dvd_left ha).pow_right l)).mp
      ⟨hbase,(hx.of_dvd (Nat.pow_dvd_pow p hl)).trans (hpow.of_dvd (Nat.pow_dvd_pow p hl'))⟩
  by_cases hif : i ≤ f
  · have hdiv := Nat.mul_dvd_mul ha (Nat.pow_dvd_pow p hif)
    have hout : ¬ ∃ u : Task M p D v, newMod u = a*p^i := by
      rintro ⟨u,hu⟩
      have ht : D ∣ M*p^f := (dvd_mul_right D _).trans ((dvd_of_eq hu).trans hdiv)
      exact hd.ne' (Nat.eq_one_of_dvd_one (cd.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl ht : D ∣ 1))
    refine ⟨a*p^i,mem_erase.mpr ⟨hd1,Nat.mem_divisors.mpr
      ⟨hdiv.trans (dvd_mul_left _ _),hN⟩⟩,?_⟩
    rw [show b (a*p^i) = r (a*p^i) from Function.extend_apply' _ _ _ hout]
    exact low i hif le_rfl
  · let j : Fin v := ⟨i-f-1,by omega⟩
    have hi' : i = f + (j.val+1) := by unfold j; simp only; omega
    have hy : y ≤ D-1 := Nat.le_pred_of_lt (Nat.mod_lt x hD)
    let u : Task M p D v := (⟨a,Nat.mem_divisors.mpr ⟨ha,hz⟩⟩,⟨j,
      ⟨y / p^(j.val+1),Nat.lt_succ_of_le (Nat.div_le_div_right hy)⟩⟩)
    have hu : slot u ≤ f := Nat.le_of_lt_succ ((slot_lt u).trans_le
      (((slots_strict p D).monotone u.2.1.isLt).trans hs))
    have hdv : a * p^slot u ∣ M*p^f := Nat.mul_dvd_mul ha (Nat.pow_dvd_pow p hu)
    have heq : oldMod f u = a*p^i := by rw [hi']; rfl
    have hhigh : y ≡ r (a*p^i) / p^f [MOD p^(j.val+1)] := by
      apply read_high hp x
      rw [← hi']; exact hpow
    have hu' : digit r f u = y := by
      unfold digit
      rw [heq]
      change r (a*p^i) / p^f % p^(j.val+1) + p^(j.val+1) * (y / p^(j.val+1)) = y
      rw [← show y % p^(j.val+1) = _ from hhigh,Nat.mod_add_div]
    have hne : newMod u ≠ 1 := fun hh => hd.ne' (Nat.eq_one_of_dvd_one
      ((dvd_mul_right D (a*p^slot u)).trans (dvd_of_eq hh)))
    refine ⟨newMod u,mem_erase.mpr ⟨hne,Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul dvd_rfl hdv,hN⟩⟩,?_⟩
    rw [show b (newMod u) = R u from (newMod_inj hp hD co).extend_apply _ _ _]
    have h1 : R u ≡ y [MOD D] := hu' ▸ (Nat.chineseRemainder cd (digit r f u) (r (oldMod f u))).prop.1
    have h2 : R u ≡ r (a*p^i) [MOD M*p^f] := by
      rw [← heq]; exact (Nat.chineseRemainder cd (digit r f u) (r (oldMod f u))).prop.2
    exact (Nat.modEq_and_modEq_iff_modEq_mul (cd.coprime_dvd_right hdv)).mp
      ⟨(show x ≡ y [MOD D] by simp [y,Nat.ModEq]).trans h1.symm,
        (low _ hu (by omega)).trans (h2.of_dvd hdv).symm⟩

theorem minimality_forces_slots (hc : holes (M*p^(f+v)) r = ∅)
    (hmin : ∀ n < M*p^(f+v), ¬ AdmitsCover n)
    (hp : p.Prime) (hm : Odd M) (hop : Odd p) (hd : 1 < D) (ho : Odd D)
    (co : M.Coprime p) (cd : D.Coprime (M*p^f))
    (hslots : slots p D v ≤ f+1) (hpow : D < p^v) : False := by
  have hnew := replace hp hm hop hd ho co cd hslots hc
  have hM : 0 < M := by rw [Nat.odd_iff] at hm; omega
  have hpf : 0 < p^f := pow_pos hp.pos _
  have hsmall : D * (M*p^f) < M*p^(f+v) := by
    have hh : D*p^f < p^v*p^f := Nat.mul_lt_mul_of_pos_right hpow hpf
    calc
      D * (M*p^f) = M * (D*p^f) := by ac_rfl
      _ < M * (p^v*p^f) := Nat.mul_lt_mul_of_pos_left hh hM
      _ = M*p^(f+v) := by rw [pow_add]; ac_rfl
  exact hmin _ hsmall hnew

def ceiling (p D : ℕ) :=
  let v := Nat.log p D + 1
  v + slots p D v - 2

theorem exponent_bound {e : ℕ} (hc : holes (M*p^e) r = ∅)
    (hmin : ∀ n < M*p^e, ¬ AdmitsCover n) (hp : p.Prime) (hm : Odd M) (hop : Odd p)
    (hd : 1 < D) (ho : Odd D) (co : M.Coprime p) (cd : D.Coprime (M*p^e)) :
    e ≤ ceiling p D := by
  let v := Nat.log p D + 1
  have hpow : D < p^v := Nat.lt_pow_succ_log_self hp.one_lt D
  have hpos : 0 < slots p D v := (slots_strict p D) (show 0 < v from Nat.succ_pos _)
  change e ≤ v + slots p D v - 2
  by_contra! h
  let f := e-v
  have he : f+v = e := by unfold f; omega
  have hsub : M*p^f ∣ M*p^e := Nat.mul_dvd_mul dvd_rfl (Nat.pow_dvd_pow p (Nat.sub_le _ _))
  exact minimality_forces_slots (v := v) (f := f) (r := r) (by rw [he]; exact hc)
    (by rw [he]; exact hmin) hp hm hop hd ho co (cd.coprime_dvd_right hsub)
    (by unfold f; omega) hpow

variable {k : ℕ}

theorem coordinate {P a : Fin k → ℕ} (he : Q = period P a) (hc : holes Q r = ∅)
    (hmin : ∀ n < Q, ¬ AdmitsCover n) (hp : ∀ i, Nat.Prime (P i))
    (ho : ∀ i, Odd (P i)) (hi : Function.Injective P) (hd : 1 < D) (hod : Odd D)
    (cd : ∀ i, D.Coprime (P i)) (i : Fin k) : a i ≤ ceiling (P i) D := by
  classical
  let M := ∏ j ∈ univ.erase i, P j ^ a j
  have heq : Q = M * P i ^ a i := he.trans (prod_erase_mul _ _ (mem_univ i)).symm
  have hm : Odd M := prod_induction _ Odd (fun _ _ => Odd.mul) odd_one (fun j _ => (ho j).pow)
  have hco : M.Coprime (P i) := by
    apply Nat.Coprime.prod_left
    exact fun j hj => ((Nat.coprime_primes (hp j) (hp i)).mpr
      (hi.ne (mem_erase.mp hj).1)).pow_left _
  have hcd : D.Coprime Q := by
    rw [he,period]
    exact Nat.Coprime.prod_right fun j _ => (cd j).pow_right _
  rw [heq] at hc hmin hcd
  exact exponent_bound hc hmin (hp i) hm (ho i) hd hod hco hcd

noncomputable def sharpBox (k : ℕ) :=
  period (Shell.primes k) (fun i => ceiling (Shell.primes k i) (oddPrimeAt k))

theorem minimal_sharpBox (hq : AdmitsCover Q) (hmin : ∀ n < Q, ¬ AdmitsCover n) :
    8 ≤ Q.primeFactors.card ∧ Q ∣ sharpBox Q.primeFactors.card := by
  have hk := (Shell.minimal_rankBox hq hmin).1
  have he : Q = compressedPeriod Q := le_antisymm
    (le_of_not_gt fun hlt => hmin _ hlt hq.compress) (compressedPeriod_le hq.1)
  let k := Q.primeFactors.card
  let a := fun i => Q.factorization (rankedFactor Q i)
  have hp (i : Fin k) : (Shell.primes k i).Prime := oddPrimeAt_prime i.val
  have ho (i : Fin k) : Odd (Shell.primes k i) := (hp i).odd_of_ne_two (oddPrimeAt_gt i.val).ne'
  have hd := oddPrimeAt_prime k
  obtain ⟨_,r,hr⟩ := hq
  have bound := coordinate (show Q = period (Shell.primes k) a from he) hr hmin hp ho
    (fun i j h => Fin.ext (oddPrimeAt_strict.injective h)) hd.one_lt
    (hd.odd_of_ne_two (oddPrimeAt_gt k).ne')
    (fun i => (Nat.coprime_primes hd (hp i)).mpr (oddPrimeAt_strict i.isLt).ne')
  refine ⟨hk,(dvd_of_eq he).trans ?_⟩
  change period (Shell.primes k) a ∣ sharpBox k
  unfold sharpBox period
  exact prod_dvd_prod_of_dvd _ _ fun i _ => Nat.pow_dvd_pow (Shell.primes k i) (bound i)

theorem sharpBox_odd (k : ℕ) : Odd (sharpBox k) := by
  unfold sharpBox period Shell.primes
  exact prod_induction _ Odd (fun _ _ => Odd.mul) odd_one fun i _ =>
    ((oddPrimeAt_prime i.val).odd_of_ne_two (oddPrimeAt_gt i.val).ne').pow

theorem sharpBox_iff : (∀ Q, ¬ AdmitsCover Q) ↔ ∀ k ≥ 8, ∀ r, (holes (sharpBox k) r).Nonempty := by
  refine ⟨fun h k _ r => nonempty_iff_ne_empty.mpr (fun hr => h _ ⟨sharpBox_odd k,r,hr⟩),?_⟩
  intro h Q hq
  classical
  have hex : ∃ N, AdmitsCover N := ⟨Q,hq⟩
  let N := Nat.find hex
  have hn : AdmitsCover N := Nat.find_spec hex
  obtain ⟨hk,hd⟩ := minimal_sharpBox hn (fun _ hl => Nat.find_min hex hl)
  obtain ⟨ho,r,hr⟩ := hn
  have hb := sharpBox_odd N.primeFactors.card
  have hz : sharpBox N.primeFactors.card ≠ 0 := by rw [Nat.odd_iff] at hb; omega
  apply (h _ hk r).ne_empty
  apply (Shell.full_iff hz).mpr
  intro x
  obtain ⟨d,hd',hit⟩ := (Shell.full_iff (show N ≠ 0 by rw [Nat.odd_iff] at ho; omega)).mp hr x
  obtain ⟨hne,hdiv⟩ := mem_erase.mp hd'
  exact ⟨d,mem_erase.mpr ⟨hne,Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hdiv).1.trans hd,hz⟩⟩,hit⟩

theorem erdos7_iff_sharpBoxes :
    (∀ {ι : Type} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ),
      (∀ i, 1 < n i) → (∀ i, Odd (n i)) → Function.Injective n →
      ∃ z : ℤ, ∀ i, ¬ (n i : ℤ) ∣ z - a i) ↔
    (∀ k ≥ 8, ∀ r, (holes (sharpBox k) r).Nonempty) := by
  rw [Shell.erdos7_iff_rankBoxes,← sharpBox_iff,Shell.rankBox_iff]
  exact forall_congr' fun k => forall_congr' fun _ =>
    ⟨fun h hc => by obtain ⟨_,r,hr⟩ := hc; exact (h r).ne_empty hr,
      fun h r => nonempty_iff_ne_empty.mpr (fun hr => h ⟨Shell.rankBox_odd k,r,hr⟩)⟩

theorem eight_caps : (List.map (fun p => ceiling p 29) [3,5,7,11,13,17,19,23]) =
    [19,10,6,4,4,3,3,3] := by decide +kernel

end OddSieve.Exchange
