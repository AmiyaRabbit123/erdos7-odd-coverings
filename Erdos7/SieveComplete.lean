module

public import Erdos7.SieveScan

@[expose] public section

/-! From an accepted rank scan to arbitrary integer congruence families. -/

namespace OddSieve
open Finset Twelve

variable {k Q : ℕ}

theorem split_powers (p t e : Fin k → ℕ) (he : ∀ i, 1 ≤ e i) :
    ∃ w, Supports (List.ofFn fun i => (p i,t i)) w ∧
      period p e = radical (List.ofFn fun i => (p i,t i)) * w := by
  induction k with
  | zero => exact ⟨1, by simp [Supports], by simp [period, radical]⟩
  | succ k ih =>
    obtain ⟨w,hw,heq⟩ := ih (fun i => p i.succ) (fun i => t i.succ)
      (fun i => e i.succ) (fun i => he i.succ)
    simp only [List.ofFn_succ, Supports, radical]
    refine ⟨p 0 ^ (e 0 - 1) * w, ⟨_,_,rfl,hw⟩, ?_⟩
    have hh : p 0 ^ e 0 = p 0 * p 0 ^ (e 0 - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (he 0)]
    unfold period at heq ⊢
    rw [Fin.prod_univ_succ, hh, heq]
    ac_rfl

def basis (k : ℕ) (i : Fin k) := small i.val

theorem rank_verified (hk : 0 < k) (ok : runRank k = true) (e : Fin k → ℕ)
    (he : ∀ i, 1 ≤ e i) (hp : ∀ i, 1 < basis k i) (hb : period (basis k) e ≤ 2000000000000000) :
    Verified (period (basis k) e) := by
  obtain ⟨w,hw,heq⟩ := split_powers (basis k) (fun i => thresholds i.val) e he
  change Supports (plan k) w at hw
  change period (basis k) e = radical (plan k) * w at heq
  have hpos : 0 < period (basis k) e := finset_prod_pos_exact fun i _ =>
    Nat.pow_pos (lt_trans Nat.zero_lt_one (hp i))
  rw [heq] at hb hpos ⊢
  have hl := (Nat.le_div_iff_mul_le (Nat.pos_of_mul_pos_right hpos)).mpr
    (le_trans (mul_comm _ _).le hb)
  have hh : ∃ l, plan k = (3,0)::l := by
    cases k with
    | zero => omega
    | succ k => rw [plan, List.ofFn_succ]; exact ⟨_,rfl⟩
  obtain ⟨l,hl'⟩ := hh
  unfold runRank at ok
  rw [hl'] at ok hw hl ⊢
  exact scan_full hw (Nat.pos_of_mul_pos_left hpos) hl ok

variable {ι : Type} [Fintype ι]

theorem verified_density {P e : Fin k → ℕ} (hk : k ≤ 12) (hs : StrictMono P)
    (hp : ∀ i, Nat.Prime (P i)) (hgt : ∀ i, 2 < P i) (hQ : Q ≠ 0) (hfact : Q = period P e)
    (cert : Verified (period (basis k) e)) (n : ι → ℕ) (a : ι → ℤ) (hn : ∀ i, 1 < n i)
    (hinj : Function.Injective n) (hd : ∀ i, n i ∣ Q) : Q < 5000000 * (survivors Q n a).card := by
  have ht : ∀ i : Fin 12, 1 < base i := by decide
  have hc : ∀ i j, i ≠ j → (base i).Coprime (base j) := by decide
  let f (i : Fin k) : Fin 12 := ⟨i.val, i.isLt.trans_le hk⟩
  have hc' : Pairwise fun i j => Nat.Coprime (basis k i) (basis k j) := by
    intro i j hij
    exact hc (f i) (f j) fun he => hij (Fin.ext (congrArg (@Fin.val 12) he))
  obtain ⟨N,G,H,hcN,hdiv,hgap⟩ := cert
  refine density_strict (Nat.pos_of_ne_zero hQ) hgap ?_
  exact compressed_density e (p := basis k) (fun i => ht (f i))
    (fun i => rank_lower hs hp hgt i (by omega)) hp hc'
    (fun i j hij => (Nat.coprime_primes (hp i) (hp j)).mpr (hs.injective.ne hij))
    n a hQ hcN.1 hn hinj hd (dvd_of_eq hfact) hdiv hcN.missed

theorem scan_density (n : ι → ℕ) (a : ι → ℤ) (hn : ∀ i, 1 < n i)
    (hinj : Function.Injective n) (hd : ∀ i, n i ∣ Q) (ho : Odd Q)
    (hb : Q ≤ 2000000000000000) (hk : Q.primeFactors.card = k) (hk0 : 0 < k)
    (ok : runRank k = true) : Q < 5000000 * (survivors Q n a).card := by
  have hQ : Q ≠ 0 := by rw [Nat.odd_iff] at ho; omega
  have hk12 : k ≤ 12 := hk ▸ rank_max ho hb
  obtain ⟨P,e,hs,hp,hgt,he,hfact⟩ := sorted_factors hQ ho hk
  have hle (i : Fin k) : basis k i ≤ P i := rank_lower hs hp hgt i (by omega)
  have hm : period (basis k) e ≤ period P e := finset_prod_le_exact
    fun i _ => Nat.pow_le_pow_left (hle i) (e i)
  have ht : ∀ i : Fin 12, 1 < base i := by decide
  have hv := rank_verified hk0 ok e he (fun i => ht ⟨i.val, i.isLt.trans_le hk12⟩)
    (hm.trans (hfact.ge.trans hb))
  exact verified_density hk12 hs hp hgt hQ hfact hv n a hn hinj hd

end OddSieve
