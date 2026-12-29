module

public import Erdos7.SieveStep

@[expose] public section

/-! Kernel-computable histogram updates. A prime-power coordinate uses
only e+1 intervals, even if the coordinate is much larger than memory. -/

namespace OddSieve
open Finset

variable {p q e z v : ℕ}

def geom (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | e+1 => p^e + geom p e

theorem budget_all (hq : q ≠ 0) : ∑ d ∈ q.divisors, q / d = budget q + q := by
  unfold budget divis
  rw [← sum_erase_add _ _ (Nat.one_mem_divisors.mpr hq), Nat.div_one]

theorem budget_pow (hp : p.Prime) (e : ℕ) : budget (p^e) = geom p e := by
  induction e with
  | zero => simp [budget, divis, geom]
  | succ e ih =>
    have hb := budget_all (pow_ne_zero (e+1) hp.ne_zero)
    have ha := budget_all (pow_ne_zero e hp.ne_zero)
    rw [Nat.sum_divisors_prime_pow hp, sum_range_succ'] at hb
    rw [Nat.sum_divisors_prime_pow hp] at ha
    have he (j : ℕ) : p^(e+1) / p^(j+1) = p^e / p^j := by
      rw [pow_succ', pow_succ' p j, Nat.mul_div_mul_left _ _ hp.pos]
    simp only [he, pow_zero, Nat.div_one] at hb
    rw [geom]
    omega

theorem active_empty (h : q ≤ z) : active q z = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro d hd
  exact (not_lt_of_ge ((Nat.div_le_self q d).trans h)) (mem_filter.mp hd).2

theorem active_pow (hp : p.Prime) (hz : z < p^(e+1)) :
    (active (p^(e+1)) z).card = (active (p^e) z).card + 1 := by
  unfold active
  rw [card_filter, Nat.sum_divisors_prime_pow hp, sum_range_succ', card_filter,
    Nat.sum_divisors_prime_pow hp]
  have he (j : ℕ) : p^(e+1) / p^(j+1) = p^e / p^j := by
    rw [pow_succ', pow_succ' p j, Nat.mul_div_mul_left _ _ hp.pos]
  simp only [he, pow_zero, Nat.div_one, hz, ↓reduceIte]

def foldBands (p : ℕ) : ℕ → ℕ → ℕ → (ℕ → ℕ) → ℕ
  | 0, v, u, f => v * f (u+1)
  | e+1, v, u, f => (v - p^e) * f (u+1) + foldBands p e (min v (p^e)) (u+1) f

theorem sum_bands (hp : p.Prime) (hv : v ≤ p^e) (u : ℕ) (f : ℕ → ℕ) :
    (∑ z ∈ range v, f (u + (active (p^e) z).card)) = foldBands p e v u f := by
  induction e generalizing u v with
  | zero =>
    rw [pow_zero] at hv ⊢
    have h : (active 1 0).card = 1 := by decide
    rcases show v = 0 ∨ v = 1 by omega with rfl | rfl <;> simp [foldBands, h]
  | succ e ih =>
    let a := min v (p^e)
    have hd : v = a + (v - p^e) := by unfold a; omega
    have hx (z : ℕ) (hz : z < v) :
        f (u + (active (p^(e+1)) z).card) = f (u+1 + (active (p^e) z).card) := by
      rw [active_pow hp (hz.trans_le hv)]
      congr 1
      omega
    rw [foldBands, add_comm ((v - p^e) * _), ← ih (min_le_right v (p^e)) (u+1)]
    conv_lhs => rw [hd, sum_range_add]
    congr 1
    · exact sum_congr rfl fun z hz => hx z (lt_of_lt_of_le (mem_range.mp hz) (min_le_left _ _))
    · rw [show (v-p^e) * f (u+1) = ∑ _z ∈ range (v-p^e), f (u+1) by simp]
      apply sum_congr rfl
      intro z hz
      rw [mem_range] at hz
      have hge : p^e ≤ a + z := by unfold a; omega
      rw [hx _ (by omega), active_empty hge, card_empty, add_zero]

def fastPush (H : Histogram) (p e v : ℕ) : Histogram := fun m t =>
  foldBands p e v 0 (fun k => H (m*k) t)

theorem push_pow (hp : p.Prime) (hv : v ≤ p^e) (H : Histogram) :
    push H (p^e) v = fastPush H p e v := by
  funext m t
  simpa only [push, fastPush, zero_add] using sum_bands hp hv 0 (fun k => H (m*k) t)

end OddSieve
