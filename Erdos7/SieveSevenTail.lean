module

public import Erdos7.SieveEight

@[expose] public section

/-! A rank-ordered suffix of arbitrary size. Only the first seven primes
are compressed. The prime powers and divisor mass of the suffix are exact. -/

namespace OddSieve.SevenTail
open Finset Fused

def height (i : Fin 7) := [12,8,7,5,5,4,4].getD i.val 0
def core := period (basis 7) height
def stages : List (Axis × ℕ) := [(⟨7,7,1⟩,2),(⟨11,5,3⟩,4),(⟨13,5,3⟩,4),
  (⟨17,4,7⟩,8),(⟨19,4,7⟩,16)]

def pays (s : State) :=
  let z := stages.foldl trimUpdate s
  z.ok && z.N == core && decide (28*core + 40000*z.H 1 1 < 40000*27*z.G)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
theorem pays_first : pays first = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
theorem pays_second : pays second = true := by decide +kernel

variable {q : ℕ} {r : ℕ → ℕ}

theorem pay {g h a : ℕ} (hq : q ≠ 0) (ha : 28*a ≤ q)
    (hp : 28*core + 40000*h < 40000*27*g) :
    core*q < 40000*(g*(q-a)-a*h) := by
  have h1 := Nat.mul_lt_mul_of_pos_right hp (Nat.pos_of_ne_zero hq)
  have h2 := Nat.mul_le_mul_left h ha
  have h3 := Nat.mul_le_mul_left g ha
  rw [add_mul,mul_assoc 28,mul_assoc 40000,mul_assoc (40000*27),mul_comm h q] at h1
  rw [mul_left_comm,mul_comm h a,mul_comm h q] at h2
  rw [mul_left_comm] at h3
  rw [Nat.mul_sub g]
  omega

theorem at_cut {s : State} (hs : localCert r s) (hp : pays s = true)
    (hq : q ≠ 0) (hc : core.Coprime q) (ha : 28*budget q ≤ q) :
    core*q < 40000*(holes (core*q) r).card := by
  let z := stages.foldl trimUpdate s
  simp only [pays,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hp
  obtain ⟨hn,X,hx,dom,hg⟩ := local_run hs stages hp.1.1
  rw [hp.1.2] at hn hx dom hg
  obtain ⟨Y,hy,hv,hu,hb⟩ := choose_fibres (q := q) (t := 0) core X r (by omega)
  have hl : z.G * keep q 0 - budget q * z.H 1 1 ≤ (holes (core*q) r).card := by
    refine le_trans ?_ (card_le_card (inter_subset_right (s₁ := extend hc X Y)))
    rw [Nat.sub_le_iff_le_add]
    exact (Nat.mul_le_mul_right _ hg).trans ((count_live hc hn hq hx hy hv hu).trans
      (Nat.add_le_add_left (hb.trans (charge_le dom hn q 0 r)) _))
  rw [show keep q 0 = q - budget q by simp [keep]] at hl
  exact (pay hq ha hp.2).trans_le (Nat.mul_le_mul_left _ hl)

theorem core_size : core = 111273474249935022907038079879597265625 := by decide +kernel
theorem core_mass : capacity core = 325314296311098109315291569078839251200 := by
  rw [core,capacity_period (basis_primes (by decide : 7 ≤ 13)) (basis_inj (by decide))]
  decide +kernel

theorem gap (a : ℕ) (ha : 28*a ≤ q) :
    core * (q*1658880 + 70000*((a+q)*4849845)) <
    70000*1658880 * (core*q/40000 + 1 + capacity core * (a+q)) := by
  rw [core_mass,core_size]
  omega

theorem nz (f : Fin 7 → ℕ) : period (basis 7) f ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (basis_primes (by decide) i).ne_zero

theorem block (f : Fin 7 → ℕ) (hd : core ∣ period (basis 7) f)
    (hq : q ≠ 0) (co : ∀ g : Fin 7 → ℕ, (period (basis 7) g).Coprime q)
    (ht : 28 * budget q ≤ q) (r : ℕ → ℕ) :
    period (basis 7) f * q < 70000 * (holes (period (basis 7) f * q) r).card := by
  have upper := capacity_ceiling (basis_primes (by decide : 7 ≤ 13)) (basis_inj (by decide)) f
  rw [show (∏ i, (basis 7 i - 1)) = 1658880 by decide,
    show (∏ i, basis 7 i) = 4849845 by decide] at upper
  have u : capacity (period (basis 7) f * q) * (q*1658880) ≤
      period (basis 7) f * q * (capacity q * 4849845) := by
    rw [capacity_mul (nz f) hq (co f)]
    calc
      _ = capacity (period (basis 7) f) * 1658880 * (capacity q * q) := by ac_rfl
      _ ≤ _ := (Nat.mul_le_mul_right _ upper).trans (by apply le_of_eq; ac_rfl)
  have hmiss (t : ℕ → ℕ) : core*q/40000+1 ≤ (holes (core*q) t).card := by
    have h : core*q < 40000*(holes (core*q) t).card := (dichotomy t).elim
      (fun h => at_cut h pays_first hq (co height) ht) (fun h => at_cut h pays_second hq (co height) ht)
    omega
  refine height_certificate (N := core*q) (mul_ne_zero (nz height) hq) (mul_ne_zero (nz f) hq)
    (Nat.mul_dvd_mul hd dvd_rfl) u hmiss ?_ r
  have he : capacity q = budget q + q := budget_all hq
  rw [capacity_mul (show core ≠ 0 from nz height) hq (co height),he]
  conv_lhs => rw [mul_comm core q,mul_assoc q core]
  rw [mul_left_comm 70000 q 1658880,mul_assoc q (70000*1658880)]
  exact Nat.mul_lt_mul_of_pos_left (gap (budget q) ht) (Nat.pos_of_ne_zero hq)

end OddSieve.SevenTail
