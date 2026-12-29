module

public import Erdos7.SieveFirst

@[expose] public section

/-! Close the five residual periods with the first-slot discount. -/

namespace OddSieve
open Finset

section
set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 8192

theorem first_1176 : firstCheck 1176918069702375 = true := by decide +kernel
theorem first_1582 : firstCheck 1582751886841125 = true := by decide +kernel
theorem first_1788 : firstCheck 1788304079937375 = true := by decide +kernel
theorem first_1421 : firstCheck 1421472473796375 = true := by decide +kernel
theorem first_1513 : firstCheck 1513180375331625 = true := by decide +kernel

end

theorem first_all : five.all firstCheck = true := by
  simp only [five,List.all_cons,List.all_nil,first_1176,first_1421,first_1513,
    first_1582,first_1788,Bool.and_true]

theorem five_density {N : ℕ} (hn : N ∈ five) : FullDensity N :=
  firstCheck_sound hn (List.all_eq_true.mp first_all N hn)

theorem bounded_density : ∀ Q : ℕ, Odd Q → Q ≤ 2000000000000000 → DensityAt Q :=
  bounded_density_iff_five.mpr (fun _ hn => five_density hn)

theorem compressed_density_bound {k : ℕ} {P e : Fin k → ℕ} (hk : k ≤ 12) (hs : StrictMono P)
    (hp : ∀ i, Nat.Prime (P i)) (hgt : ∀ i, 2 < P i)
    (hb : period (basis k) e ≤ 2000000000000000) : DensityAt (period P e) :=
  transfer_density_at hk hs hp hgt (bounded_density _ (basis_odd hk e) hb)

theorem odd_distinct_density {ι : Type} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hn : ∀ i, 1 < n i) (hodd : ∀ i, Odd (n i)) (hinj : Function.Injective n)
    (hb : univ.lcm n ≤ 2000000000000000) :
    univ.lcm n < 5000000 * (survivors (univ.lcm n) n a).card :=
  bounded_density _ (odd_lcm hodd) hb n a hn hinj (fun i => dvd_lcm (mem_univ i))

theorem odd_covering_lcm_gt_2000000000000000 {ι : Type} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hn : ∀ i, 1 < n i) (hodd : ∀ i, Odd (n i)) (hinj : Function.Injective n)
    (hcov : ∀ x : ℤ, ∃ i, (n i : ℤ) ∣ x - a i) : 2000000000000000 < univ.lcm n := by
  by_contra! hb
  have hg := odd_distinct_density n a hn hodd hinj hb
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (survivors (univ.lcm n) n a).card by omega)
  obtain ⟨i,hi⟩ := hcov x
  exact (mem_filter.mp hx).2 i hi

end OddSieve
