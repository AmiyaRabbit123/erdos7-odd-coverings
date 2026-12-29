module

public import Erdos7.SieveTwelveTests

@[expose] public section

namespace OddSieve.Twelve

def small (i : ℕ) := [3,5,7,11,13,17,19,23,29,31,37,41,43].getD i 0
def base (i : Fin 12) := small i.val

theorem dispatch {U : ℕ} (hU : U ≤ 2000000000000000) (ho : Odd U)
    (hd : 152125131763605 ∣ U) :
    ∃ as N G, check as N G = true ∧ U ∣ N ∧ N < 5000000 * G := by
  obtain ⟨w, rfl⟩ := hd
  have hlt : w < 14 := Nat.lt_of_mul_lt_mul_left (a := 152125131763605)
    (lt_of_le_of_lt hU (by decide))
  have hwodd : w % 2 = 1 := by
    rw [Nat.odd_iff, Nat.mul_mod] at ho
    simpa using ho
  clear ho hU
  have hw : w = 1 ∨ w = 3 ∨ w = 5 ∨ w = 7 ∨ w = 9 ∨ w = 11 ∨ w = 13 := by omega
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, test3, by decide, by decide⟩
  · exact ⟨_, _, _, test3, by decide, by decide⟩
  · exact ⟨_, _, _, test5, by decide, by decide⟩
  · exact ⟨_, _, _, test7, by decide, by decide⟩
  · exact ⟨_, _, _, test3, by decide, by decide⟩
  · exact ⟨_, _, _, test11, by decide, by decide⟩
  · exact ⟨_, _, _, test13, by decide, by decide⟩

theorem compressed {ι : Type} [Fintype ι] {Q : ℕ} (P e : Fin 12 → ℕ)
    (hP : ∀ i, Nat.Prime (P i)) (hin : Function.Injective P) (hle : ∀ i, base i ≤ P i)
    (he : ∀ i, 1 ≤ e i) (hQ : Q ≠ 0) (hdQ : Q ∣ period P e)
    (hsize : period base e ≤ 2000000000000000)
    (n : ι → ℕ) (a : ι → ℤ) (hn : ∀ i, 1 < n i) (hinj : Function.Injective n)
    (hd : ∀ i, n i ∣ Q) : Q < 5000000 * (survivors Q n a).card := by
  have hbase : (∏ i, base i) = 152125131763605 := by decide
  have hdiv : 152125131763605 ∣ period base e := by
    rw [← hbase]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => dvd_pow_self _ (Nat.ne_of_gt (he i))
  have hod : ∀ i, base i % 2 = 1 := by decide
  have ho : Odd (period base e) := Finset.prod_induction _ Odd (fun _ _ => Odd.mul)
    odd_one (fun i _ => (Nat.odd_iff.mpr (hod i)).pow)
  obtain ⟨_, _, _, hcheck, hsmall, hgap⟩ := dispatch hsize ho hdiv
  have hc : ∀ i j, i ≠ j → (base i).Coprime (base j) := by decide
  exact checked_density e (p := base) (by decide) hle hP (fun i j h => hc i j h)
    (fun i j h => (Nat.coprime_primes (hP i) (hP j)).mpr (hin.ne h))
    n a hQ hn hinj hd hdQ hsmall hcheck hgap

end OddSieve.Twelve
