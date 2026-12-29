module

public import Erdos7.TensorGrid
public import Erdos7.Capacity
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Fin

@[expose] public section

/-!
# Survivors of a prime-power tower

For one prime `p`, at most one class is available at each modulus
`p, p^2, ..., p^e`.  The union bound leaves a canonical lower bound for the
number of residues modulo `p^e` which avoid all those classes.
-/

def primePowerSurvivors (p e : ℕ) (r : Fin e → ℕ) : Finset ℕ :=
  (Finset.range (p ^ e)).filter (fun x =>
    ∀ j : Fin e, x % p ^ (j.1 + 1) ≠ r j)

def primePowerSurvivorFloor (p e : ℕ) : ℕ :=
  p ^ e - ∑ j : Fin e, p ^ e / p ^ (j.1 + 1)

theorem prime_power_survivors_card_ge {p e : ℕ} (r : Fin e → ℕ) :
    primePowerSurvivorFloor p e ≤ (primePowerSurvivors p e r).card := by
  classical
  let q := p ^ e
  let bad : Fin e → Finset ℕ := fun j =>
    (Finset.range q).filter (fun x => x % p ^ (j.1 + 1) = r j)
  let B : Finset ℕ := Finset.univ.biUnion bad
  have hbad_sub : B ⊆ Finset.range q := by
    intro x hx
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hxj).1
  have hsurv_eq : primePowerSurvivors p e r = Finset.range q \ B := by
    apply Finset.ext
    intro x
    rw [show primePowerSurvivors p e r =
      (Finset.range q).filter (fun x =>
        ∀ j : Fin e, x % p ^ (j.1 + 1) ≠ r j) by rfl]
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hxq, hgood⟩
      refine ⟨hxq, ?_⟩
      intro hB
      obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hB
      exact (hgood j) (Finset.mem_filter.mp hxj).2
    · rintro ⟨hxq, hxnot⟩
      refine ⟨hxq, ?_⟩
      intro j hj
      apply hxnot
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
        Finset.mem_filter.mpr ⟨hxq, hj⟩⟩
  have hcardB : B.card ≤ ∑ j : Fin e, (bad j).card := by
    simpa [B] using (Finset.card_biUnion_le
      (s := (Finset.univ : Finset (Fin e))) (t := bad))
  have hbadcard : ∀ j : Fin e, (bad j).card ≤ q / p ^ (j.1 + 1) := by
    intro j
    dsimp [bad]
    exact card_filter_mod_le q (p ^ (j.1 + 1)) (r j)
      (by
        simpa [q] using Nat.pow_dvd_pow p (Nat.succ_le_iff.mpr j.isLt))
  have hsum : B.card ≤ ∑ j : Fin e, q / p ^ (j.1 + 1) :=
    le_trans hcardB (Finset.sum_le_sum fun j hj => hbadcard j)
  have hcard : (primePowerSurvivors p e r).card = q - B.card := by
    rw [hsurv_eq, Finset.card_sdiff_of_subset hbad_sub, Finset.card_range]
  rw [show primePowerSurvivorFloor p e =
      q - ∑ j : Fin e, q / p ^ (j.1 + 1) by rfl]
  rw [hcard]
  omega

