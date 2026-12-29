module

public import Erdos7.TensorClass
public import Erdos7.PrimePowerGrid

@[expose] public section

/-! Each coordinate is `(q, p)` with `q = p ^ (e p)`. The first step removes
one residue class for each positive power of the base up to that height. -/

namespace TowerGrid

def pure (U : Finset (ℕ × ℕ)) (e : ℕ → ℕ) : Finset ℕ :=
  U.biUnion fun t => (Finset.univ : Finset (Fin (e t.2))).image
    (fun j => t.2 ^ (j.val + 1))

def floor (e : ℕ → ℕ) (t : ℕ × ℕ) : ℕ := primePowerSurvivorFloor t.2 (e t.2)

def fibre (e r : ℕ → ℕ) (t : ℕ × ℕ) : Finset ℕ :=
  primePowerSurvivors t.2 (e t.2) fun j =>
    let d := t.2 ^ (j.val + 1)
    r d % d

def cost (N : ℕ) (U : Finset (ℕ × ℕ)) (e : ℕ → ℕ) (d : ℕ) : ℕ :=
  let F := U.filter (fun t => Nat.Coprime d t.1)
  N / (d * ∏ t ∈ F, t.1) * ∏ t ∈ F, floor e t

def missed (N : ℕ) (D : Finset ℕ) (r : ℕ → ℕ) : Finset ℕ :=
  (Finset.range N).filter fun x => ∀ d ∈ D, x % d ≠ r d % d

theorem avoids_pure {U : Finset (ℕ × ℕ)} {e r : ℕ → ℕ} {x : ℕ}
    (hq : ∀ t ∈ U, t.1 = t.2 ^ e t.2)
    (hx : ∀ t ∈ U, x % t.1 ∈ fibre e r t) :
    ∀ d ∈ pure U e, x % d ≠ r d % d := by
  intro d hd
  obtain ⟨t, ht, hj⟩ := Finset.mem_biUnion.mp hd
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hj
  have h := (Finset.mem_filter.mp (hx t ht)).2 j
  have hdvd : t.2 ^ (j.val + 1) ∣ t.1 := by
    rw [hq t ht]
    exact Nat.pow_dvd_pow t.2 j.isLt
  rw [Nat.mod_mod_of_dvd x hdvd] at h
  exact h

/-- A relative volume bound gives an absolute deficit even when some
prime-power classes are nested, so the actual box is larger than its floor. -/
theorem missed_ge {N : ℕ} (U : Finset (ℕ × ℕ)) (e : ℕ → ℕ) (D : Finset ℕ)
    (hq : ∀ t ∈ U, t.1 = t.2 ^ e t.2)
    (hprod : ∏ t ∈ U, t.1 = N) (hN : 0 < N)
    (hcop : ∀ t ∈ U, ∀ v ∈ U, t ≠ v → Nat.Coprime t.1 v.1)
    (hD : ∀ d ∈ D, 1 < d ∧ d ∣ N) (r : ℕ → ℕ) :
    (∏ t ∈ U, floor e t) - (∑ d ∈ D \ pure U e, cost N U e d) ≤
      (missed N D r).card := by
  classical
  let A := fibre e r
  let G := (Finset.range N).filter (fun x => ∀ t ∈ U, x % t.1 ∈ A t)
  let C := D \ pure U e
  let B := fun d => (Finset.range N).filter (fun x =>
    x % d = r d % d ∧ ∀ t ∈ U, x % t.1 ∈ A t)
  let W := ∏ t ∈ U, floor e t
  let K := ∑ d ∈ C, cost N U e d
  have hu : ∀ t ∈ U, t.1 ∣ N := by
    intro t ht
    rw [← hprod]
    exact Finset.dvd_prod_of_mem Prod.fst ht
  have hp : ∀ t ∈ U, 0 < t.1 := fun t ht => Nat.pos_of_dvd_of_pos (hu t ht) hN
  have hs : ∀ t ∈ U, A t ⊆ Finset.range t.1 := by
    intro t ht
    rw [hq t ht]
    exact Finset.filter_subset _ _
  have hl : ∀ t ∈ U, floor e t ≤ (A t).card := fun t _ =>
    prime_power_survivors_card_ge (p := t.2) (e := e t.2) _
  have hw : W ≤ G.card := by
    unfold G
    rw [card_filter_mod_pi U A hu hp hs hcop, hprod, Nat.div_self hN, one_mul]
    exact finset_prod_le_exact hl
  have hb : ∀ d ∈ C, W * (B d).card ≤ G.card * cost N U e d := by
    intro d hd
    obtain ⟨hd1, hdvd⟩ := hD d (Finset.mem_sdiff.mp hd).1
    apply card_filter_mod_pi_class_mul_lower_le (r := r d) U A (floor e)
      hdvd (by omega) hu hp hs hcop _ hl
    intro h
    have heq : Nat.gcd d d = 1 := (Finset.mem_filter.mp h).2
    rw [Nat.gcd_self] at heq
    omega
  have hsum : W * (C.biUnion B).card ≤ G.card * K := by
    refine (Nat.mul_le_mul_left W (Finset.card_biUnion_le (s := C) (t := B))).trans ?_
    unfold K
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum hb
  have hsub : G \ C.biUnion B ⊆ missed N D r := by
    intro x hx
    obtain ⟨hg, hn⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hxn, ha⟩ := Finset.mem_filter.mp hg
    refine Finset.mem_filter.mpr ⟨hxn, ?_⟩
    intro d hd heq
    by_cases h : d ∈ pure U e
    · exact avoids_pure hq ha d h heq
    · exact hn (Finset.mem_biUnion.mpr ⟨d, Finset.mem_sdiff.mpr ⟨hd, h⟩,
        Finset.mem_filter.mpr ⟨hxn, heq, ha⟩⟩)
  have hsubG : C.biUnion B ⊆ G := by
    intro x hx
    obtain ⟨d, _, h⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hxn, _, ha⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨hxn, ha⟩
  apply le_trans _ (Finset.card_le_card hsub)
  rw [Finset.card_sdiff_of_subset hsubG]
  change W - K ≤ G.card - (C.biUnion B).card
  by_cases h : W ≤ K
  · exact (Nat.sub_eq_zero_of_le h).symm ▸ Nat.zero_le _
  have hW : 0 < W := by omega
  apply Nat.le_of_mul_le_mul_left _ hW
  calc
    W * (W - K) ≤ G.card * (W - K) := Nat.mul_le_mul_right _ hw
    _ = W * G.card - G.card * K := by rw [Nat.mul_sub, mul_comm G.card W]
    _ ≤ W * (G.card - (C.biUnion B).card) := by
      rw [Nat.mul_sub]
      exact Nat.sub_le_sub_left hsum _

end TowerGrid
