module

public import Erdos7.TensorGrid
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# A class intersecting a CRT grid

The theorem below treats the coordinates which are coprime to a given class
modulus as free.  Coordinates sharing a prime with the class are simply
discarded, which is exactly the monotone relaxation used in the grid-volume
certificate.
-/

theorem card_filter_mod_pi_class_le {N d r : ℕ} (U : Finset (ℕ × ℕ))
    (A : (ℕ × ℕ) → Finset ℕ)
    (hdvd : d ∣ N) (hdpos : 0 < d)
    (hUdvd : ∀ p ∈ U, p.1 ∣ N)
    (hUpos : ∀ p ∈ U, 0 < p.1)
    (hAsub : ∀ p ∈ U, A p ⊆ Finset.range p.1)
    (hUcop : ∀ p ∈ U, ∀ q ∈ U, p ≠ q → Nat.Coprime p.1 q.1)
    (hfree : ∀ p ∈ U, Nat.Coprime d p.1)
    (hdisj : (d, r % d) ∉ U) :
    ((Finset.range N).filter (fun x =>
      x % d = r % d ∧ ∀ p ∈ U, x % p.1 ∈ A p)).card ≤
      (N / (d * ∏ p ∈ U, p.1)) * ∏ p ∈ U, (A p).card := by
  classical
  let V : Finset (ℕ × ℕ) := insert (d, r % d) U
  let C : (ℕ × ℕ) → Finset ℕ := fun q =>
    if q = (d, r % d) then {r % d} else A q
  have hVdvd : ∀ p ∈ V, p.1 ∣ N := by
    intro p hp
    rw [show V = insert (d, r % d) U by rfl, Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · exact hdvd
    · exact hUdvd p hp
  have hVpos : ∀ p ∈ V, 0 < p.1 := by
    intro p hp
    rw [show V = insert (d, r % d) U by rfl, Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · exact hdpos
    · exact hUpos p hp
  have hVsub : ∀ p ∈ V, C p ⊆ Finset.range p.1 := by
    intro p hp
    rw [show V = insert (d, r % d) U by rfl, Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · simp [C, Finset.mem_range.mpr (Nat.mod_lt _ hdpos)]
    · intro x hx
      have hpne : p ≠ (d, r % d) := by
        intro h
        exact hdisj (h.symm ▸ hp)
      simp [C, hpne] at hx
      exact hAsub p hp hx
  have hVcop : ∀ p ∈ V, ∀ q ∈ V, p ≠ q → Nat.Coprime p.1 q.1 := by
    intro p hp q hq hpq
    rw [show V = insert (d, r % d) U by rfl, Finset.mem_insert] at hp hq
    rcases hp with rfl | hp <;> rcases hq with rfl | hq
    · exact False.elim (hpq rfl)
    · simpa using hfree q hq
    · simpa using (hfree p hp).symm
    · exact hUcop p hp q hq hpq
  have hEq := card_filter_mod_pi V C hVdvd hVpos hVsub hVcop
  have hVprod : ∏ p ∈ V, p.1 = d * ∏ p ∈ U, p.1 := by
    rw [show V = insert (d, r % d) U by rfl,
      Finset.prod_insert hdisj]
  have hCprod : ∏ p ∈ V, (C p).card = ∏ p ∈ U, (A p).card := by
    have hprodC : ∏ p ∈ U, (C p).card = ∏ p ∈ U, (A p).card := by
      apply Finset.prod_congr rfl
      intro p hp
      have hpne : p ≠ (d, r % d) := by
        intro h
        exact hdisj (h.symm ▸ hp)
      simp [C, hpne]
    rw [show V = insert (d, r % d) U by rfl,
      Finset.prod_insert hdisj]
    simp [C, hprodC]
  have hsub : (Finset.range N).filter (fun x =>
      x % d = r % d ∧ ∀ p ∈ U, x % p.1 ∈ A p) ⊆
      (Finset.range N).filter (fun x => ∀ p ∈ V, x % p.1 ∈ C p) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    intro p hp
    rw [Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · simpa [C] using hx.2.1
    · have hpne : p ≠ (d, r % d) := by
        intro h
        exact hdisj (h.symm ▸ hp)
      simpa [C, hpne] using hx.2.2 p hp
  have hcard := Finset.card_le_card hsub
  rw [hEq, hVprod, hCprod] at hcard
  simpa [Nat.mul_assoc] using hcard

theorem card_filter_mod_pi_class_mul_lower_le
    {N d r : ℕ} (U : Finset (ℕ × ℕ))
    (A : (ℕ × ℕ) → Finset ℕ) (u : (ℕ × ℕ) → ℕ)
    (hdvd : d ∣ N) (hdpos : 0 < d)
    (hUdvd : ∀ p ∈ U, p.1 ∣ N)
    (hUpos : ∀ p ∈ U, 0 < p.1)
    (hAsub : ∀ p ∈ U, A p ⊆ Finset.range p.1)
    (hUcop : ∀ p ∈ U, ∀ q ∈ U, p ≠ q → Nat.Coprime p.1 q.1)
    (hdisj : (d, r % d) ∉ U.filter (fun p => Nat.Coprime d p.1))
    (hAlower : ∀ p ∈ U, u p ≤ (A p).card) :
    (∏ p ∈ U, u p) *
        ((Finset.range N).filter (fun x =>
          x % d = r % d ∧ ∀ p ∈ U, x % p.1 ∈ A p)).card ≤
      ((Finset.range N).filter (fun x =>
        ∀ p ∈ U, x % p.1 ∈ A p)).card *
        ((N / (d * ∏ p ∈ U.filter (fun p => Nat.Coprime d p.1), p.1)) *
          ∏ p ∈ U.filter (fun p => Nat.Coprime d p.1), u p) := by
  classical
  let F : Finset (ℕ × ℕ) := U.filter (fun p => Nat.Coprime d p.1)
  have hFsub : F ⊆ U := Finset.filter_subset _ _
  have hFfree : ∀ p ∈ F, Nat.Coprime d p.1 := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  have hclass := card_filter_mod_pi_class_le (r := r) F A hdvd hdpos
    (fun p hp => hUdvd p (hFsub hp)) (fun p hp => hUpos p (hFsub hp))
    (fun p hp => hAsub p (hFsub hp))
    (fun p hp q hq => hUcop p (hFsub hp) q (hFsub hq)) hFfree hdisj
  let H : ℕ := N / (d * ∏ p ∈ F, p.1)
  have hclass' : ((Finset.range N).filter (fun x =>
      x % d = r % d ∧ ∀ p ∈ U, x % p.1 ∈ A p)).card ≤
      H * ∏ p ∈ F, (A p).card := by
    apply le_trans (Finset.card_le_card ?_) hclass
    intro x hx
    obtain ⟨hxN, heq, hxA⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxN, heq, fun p hp => hxA p (hFsub hp)⟩
  have hsplitU :
      (∏ p ∈ U \ F, u p) * ∏ p ∈ F, u p = ∏ p ∈ U, u p :=
    Finset.prod_sdiff hFsub
  have hsplitA :
      (∏ p ∈ U \ F, (A p).card) * ∏ p ∈ F, (A p).card =
        ∏ p ∈ U, (A p).card :=
    Finset.prod_sdiff hFsub
  have hshared : ∏ p ∈ U \ F, u p ≤ ∏ p ∈ U \ F, (A p).card := by
    exact finset_prod_le_exact (fun p hp => hAlower p
      ((Finset.mem_sdiff.mp hp).1))
  by_cases hN : N = 0
  · simp [hN]
  have hrep : 1 ≤ N / (∏ p ∈ U, p.1) :=
    (Nat.le_div_iff_mul_le (finset_prod_pos_exact hUpos)).mpr (by
      rw [one_mul]
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero hN)
        (prod_dvd_of_pairwise_coprime_exact hUdvd hUcop))
  rw [card_filter_mod_pi U A hUdvd hUpos hAsub hUcop]
  calc
    (∏ p ∈ U, u p) *
        ((Finset.range N).filter (fun x =>
          x % d = r % d ∧ ∀ p ∈ U, x % p.1 ∈ A p)).card
        ≤ (∏ p ∈ U, u p) * (H * ∏ p ∈ F, (A p).card) :=
      Nat.mul_le_mul_left _ hclass'
    _ = H * ((∏ p ∈ U, u p) * ∏ p ∈ F, (A p).card) := by ring
    _ ≤ H * ((∏ p ∈ U \ F, (A p).card) * (∏ p ∈ F, u p) *
        ∏ p ∈ F, (A p).card) := by
      rw [← hsplitU]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hshared))
    _ = (∏ p ∈ U, (A p).card) * (H * ∏ p ∈ F, u p) := by
      rw [← hsplitA]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hrep)

