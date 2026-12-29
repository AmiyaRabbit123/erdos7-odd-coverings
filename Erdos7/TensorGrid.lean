module

public import Erdos7.WeightedExact
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Pi

@[expose] public section

/-!
# CRT grids with arbitrary coordinate fibres

`card_filter_mod_pi` is the CRT counting lemma needed for the prime-power
tower argument.  Unlike `card_filter_mod_eq_avoid_exact`, the allowed residues
in each coordinate are arbitrary finite sets.  This lets the later argument
remove all pure prime-power classes first and retain the surviving coordinate
fibres as a tensor grid.
-/

theorem card_filter_mod_pi {N : ℕ} (U : Finset (ℕ × ℕ))
    (A : (ℕ × ℕ) → Finset ℕ)
    (hUdvd : ∀ p ∈ U, p.1 ∣ N)
    (hUpos : ∀ p ∈ U, 0 < p.1)
    (hUsub : ∀ p ∈ U, A p ⊆ Finset.range p.1)
    (hUcop : ∀ p ∈ U, ∀ q ∈ U, p ≠ q → Nat.Coprime p.1 q.1) :
    ((Finset.range N).filter (fun x => ∀ p ∈ U, x % p.1 ∈ A p)).card =
      (N / ∏ p ∈ U, p.1) * ∏ p ∈ U, (A p).card := by
  classical
  let P : ℕ := ∏ p ∈ U, p.1
  have hPdvd : P ∣ N := prod_dvd_of_pairwise_coprime_exact hUdvd hUcop
  have hPpos : 0 < P := finset_prod_pos_exact hUpos
  have hU0 : ∀ p ∈ U, p.1 ≠ 0 := fun p hp => (hUpos p hp).ne'
  have hUpair : (U : Set (ℕ × ℕ)).Pairwise
      (Function.onFun Nat.Coprime Prod.fst) := by
    intro p hp q hq hpq
    exact hUcop p (Finset.mem_coe.mp hp) q (Finset.mem_coe.mp hq) hpq
  let D : Finset ((p : ℕ × ℕ) → p ∈ U → ℕ) := U.pi A
  let crt : (∀ p ∈ U, ℕ) → ℕ := fun b =>
    (Nat.chineseRemainderOfFinset (fun p => if hp : p ∈ U then b p hp else 0) Prod.fst U
      (fun p hp => hU0 p hp) hUpair : ℕ)
  have hcrt_lt : ∀ b, crt b < P := by
    intro b
    rw [show P = ∏ p ∈ U, p.1 by rfl]
    exact Nat.chineseRemainderOfFinset_lt_prod _ _
      (fun p hp => hU0 p hp) hUpair
  have hcrt_mod : ∀ b ∈ D, ∀ p (hp : p ∈ U),
      crt b % p.1 = b p hp := by
    intro b hb p hp
    have hh := (Nat.chineseRemainderOfFinset
      (fun q => if hq : q ∈ U then b q hq else 0) Prod.fst U
      (fun q hq => hU0 q hq) hUpair).prop p hp
    have hlt : b p hp < p.1 := Finset.mem_range.mp
      (hUsub p hp (Finset.mem_pi.mp hb p hp))
    change crt b % p.1 = b p hp
    simpa [Nat.ModEq, crt, hp, Nat.mod_eq_of_lt hlt] using hh
  let B := D ×ˢ Finset.range (N / P)
  let G := (Finset.range N).filter (fun x =>
    ∀ p ∈ U, x % p.1 ∈ A p)
  have hmaps : ∀ bk ∈ B, crt bk.1 + P * bk.2 ∈ G := by
    rintro ⟨b, k⟩ hbk
    rw [Finset.mem_product] at hbk
    obtain ⟨hb, hk⟩ := hbk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · calc
        crt b + P * k < P + P * k := Nat.add_lt_add_right (hcrt_lt b) _
        _ = P * (k + 1) := by simp [Nat.mul_succ, Nat.add_comm]
        _ ≤ P * (N / P) := Nat.mul_le_mul_left P (Nat.succ_le_of_lt hk)
        _ = N := Nat.mul_div_cancel' hPdvd
    · intro p hp
      change (crt b + P * k) % p.1 ∈ A p
      have hpmod := hcrt_mod b hb p hp
      have hq : p.1 ∣ P := by
        rw [show P = ∏ q ∈ U, q.1 by rfl]
        exact Finset.dvd_prod_of_mem (fun q => q.1) hp
      obtain ⟨q, hq⟩ := hq
      rw [hq, mul_assoc, Nat.add_mul_mod_self_left, hpmod]
      exact Finset.mem_pi.mp hb p hp
  have hinjmap : Set.InjOn (fun bk :
      ((p : ℕ × ℕ) → p ∈ U → ℕ) × ℕ => crt bk.1 + P * bk.2) (B : Set _) := by
    rintro ⟨b, k⟩ hbk ⟨b', k'⟩ hbk' heq
    simp only [B, Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hbk hbk'
    change crt b + P * k = crt b' + P * k' at heq
    obtain ⟨hb, -⟩ := hbk
    obtain ⟨hb', -⟩ := hbk'
    have hcb : (crt b + P * k) % P = crt b := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hcrt_lt b)]
    have hcb' : (crt b' + P * k') % P = crt b' := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hcrt_lt b')]
    have hc : crt b = crt b' := by rw [← hcb, ← hcb', heq]
    have hk' : k = k' := by
      rw [hc] at heq
      have h1 : P * k = P * k' := Nat.add_left_cancel heq
      exact Nat.eq_of_mul_eq_mul_left hPpos h1
    have hbfun : b = b' := by
      funext p hp
      have h1 := hcrt_mod b hb p hp
      have h2 := hcrt_mod b' hb' p hp
      rw [← h1, ← h2, hc]
    exact Prod.ext hbfun hk'
  have hsurj : ∀ x ∈ G, ∃ bk ∈ B, crt bk.1 + P * bk.2 = x := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨hxN, hxA⟩ := hx
    let b : (∀ p ∈ U, ℕ) := fun p hp => x % p.1
    have hb : b ∈ D := by
      rw [show D = U.pi A by rfl, Finset.mem_pi]
      intro p hp
      exact hxA p hp
    have hk : x / P ∈ Finset.range (N / P) := by
      rw [Finset.mem_range]
      exact Nat.div_lt_div_of_lt_of_dvd hPdvd hxN
    refine ⟨(b, x / P), Finset.mem_product.mpr ⟨hb, hk⟩, ?_⟩
    have hmod : x % P = crt b := by
      have hmod' : x ≡ crt b [MOD P] := by
        apply modEq_prod_of_finset_exact U Prod.fst hUpair
        intro p hp
        change x % p.1 = crt b % p.1
        rw [hcrt_mod b hb p hp]
      simpa [Nat.ModEq, Nat.mod_eq_of_lt (hcrt_lt b)] using hmod'
    have hdecomp := Nat.div_add_mod x P
    change crt b + P * (x / P) = x
    rw [← hmod]
    simpa [Nat.mul_comm, add_comm] using hdecomp
  have hcard : B.card = G.card := by
    apply Finset.card_bij (fun bk _ => crt bk.1 + P * bk.2)
    · exact hmaps
    · exact fun a ha b hb h => hinjmap ha hb h
    · intro b hb
      obtain ⟨a, ha, h⟩ := hsurj b hb
      exact ⟨a, ha, h⟩
  rw [← hcard]
  change (D ×ˢ Finset.range (N / P)).card = _
  rw [Finset.card_product, Finset.card_range, show D.card = ∏ p ∈ U, (A p).card by
    rw [show D = U.pi A by rfl, Finset.card_pi]]
  simp [P, mul_comm]

