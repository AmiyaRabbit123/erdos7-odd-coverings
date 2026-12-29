module

public import Erdos7.TensorInteger

@[expose] public section

/-! Digit pullback and translation averaging. The comparison map need not
be injective, surjective, or measure preserving. All counts are integral. -/

namespace OddSieve
open Finset

def readDigits (p P : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | h+1, x => x % p + P * readDigits p P h (x / p)

theorem digit_reflect {p P : ℕ} (hp : 0 < p) (hle : p ≤ P) {h s x y : ℕ}
    (hs : s ≤ h) (he : readDigits p P h x ≡ readDigits p P h y [MOD P^s]) :
    x ≡ y [MOD p^s] := by
  induction s generalizing h x y with
  | zero => rw [pow_zero]; exact Nat.modEq_one
  | succ s ih =>
    cases h with
    | zero => omega
    | succ h =>
      rw [readDigits, readDigits, pow_succ'] at he
      have hlo := he.of_dvd (dvd_mul_right P (P^s))
      have heq : x % p = y % p := by
        have hh : x % p ≡ y % p [MOD P] := by
          simpa only [Nat.ModEq, Nat.add_mul_mod_self_left] using hlo
        exact hh.eq_of_lt_of_lt ((Nat.mod_lt x hp).trans_le hle)
          ((Nat.mod_lt y hp).trans_le hle)
      rw [heq] at he
      have ht := Nat.ModEq.mul_left_cancel' (show P ≠ 0 by omega)
        (Nat.ModEq.add_left_cancel' _ he)
      have hv := (ih (Nat.le_of_succ_le_succ hs) ht).mul_left' p
      have hv' := hv.add_left (y % p)
      rw [← heq, Nat.mod_add_div, heq, Nat.mod_add_div] at hv'
      rw [pow_succ']
      exact hv'

variable {ι κ : Type} [Fintype ι]

theorem translate_sum {Q : ℕ} [NeZero Q] (U : Finset ℕ) (hu : U ⊆ range Q) (x : ℕ) :
    (∑ z : ZMod Q, if ((x : ZMod Q) + z).val ∈ U then 1 else 0) = U.card := by
  have he : (∑ y ∈ range Q, if y ∈ U then 1 else 0) = U.card := by
    rw [← card_filter, show (range Q).filter (fun y => y ∈ U) = U by
      ext y; simp only [mem_filter]; exact and_iff_right_of_imp fun h => hu h]
  refine Eq.trans ?_ he
  apply sum_bij (fun z _ => ((x : ZMod Q) + z).val)
  · exact fun _ _ => mem_range.mpr (ZMod.val_lt _)
  · exact fun _ _ _ _ h => add_left_cancel (ZMod.val_injective Q h)
  · intro b hb
    refine ⟨(b : ZMod Q) - x, mem_univ _, ?_⟩
    rw [add_sub_cancel, ZMod.val_natCast_of_lt (mem_range.mp hb)]
  · intro _ _; rfl

def survivors (Q : ℕ) (n : ι → ℕ) (a : ι → ℤ) :=
  (range Q).filter fun x : ℕ => ∀ i, ¬ (n i : ℤ) ∣ ((x : ℤ) - a i)

theorem density_pullback {N Q G : ℕ} (n m : ι → ℕ) (a : ι → ℤ) (f : ℕ → ℕ)
    (hQ : Q ≠ 0) (hd : ∀ i, n i ∣ Q) (hN : N ≠ 0) (hm : ∀ i, m i ∣ N)
    (hgt : ∀ i, 1 < m i) (hinj : Function.Injective m)
    (href : ∀ i x y, f x ≡ f y [MOD n i] → x ≡ y [MOD m i])
    (hmiss : ∀ r, G ≤ (TowerGrid.missed N (N.divisors.erase 1) r).card) :
    Q * G ≤ N * (survivors Q n a).card := by
  classical
  let : NeZero Q := ⟨hQ⟩
  let U := survivors Q n a
  let g (z : ZMod Q) (x : ℕ) := ((f x : ZMod Q) + z).val
  have hadd (i : ι) (z : ZMod Q) (x : ℕ) : g z x ≡ f x + z.val [MOD n i] := by
    apply Nat.ModEq.of_dvd (hd i)
    rw [← ZMod.natCast_eq_natCast_iff]
    simp only [g, ZMod.natCast_zmod_val, Nat.cast_add]
  have point (z : ZMod Q) : G ≤ ∑ x ∈ range N, if g z x ∈ U then 1 else 0 := by
    have hb : ∀ i, ∃ y : ℕ, ∀ x : ℕ, (n i : ℤ) ∣ (g z x : ℤ) - a i → x ≡ y [MOD m i] := by
      intro i
      by_cases hit : ∃ y : ℕ, (n i : ℤ) ∣ (g z y : ℤ) - a i
      · obtain ⟨y, hy⟩ := hit
        refine ⟨y, fun x hx => href i x y ?_⟩
        have he : g z x ≡ g z y [MOD n i] := Nat.modEq_iff_dvd.mpr (by
          simpa only [sub_sub_sub_cancel_right] using dvd_sub hy hx)
        exact Nat.ModEq.add_right_cancel' _ ((hadd i z x).symm.trans (he.trans (hadd i z y)))
      · exact ⟨0, fun x hx => (hit ⟨x, hx⟩).elim⟩
    choose b hb using hb
    have hL := Finset.lcm_dvd (s := univ) (f := m) (fun i _ => hm i)
    have h := TowerGrid.missed_int_ge m (fun i => (b i : ℤ)) hgt hinj hN hL hmiss
    rw [← card_filter]
    refine h.trans (card_le_card ?_)
    intro x hx
    obtain ⟨hxN, hx⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hxN, mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ?_⟩⟩
    exact fun i hi => hx i (Nat.modEq_iff_dvd.mp (hb i x hi).symm)
  calc
    _ = ∑ _z : ZMod Q, G := by simp [ZMod.card]
    _ ≤ ∑ z : ZMod Q, ∑ x ∈ range N, if g z x ∈ U then 1 else 0 := sum_le_sum fun z _ => point z
    _ = N * U.card := by
      rw [sum_comm]
      have he (x : ℕ) : (∑ z : ZMod Q, if g z x ∈ U then 1 else 0) = U.card :=
        translate_sum U (filter_subset _ _) (f x)
      simp_rw [he]
      simp

variable [Fintype κ]

def period (p e : κ → ℕ) := ∏ i, p i ^ e i

theorem period_injective {p : κ → ℕ} (hp : ∀ i, 1 < p i)
    (hc : Pairwise fun i j => Nat.Coprime (p i) (p j)) : Function.Injective (period p) := by
  classical
  have mono (e f : κ → ℕ) (h : period p e ∣ period p f) (i : κ) : e i ≤ f i := by
    have h1 : p i ^ e i ∣ period p f :=
      dvd_trans (dvd_prod_of_mem (fun j => p j ^ e j) (mem_univ i)) h
    have h2 : Nat.Coprime (p i ^ e i) (∏ j ∈ univ.erase i, p j ^ f j) :=
      Nat.Coprime.prod_right fun j hj => (hc (mem_erase.mp hj).1.symm).pow _ _
    unfold period at h1
    rw [← prod_erase_mul univ (fun j => p j ^ f j) (mem_univ i)] at h1
    exact (Nat.pow_dvd_pow_iff_le_right (hp i)).mp (h2.dvd_of_dvd_mul_left h1)
  intro e f h
  exact funext fun i => le_antisymm (mono e f (dvd_of_eq h) i) (mono f e (dvd_of_eq h.symm) i)

theorem digits_crt {p P : κ → ℕ} (e : κ → ℕ) (hp : ∀ i, 1 < p i) (hle : ∀ i, p i ≤ P i)
    (hc : Pairwise fun i j => Nat.Coprime (p i) (p j))
    (hC : Pairwise fun i j => Nat.Coprime (P i) (P j)) :
    ∃ f : ℕ → ℕ, ∀ s : κ → ℕ, (∀ i, s i ≤ e i) → ∀ x y,
      f x ≡ f y [MOD period P s] → x ≡ y [MOD period p s] := by
  classical
  have hpos : ∀ i ∈ (univ : Finset κ), P i ^ e i ≠ 0 :=
    fun i _ => pow_ne_zero _ (ne_of_gt (lt_trans Nat.zero_lt_one ((hp i).trans_le (hle i))))
  have hpair : ((univ : Finset κ) : Set κ).Pairwise
      (Function.onFun Nat.Coprime (fun i => P i ^ e i)) :=
    fun _ _ _ _ h => (hC h).pow _ _
  let crt (x : ℕ) := Nat.chineseRemainderOfFinset
    (fun i => readDigits (p i) (P i) (e i) x) (fun i => P i ^ e i) univ hpos hpair
  refine ⟨fun x => (crt x).val, ?_⟩
  intro s hs x y he
  have hcoord (i : κ) : x ≡ y [MOD p i ^ s i] := by
    have hd := Nat.pow_dvd_pow (P i) (hs i)
    have hx := ((crt x).prop i (mem_univ i)).of_dvd hd
    have hy := ((crt y).prop i (mem_univ i)).of_dvd hd
    have hxy := he.of_dvd (dvd_prod_of_mem (fun j => P j ^ s j) (mem_univ i))
    exact digit_reflect (lt_trans Nat.zero_lt_one (hp i)) (hle i) (hs i)
      (hx.symm.trans (hxy.trans hy))
  suffices ∀ S : Finset κ, x ≡ y [MOD ∏ i ∈ S, p i ^ s i] from this univ
  intro S
  induction S using Finset.cons_induction with
  | empty => simpa using (Nat.modEq_one (a := x) (b := y))
  | cons i S hi ih =>
    rw [prod_cons]
    have hc' : Nat.Coprime (p i ^ s i) (∏ j ∈ S, p j ^ s j) := by
      apply Nat.Coprime.prod_right
      intro j hj
      exact (hc (show i ≠ j from fun hij => hi (hij ▸ hj))).pow _ _
    exact (Nat.modEq_and_modEq_iff_modEq_mul hc').mp ⟨hcoord i, ih⟩

theorem exponent_vector {P : κ → ℕ} (hp : ∀ j, Nat.Prime (P j))
    {d : ℕ} (e : κ → ℕ) (hd : d ∣ period P e) :
    ∃ s : κ → ℕ, (∀ j, s j ≤ e j) ∧ d = period P s := by
  classical
  suffices ∀ S : Finset κ, ∀ b : ℕ, b ∣ (∏ j ∈ S, P j ^ e j) →
      ∃ s : κ → ℕ, (∀ j, s j ≤ e j) ∧ b = ∏ j ∈ S, P j ^ s j from this univ d hd
  intro S
  induction S using Finset.cons_induction with
  | empty =>
    intro b hb
    rw [prod_empty] at hb
    exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by rw [prod_empty]; exact Nat.eq_one_of_dvd_one hb⟩
  | cons i S hi ih =>
    intro b hb
    rw [prod_cons] at hb
    obtain ⟨u, v, hu, hv, huv⟩ := Nat.dvd_mul.mp hb
    obtain ⟨k, hk, huk⟩ := (Nat.dvd_prime_pow (hp i)).mp hu
    obtain ⟨s, hs, hvs⟩ := ih v hv
    refine ⟨fun j => if j = i then k else s j, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · simpa [hj] using hk
      · simpa [hj] using hs j
    · simp only [← huv, huk, hvs, prod_cons, ↓reduceIte]
      congr 1
      refine prod_congr rfl fun j hj => ?_
      simp only [show j ≠ i from fun he => hi (he ▸ hj), ↓reduceIte]

/-- A bound proved on one completed profile transfers to arbitrary distinct
divisors of the larger-prime profile, even with negative integer offsets.
The comparison period N can have extra powers, and Q need not be minimal. -/
theorem compressed_density {p P : κ → ℕ} (e : κ → ℕ)
    (hp : ∀ i, 1 < p i) (hle : ∀ i, p i ≤ P i) (hP : ∀ i, Nat.Prime (P i))
    (hc : Pairwise fun i j => Nat.Coprime (p i) (p j))
    (hC : Pairwise fun i j => Nat.Coprime (P i) (P j))
    {Q N G : ℕ} (n : ι → ℕ) (a : ι → ℤ)
    (hQ : Q ≠ 0) (hN : N ≠ 0) (hn : ∀ i, 1 < n i) (hinj : Function.Injective n)
    (hd : ∀ i, n i ∣ Q) (hlarge : Q ∣ period P e) (hsmall : period p e ∣ N)
    (hmiss : ∀ r, G ≤ (TowerGrid.missed N (N.divisors.erase 1) r).card) :
    Q * G ≤ N * (survivors Q n a).card := by
  classical
  choose s hs heq using fun i => exponent_vector hP e ((hd i).trans hlarge)
  let m := fun i => period p (s i)
  have hm (i : ι) : m i ∣ N := by
    apply dvd_trans _ hsmall
    exact prod_dvd_prod_of_dvd _ _ fun j _ => Nat.pow_dvd_pow (p j) (hs i j)
  have hg (i : ι) : 1 < m i := by
    have hpos : 0 < m i := finset_prod_pos_exact fun j _ =>
      Nat.pow_pos (lt_trans Nat.zero_lt_one (hp j))
    have hne : m i ≠ 1 := by
      intro h
      have hz : s i = fun _ => 0 := period_injective hp hc (by
        change m i = period p (fun _ => 0)
        simp [h, period])
      have hi := hn i
      rw [heq i, hz] at hi
      simp [period] at hi
    omega
  have hinjm : Function.Injective m := by
    intro i j hij
    have hsij : s i = s j := period_injective hp hc hij
    apply hinj
    rw [heq i, heq j, hsij]
  obtain ⟨f, hf⟩ := digits_crt e hp hle hc hC
  refine density_pullback n m a f hQ hd hN hm hg hinjm ?_ hmiss
  intro i x y hxy
  rw [heq i] at hxy
  exact hf (s i) (hs i) x y hxy

theorem density_strict {Q N G D H : ℕ} (hQ : 0 < Q)
    (hgap : N < D * G) (htransfer : Q * G ≤ N * H) : Q < D * H := by
  apply Nat.lt_of_mul_lt_mul_left (a := N)
  calc
    N * Q = Q * N := mul_comm _ _
    _ < Q * (D * G) := Nat.mul_lt_mul_of_pos_left hgap hQ
    _ = D * (Q * G) := mul_left_comm _ _ _
    _ ≤ D * (N * H) := Nat.mul_le_mul_left _ htransfer
    _ = N * (D * H) := mul_left_comm _ _ _

end OddSieve
