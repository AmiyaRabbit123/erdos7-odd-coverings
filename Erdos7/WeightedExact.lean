module

public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

@[expose] public section

theorem prod_dvd_of_pairwise_coprime_exact {ι : Type*} {t : Finset ι} {f : ι → ℕ} {N : ℕ}
    (hdvd : ∀ i ∈ t, f i ∣ N)
    (hcop : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Nat.Coprime (f i) (f j)) :
    ∏ i ∈ t, f i ∣ N := by
  classical
  induction t using Finset.cons_induction with
  | empty => simp
  | cons i s his ih =>
    rw [Finset.prod_cons]
    have h1 : f i ∣ N := hdvd i (Finset.mem_cons_self ..)
    have h2 : ∏ j ∈ s, f j ∣ N :=
      ih (fun j hj => hdvd j (Finset.mem_cons_of_mem hj))
        (fun j hj k hk hjk =>
          hcop j (Finset.mem_cons_of_mem hj) k (Finset.mem_cons_of_mem hk) hjk)
    have hcp : Nat.Coprime (f i) (∏ j ∈ s, f j) :=
      Nat.Coprime.prod_right fun j hj =>
        hcop i (Finset.mem_cons_self ..) j (Finset.mem_cons_of_mem hj)
          (by rintro rfl; exact his hj)
    exact hcp.mul_dvd_of_dvd_of_dvd h1 h2

theorem finset_prod_pos_exact {ι : Type*} {t : Finset ι} {f : ι → ℕ}
    (hf : ∀ i ∈ t, 0 < f i) : 0 < ∏ i ∈ t, f i := by
  classical
  induction t using Finset.cons_induction with
  | empty => simp
  | cons i s his ih =>
    rw [Finset.prod_cons]
    exact Nat.mul_pos (hf i (Finset.mem_cons_self ..))
      (ih (fun j hj => hf j (Finset.mem_cons_of_mem hj)))

theorem finset_prod_le_exact {ι : Type*} {t : Finset ι} {f g : ι → ℕ}
    (hfg : ∀ i ∈ t, f i ≤ g i) : (∏ i ∈ t, f i) ≤ ∏ i ∈ t, g i := by
  classical
  induction t using Finset.cons_induction with
  | empty => simp
  | cons i s his ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact Nat.mul_le_mul (hfg i (Finset.mem_cons_self ..)) (ih fun j hj => hfg j (Finset.mem_cons_of_mem hj))

theorem modEq_prod_of_finset_exact {ι : Type*} (t : Finset ι) (s : ι → ℕ)
    (hcop : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Nat.Coprime (s i) (s j))
    {a b : ℕ} (hmod : ∀ i ∈ t, a ≡ b [MOD s i]) :
    a ≡ b [MOD ∏ i ∈ t, s i] := by
  classical
  induction t using Finset.cons_induction with
  | empty =>
    change a % 1 = b % 1
    rw [Nat.mod_one, Nat.mod_one]
  | cons i u hi ih =>
    rw [Finset.prod_cons]
    apply (Nat.modEq_and_modEq_iff_modEq_mul
      (Nat.Coprime.prod_right fun j hj =>
        hcop i (Finset.mem_cons_self ..) j (Finset.mem_cons_of_mem hj)
          (by rintro rfl; exact hi hj))).1
    exact ⟨hmod i (Finset.mem_cons_self ..),
      ih
        (fun j hj k hk hjk =>
          hcop j (Finset.mem_cons_of_mem hj) k (Finset.mem_cons_of_mem hk) hjk)
        (fun j hj => hmod j (Finset.mem_cons_of_mem hj))⟩

theorem card_filter_mod_eq_avoid_exact {N d r : ℕ} (U : Finset (ℕ × ℕ))
    (hdvd : d ∣ N) (hdpos : 0 < d)
    (hUdvd : ∀ p ∈ U, p.1 ∣ N) (hUone : ∀ p ∈ U, 1 < p.1)
    (hUres : ∀ p ∈ U, p.2 < p.1)
    (hUcop : ∀ p ∈ U, ∀ q ∈ U, p ≠ q → Nat.Coprime (p.1) (q.1))
    (hdcop : ∀ p ∈ U, Nat.Coprime d p.1) :
    ((Finset.range N).filter (fun x =>
      x % d = r % d ∧ ∀ p ∈ U, x % p.1 ≠ p.2)).card =
      (N / (d * ∏ p ∈ U, p.1)) * ∏ p ∈ U, (p.1 - 1) := by
  classical
  set P : ℕ := d * ∏ p ∈ U, p.1 with hPdef
  have hU0 : ∀ p ∈ U, p.1 ≠ 0 := fun p hp =>
    (lt_trans one_pos (hUone p hp)).ne'
  have hPdvd : P ∣ N := by
    rw [hPdef]
    exact (Nat.Coprime.prod_right hdcop).mul_dvd_of_dvd_of_dvd hdvd
      (prod_dvd_of_pairwise_coprime_exact hUdvd hUcop)
  have hPpos : 0 < P := by
    rw [hPdef]
    exact Nat.mul_pos hdpos (finset_prod_pos_exact fun p hp => lt_trans one_pos (hUone p hp))
  let I := Option (ℕ × ℕ)
  let V : Finset I := insert none (U.image some)
  let s : I → ℕ := fun i => match i with
    | none => d
    | some p => p.1
  let a : (∀ p ∈ U, ℕ) → I → ℕ := fun b i => match i with
    | none => r
    | some p => if hp : p ∈ U then b p hp else 0
  have hVmem_none : (none : I) ∈ V := by simp [V]
  have hsome_image_mem : ∀ p, some p ∈ U.image some ↔ p ∈ U := by
    intro p
    constructor
    · intro hp
      obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hp
      exact (Option.some.inj heq).symm ▸ hq
    · intro hp
      exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hsomeV : ∀ p, some p ∈ V ↔ p ∈ U := by
    intro p
    rw [show V = insert none (U.image some) by rfl]
    simp [hsome_image_mem p]
  have hVmem_some : ∀ p ∈ U, some p ∈ V := by
    intro p hp
    exact (hsomeV p).mpr hp
  have hs0 : ∀ i ∈ V, s i ≠ 0 := by
    intro i hi
    rcases i with _ | p
    · simpa [s] using hdpos.ne'
    · have hpU : p ∈ U := by
        exact (hsomeV p).mp hi
      simpa [s] using hU0 p hpU
  have hVpair : (↑V : Set I).Pairwise (Function.onFun Nat.Coprime s) := by
    intro i hi j hj hij
    rcases i with _ | p <;> rcases j with _ | q
    · exact False.elim (hij rfl)
    · have hqU : q ∈ U := by
        exact (hsomeV q).mp hj
      simpa [s] using hdcop q hqU
    · have hpU : p ∈ U := by
        exact (hsomeV p).mp hi
      simpa [s] using (hdcop p hpU).symm
    · have hpU : p ∈ U := by
        exact (hsomeV p).mp hi
      have hqU : q ∈ U := by
        exact (hsomeV q).mp hj
      have hpq : p ≠ q := by
        intro h
        exact hij (congrArg some h)
      simpa [s] using hUcop p hpU q hqU hpq
  have hVprod : ∏ i ∈ V, s i = P := by
    have hnone : (none : I) ∉ U.image some := by
      intro h
      obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp h
      cases heq
    rw [show V = insert none (U.image some) by rfl, Finset.prod_insert hnone]
    rw [Finset.prod_image (by
      intro p hp q hq heq
      exact Option.some.inj heq)]
  have hPdvd_d : d ∣ P := by
    rw [hPdef]
    exact dvd_mul_right _ _
  have hPdvd_p : ∀ p ∈ U, p.1 ∣ P := by
    intro p hp
    rw [hPdef]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q => q.1) hp) d
  set D := U.pi (fun p => (Finset.range p.1).erase (p.2 % p.1)) with hDdef
  let crt : (∀ p ∈ U, ℕ) → ℕ := fun b =>
    (Nat.chineseRemainderOfFinset (a b) s V hs0 hVpair : ℕ)
  have hcrt_lt : ∀ b, crt b < P := by
    intro b
    rw [← hVprod]
    exact Nat.chineseRemainderOfFinset_lt_prod _ _ hs0 hVpair
  have hcrt_mod_none : ∀ b, crt b % d = r % d := by
    intro b
    have hh := (Nat.chineseRemainderOfFinset (a b) s V hs0 hVpair).prop none hVmem_none
    change crt b % d = r % d
    simpa [crt, a, s, Nat.ModEq] using hh
  have hcrt_mod_some : ∀ b ∈ D, ∀ p (hp : p ∈ U),
      crt b % p.1 = b p hp := by
    intro b hb p hp
    have hh := (Nat.chineseRemainderOfFinset (a b) s V hs0 hVpair).prop
      (some p) (hVmem_some p hp)
    have hlt : b p hp < p.1 := Finset.mem_range.mp
      (Finset.mem_of_mem_erase (Finset.mem_pi.mp hb p hp))
    change crt b % p.1 = b p hp
    simpa [crt, a, s, hp, Nat.ModEq, Nat.mod_eq_of_lt hlt] using hh
  let B := D ×ˢ Finset.range (N / P)
  let A := (Finset.range N).filter (fun x =>
    x % d = r % d ∧ ∀ p ∈ U, x % p.1 ≠ p.2)
  have hmaps : ∀ bk ∈ B, crt bk.1 + P * bk.2 ∈ A := by
    rintro ⟨b, k⟩ hbk
    rw [Finset.mem_product] at hbk
    obtain ⟨hb, hk⟩ := hbk
    rw [Finset.mem_range] at hk
    change crt b + P * k ∈ (Finset.range N).filter (fun x =>
      x % d = r % d ∧ ∀ p ∈ U, x % p.1 ≠ p.2)
    rw [Finset.mem_filter, Finset.mem_range]
    constructor
    · calc
        crt b + P * k < P + P * k := Nat.add_lt_add_right (hcrt_lt b) _
        _ = P * (k + 1) := by simp [Nat.mul_succ, Nat.add_comm]
        _ ≤ P * (N / P) := Nat.mul_le_mul_left P (Nat.succ_le_of_lt hk)
        _ = N := Nat.mul_div_cancel' hPdvd
    · constructor
      · obtain ⟨q, hq⟩ := hPdvd_d
        rw [hq, mul_assoc, Nat.add_mul_mod_self_left, hcrt_mod_none]
      · intro p hp hbad
        have hpmod := hcrt_mod_some b hb p hp
        obtain ⟨q, hq⟩ := hPdvd_p p hp
        rw [hq, mul_assoc, Nat.add_mul_mod_self_left, hpmod] at hbad
        have hmem : b p (by exact hp) ∈
            (Finset.range p.1).erase (p.2 % p.1) := Finset.mem_pi.mp hb p hp
        have hlt : b p (by exact hp) < p.1 :=
          Finset.mem_range.mp (Finset.mem_of_mem_erase hmem)
        have heq : b p (by exact hp) = p.2 % p.1 := by
          simpa [Nat.mod_eq_of_lt (hUres p hp)] using hbad
        exact Finset.ne_of_mem_erase hmem heq
  have hinjmap : Set.InjOn (fun bk :
      ((p : ℕ × ℕ) → p ∈ U → ℕ) × ℕ => crt bk.1 + P * bk.2) (B : Set _) := by
    rintro ⟨b, k⟩ hbk ⟨b', k'⟩ hbk' heq
    simp only [B, Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hbk hbk'
    obtain ⟨hb, -⟩ := hbk
    obtain ⟨hb', -⟩ := hbk'
    change crt b + P * k = crt b' + P * k' at heq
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
      have h1 := hcrt_mod_some b hb p hp
      have h2 := hcrt_mod_some b' hb' p hp
      rw [← h1, ← h2, hc]
    exact Prod.ext hbfun hk'
  have hsurj : ∀ x ∈ A, ∃ bk ∈ B, crt bk.1 + P * bk.2 = x := by
    intro x hx
    change x ∈ (Finset.range N).filter (fun x =>
      x % d = r % d ∧ ∀ p ∈ U, x % p.1 ≠ p.2) at hx
    rw [Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨hxN, hxd, havoid⟩ := hx
    let b : (∀ p ∈ U, ℕ) := fun p hp => x % p.1
    have hb : b ∈ D := by
      rw [hDdef, Finset.mem_pi]
      intro p hp
      rw [Finset.mem_erase]
      constructor
      · intro heq
        apply havoid p hp
        simpa [b, Nat.mod_eq_of_lt (hUres p hp)] using heq
      · exact Finset.mem_range.mpr (Nat.mod_lt _ (lt_trans one_pos (hUone p hp)))
    have hk : x / P ∈ Finset.range (N / P) := by
      rw [Finset.mem_range]
      exact Nat.div_lt_div_of_lt_of_dvd hPdvd hxN
    have hmod : ∀ i ∈ V, x ≡ crt b [MOD s i] := by
      intro i hi
      rcases i with _ | p
      · change x % d = crt b % d
        exact hxd.trans (hcrt_mod_none b).symm
      · have hpU : p ∈ U := (hsomeV p).mp hi
        have hxp : x % p.1 = b p hpU := by rfl
        change x % p.1 = crt b % p.1
        rw [hxp, hcrt_mod_some b hb p hpU]
    have hmodP : x ≡ crt b [MOD P] := by
      rw [← hVprod]
      exact modEq_prod_of_finset_exact V s
        (fun i hi j hj hij => hVpair hi hj hij) hmod
    have hmodP' : x % P = crt b := by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt (hcrt_lt b)] using hmodP
    refine ⟨(b, x / P), Finset.mem_product.mpr ⟨hb, hk⟩, ?_⟩
    have hdecomp := Nat.div_add_mod x P
    change crt b + P * (x / P) = x
    rw [← hmodP']
    simpa [Nat.mul_comm, add_comm] using hdecomp
  have hcard : B.card = A.card := by
    apply Finset.card_bij (fun bk _ => crt bk.1 + P * bk.2)
    · exact hmaps
    · exact fun a ha b hb h => hinjmap ha hb h
    · intro b hb
      obtain ⟨a, ha, h⟩ := hsurj b hb
      exact ⟨a, ha, h⟩
  have hDcard : D.card = ∏ p ∈ U, (p.1 - 1) := by
    rw [hDdef, Finset.card_pi]
    exact Finset.prod_congr rfl fun p hp => by
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.mod_lt _
          (lt_trans one_pos (hUone p hp)))), Finset.card_range]
  have hBcard : B.card = N / P * ∏ p ∈ U, (p.1 - 1) := by
    change (D ×ˢ Finset.range (N / P)).card = _
    rw [Finset.card_product, hDcard, Finset.card_range, mul_comm]
  change A.card = _
  calc
    A.card = B.card := hcard.symm
    _ = N / P * ∏ p ∈ U, (p.1 - 1) := hBcard
    _ = (N / (d * ∏ p ∈ U, p.1)) * ∏ p ∈ U, (p.1 - 1) := by rw [hPdef]

theorem card_filter_mod_eq_avoid_le_weighted {N d r : ℕ} (U : Finset (ℕ × ℕ))
    (hdvd : d ∣ N) (hdpos : 0 < d)
    (hUdvd : ∀ p ∈ U, p.1 ∣ N) (hUone : ∀ p ∈ U, 1 < p.1)
    (hUres : ∀ p ∈ U, p.2 < p.1)
    (hUcop : ∀ p ∈ U, ∀ q ∈ U, p ≠ q → Nat.Coprime p.1 q.1) :
    ((Finset.range N).filter (fun x =>
      x % d = r % d ∧ ∀ p ∈ U, x % p.1 ≠ p.2)).card ≤
      (N / (d * ∏ p ∈ U.filter (fun p => Nat.Coprime d p.1), p.1)) *
        ∏ p ∈ U.filter (fun p => Nat.Coprime d p.1), (p.1 - 1) := by
  classical
  let V := U.filter (fun p => Nat.Coprime d p.1)
  have hVdvd : ∀ p ∈ V, p.1 ∣ N := by
    intro p hp
    exact hUdvd p (Finset.mem_filter.mp hp).1
  have hVone : ∀ p ∈ V, 1 < p.1 := by
    intro p hp
    exact hUone p (Finset.mem_filter.mp hp).1
  have hVres : ∀ p ∈ V, p.2 < p.1 := by
    intro p hp
    exact hUres p (Finset.mem_filter.mp hp).1
  have hVcop : ∀ p ∈ V, ∀ q ∈ V, p ≠ q → Nat.Coprime p.1 q.1 := by
    intro p hp q hq hpq
    exact hUcop p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq
  have hdcop : ∀ p ∈ V, Nat.Coprime d p.1 := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  have hEq := card_filter_mod_eq_avoid_exact (r := r) V hdvd hdpos hVdvd hVone hVres hVcop hdcop
  let A := (Finset.range N).filter (fun x =>
    x % d = r % d ∧ ∀ p ∈ U, x % p.1 ≠ p.2)
  let B := (Finset.range N).filter (fun x =>
    x % d = r % d ∧ ∀ p ∈ V, x % p.1 ≠ p.2)
  have hsub : A ⊆ B := by
    intro x hx
    change x ∈ (Finset.range N).filter (fun x =>
      x % d = r % d ∧ ∀ p ∈ U, x % p.1 ≠ p.2) at hx
    change x ∈ (Finset.range N).filter (fun x =>
      x % d = r % d ∧ ∀ p ∈ V, x % p.1 ≠ p.2)
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, hx.2.1, ?_⟩
    intro p hp
    exact hx.2.2 p ((Finset.mem_filter.mp hp).1)
  change A.card ≤ (N / (d * ∏ p ∈ U.filter (fun p => Nat.Coprime d p.1), p.1)) *
      ∏ p ∈ U.filter (fun p => Nat.Coprime d p.1), (p.1 - 1)
  calc
    A.card ≤ B.card := Finset.card_le_card hsub
    _ = (N / (d * ∏ p ∈ V, p.1)) * ∏ p ∈ V, (p.1 - 1) := by
      exact hEq
    _ = (N / (d * ∏ p ∈ U.filter (fun p => Nat.Coprime d p.1), p.1)) *
        ∏ p ∈ U.filter (fun p => Nat.Coprime d p.1), (p.1 - 1) := by
      rfl

theorem weighted_term_relax_exact {N d : ℕ} {V T : Finset ℕ}
    (hVT : V ⊆ T) (hTdvd : ∀ t ∈ T, t ∣ N) (hTone : ∀ t ∈ T, 1 < t)
    (hTcop : ∀ t ∈ T, ∀ u ∈ T, t ≠ u → Nat.Coprime t u)
    (hdvd : d ∣ N) (hdpos : 0 < d)
    (hdcop : ∀ t ∈ T, Nat.Coprime d t) :
    (N / (d * ∏ t ∈ T, t)) * ∏ t ∈ T, (t - 1) ≤
      (N / (d * ∏ t ∈ V, t)) * ∏ t ∈ V, (t - 1) := by
  classical
  have hT0 : ∀ t ∈ T, t ≠ 0 := fun t ht => (lt_trans one_pos (hTone t ht)).ne'
  have hPT : d * ∏ t ∈ T, t ∣ N := by
    exact (Nat.Coprime.prod_right hdcop).mul_dvd_of_dvd_of_dvd hdvd
      (prod_dvd_of_pairwise_coprime_exact hTdvd hTcop)
  have hTprodpos : 0 < ∏ t ∈ T, t :=
    finset_prod_pos_exact fun t ht => lt_trans one_pos (hTone t ht)
  have hVprodpos : 0 < ∏ t ∈ V, t :=
    finset_prod_pos_exact fun t ht => lt_trans one_pos (hTone t (hVT ht))
  have hdiff : (∏ t ∈ T \ V, t) * ∏ t ∈ V, t = ∏ t ∈ T, t :=
    Finset.prod_sdiff hVT
  have hdiff1 : (∏ t ∈ T \ V, (t - 1)) * ∏ t ∈ V, (t - 1) =
      ∏ t ∈ T, (t - 1) := Finset.prod_sdiff hVT
  have hQle : ∏ t ∈ T \ V, (t - 1) ≤ ∏ t ∈ T \ V, t :=
    finset_prod_le_exact fun t ht => Nat.sub_le t 1
  obtain ⟨m, hm⟩ := hPT
  have hDpos : 0 < d * ∏ t ∈ T, t := Nat.mul_pos hdpos hTprodpos
  have hNT : N / (d * ∏ t ∈ T, t) = m := by
    rw [hm, Nat.mul_div_cancel_left _ hDpos]
  have hNV : N / (d * ∏ t ∈ V, t) = (∏ t ∈ T \ V, t) * m := by
    rw [hm, ← hdiff]
    calc
      ((d * ((∏ t ∈ T \ V, t) * ∏ t ∈ V, t)) * m) /
          (d * ∏ t ∈ V, t) =
          ((∏ t ∈ T \ V, t) * (d * ∏ t ∈ V, t) * m) /
            (d * ∏ t ∈ V, t) := by ring_nf
      _ = (∏ t ∈ T \ V, t) * m := by
        rw [mul_assoc, Nat.mul_div_assoc _ (dvd_mul_right _ _),
          Nat.mul_div_cancel_left _ (Nat.mul_pos hdpos hVprodpos)]
  calc
    (N / (d * ∏ t ∈ T, t)) * ∏ t ∈ T, (t - 1) =
        (∏ t ∈ T \ V, (t - 1)) * (m * ∏ t ∈ V, (t - 1)) := by
      rw [hNT, ← hdiff1]
      ring_nf
    _ ≤ (∏ t ∈ T \ V, t) * (m * ∏ t ∈ V, (t - 1)) :=
      Nat.mul_le_mul_right _ hQle
    _ = (N / (d * ∏ t ∈ V, t)) * ∏ t ∈ V, (t - 1) := by
      rw [hNV]
      ring_nf
