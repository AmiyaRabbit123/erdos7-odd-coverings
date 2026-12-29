module

public import Erdos7.SieveFloor
public import Erdos7.Bridge

@[expose] public section

/-! The remaining exact obligations. Non-emptiness suffices for exclusion,
but the density statement requires a quantitative lower bound. -/

namespace OddSieve
open Finset Twelve

theorem covering_bound_iff_21 :
    (∀ {ι : Type} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ),
      (∀ i, 1 < n i) → (∀ i, Odd (n i)) → Function.Injective n →
      (∀ x : ℤ, ∃ i, (n i : ℤ) ∣ x - a i) → 2000000000000000 < univ.lcm n) ↔
    (∀ N ∈ residual, ∀ r, (TowerGrid.missed N (divis N) r).Nonempty) := by
  constructor
  · intro h N hN r
    obtain ⟨hpos,ho,hb⟩ := exception_properties N (List.mem_filter.mp hN).1
    let n : ↥(divis N) → ℕ := Subtype.val
    let a := fun i : ↥(divis N) => (r (n i) : ℤ)
    have hd (i : ↥(divis N)) : n i ∣ N := (Nat.mem_divisors.mp (mem_erase.mp i.property).2).1
    have hn (i : ↥(divis N)) : 1 < n i := by
      obtain ⟨hne,hi⟩ := mem_erase.mp i.property
      exact lt_of_le_of_ne (Nat.pos_of_mem_divisors hi) (Ne.symm hne)
    have hodd (i : ↥(divis N)) : Odd (n i) := by
      rw [Nat.odd_iff]
      by_contra hne
      have ht : 2 ∣ n i := by omega
      have := ht.trans (hd i)
      omega
    by_contra hempty
    have hl := Nat.le_of_dvd hpos (lcm_dvd (s := univ) (f := n) (fun i _ => hd i))
    apply (not_lt_of_ge (hl.trans hb))
    apply h n a hn hodd Subtype.val_injective
    apply (Erdos7.coversInt_iff_forall_lt (r := a) hpos.ne' hd).mpr
    intro x hx hxN
    by_contra hmiss
    apply hempty
    refine ⟨x.toNat, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩⟩
    intro d hD he
    apply hmiss
    refine ⟨⟨d,hD⟩, ?_⟩
    have hh := Nat.modEq_iff_dvd.mp (show x.toNat ≡ r d [MOD d] from he).symm
    rw [Int.toNat_of_nonneg hx] at hh
    exact hh
  · intro h ι _ n a hn ho hinj hcov
    by_contra! hb
    obtain ⟨_,N,hN,r,he⟩ := odd_covering_reduces_to_21 n a hn ho hinj hcov hb
    exact (h N hN r).ne_empty he

theorem transfer_density_at {k : ℕ} {P e : Fin k → ℕ} (hk : k ≤ 12) (hs : StrictMono P)
    (hp : ∀ i, Nat.Prime (P i)) (hgt : ∀ i, 2 < P i)
    (h : DensityAt (period (basis k) e)) : DensityAt (period P e) := by
  intro ι _ n a hn hinj hd
  have hq : 0 < period P e := finset_prod_pos_exact fun i _ => Nat.pow_pos (hp i).pos
  have ht : ∀ i : Fin 12, 1 < base i := by decide
  have hb : 0 < period (basis k) e := finset_prod_pos_exact fun i _ =>
    Nat.pow_pos (Nat.zero_lt_one.trans (ht ⟨i.val,i.isLt.trans_le hk⟩))
  obtain ⟨r,hr⟩ := pullback_witness (e := e) hk hs hp hgt hq.ne' rfl hb.ne' dvd_rfl n a hn hinj hd
  exact density_strict hq (DensityAt.completed h r) hr

theorem basis_odd {k : ℕ} (hk : k ≤ 12) (e : Fin k → ℕ) : Odd (period (basis k) e) := by
  have ho : ∀ i, base i % 2 = 1 := by decide
  exact prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
    (fun i _ => (Nat.odd_iff.mpr (ho ⟨i.val,i.isLt.trans_le hk⟩)).pow)

theorem compressed_floor {k : ℕ} {P e : Fin k → ℕ} (hk : k ≤ 12) (hs : StrictMono P)
    (hp : ∀ i, Nat.Prime (P i)) (hgt : ∀ i, 2 < P i)
    (hb : period (basis k) e < 168131152814625) : DensityAt (period P e) :=
  transfer_density_at hk hs hp hgt (density_below_168131152814625 (basis_odd hk e) hb)

theorem compressed_target_of_21 {k : ℕ} {P e : Fin k → ℕ} (hk : k ≤ 12) (hs : StrictMono P)
    (hp : ∀ i, Nat.Prime (P i)) (hgt : ∀ i, 2 < P i)
    (hb : period (basis k) e ≤ 2000000000000000)
    (remaining : ∀ N ∈ residual, ∀ r, N < 5000000 * (TowerGrid.missed N (divis N) r).card) :
    DensityAt (period P e) :=
  transfer_density_at hk hs hp hgt (bounded_density_iff_21.mpr remaining _ (basis_odd hk e) hb)

end OddSieve
