module

public import Erdos7.TensorBound

@[expose] public section

namespace TowerGrid

/-- Factor the divisor enumeration before evaluating any concrete certificate. -/
theorem divisors_mul_image {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).divisors = (a.divisors ×ˢ b.divisors).image (fun t => t.1 * t.2) := by
  ext d
  constructor
  · intro hd
    obtain ⟨x, y, hx, hy, hxy⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp hd).1
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hx, ha⟩, Nat.mem_divisors.mpr ⟨hy, hb⟩⟩, hxy⟩
  · intro hd
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp hx).1
      (Nat.mem_divisors.mp hy).1, mul_ne_zero ha hb⟩

/-- Complete a family of distinct moduli by assigning an arbitrary residue
to unused divisors. This can only decrease the number of missed points. -/
theorem missed_int_ge {N k : ℕ} {ι : Type} [Fintype ι]
    (n : ι → ℕ) (a : ι → ℤ) (hgt : ∀ i, 1 < n i) (hinj : Function.Injective n)
    (hN : N ≠ 0) (hL : Finset.univ.lcm n ∣ N)
    (hmiss : ∀ r, k ≤ (missed N (N.divisors.erase 1) r).card) :
    k ≤ ((Finset.range N).filter fun x : ℕ => ∀ i, ¬ (n i : ℤ) ∣ ((x : ℤ) - a i)).card := by
  classical
  let b : ι → ℕ := fun i => (a i % (n i : ℤ)).toNat
  let r := Function.extend n b (fun _ => 0)
  refine (hmiss r).trans (Finset.card_le_card ?_)
  intro x hx
  obtain ⟨hxn, hm⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hxn, ?_⟩
  intro i hi
  have hd : n i ∣ N := dvd_trans (Finset.dvd_lcm (Finset.mem_univ i)) hL
  apply hm (n i) (Finset.mem_erase.mpr ⟨(hgt i).ne', Nat.mem_divisors.mpr ⟨hd, hN⟩⟩)
  have heq : a i % (n i : ℤ) = (x : ℤ) % (n i : ℤ) := Int.modEq_iff_dvd.mpr hi
  have hr : r (n i) = b i := hinj.extend_apply _ _ _
  rw [hr]
  simp only [b, heq, ← Int.natCast_mod, Int.toNat_natCast, Nat.mod_mod]

end TowerGrid
