module

public import Erdos7.SieveLayer
public import Erdos7.SieveTransfer

@[expose] public section

/-! Compression invariant on the actual residues retained modulo a prefix N.
The test may use m independent copies of *every* divisor, including one.
This makes the invariant stable under adjoining a new coprime coordinate. -/

namespace OddSieve
open Finset

variable {N q v : ℕ} {X : Finset ℕ} {Y : ℕ → Finset ℕ} {ι : Type}

def crt (co : N.Coprime q) (x y : ℕ) := (Nat.chineseRemainder co x y).val

def extend (co : N.Coprime q) (X : Finset ℕ) (Y : ℕ → Finset ℕ) :=
  (X.sigma Y).image fun z => crt co z.1 z.2

theorem extend_subset (co : N.Coprime q) (hn : N ≠ 0) (hq : q ≠ 0) (X : Finset ℕ)
    (Y : ℕ → Finset ℕ) : extend co X Y ⊆ range (N*q) := by
  intro z hz
  obtain ⟨a, _, rfl⟩ := mem_image.mp hz
  exact mem_range.mpr (Nat.chineseRemainder_lt_mul co _ _ hn hq)

theorem sum_extend (co : N.Coprime q) (hx : X ⊆ range N) (hy : ∀ x, Y x ⊆ range q)
    (F : ℕ → ℕ) : ∑ z ∈ extend co X Y, F z = ∑ x ∈ X, ∑ y ∈ Y x, F (crt co x y) := by
  unfold extend
  rw [sum_image, sum_sigma]
  rintro ⟨x, y⟩ ha ⟨u, w⟩ hb h
  obtain ⟨h1, h2⟩ := mem_sigma.mp ha
  obtain ⟨h3, h4⟩ := mem_sigma.mp hb
  have hp := (Nat.chineseRemainder co x y).prop
  have hr := (Nat.chineseRemainder co u w).prop
  change crt co x y = crt co u w at h
  change crt co x y ≡ x [MOD N] ∧ crt co x y ≡ y [MOD q] at hp
  rw [h] at hp
  have ex := (hp.1.symm.trans hr.1).eq_of_lt_of_lt (mem_range.mp (hx h1)) (mem_range.mp (hx h3))
  have ey := (hp.2.symm.trans hr.2).eq_of_lt_of_lt (mem_range.mp (hy x h2)) (mem_range.mp (hy u h4))
  subst u w
  rfl

def matching (N : ℕ) (S : Finset ι) (r : ι → ℕ → ℕ) (x : ℕ) :=
  (S ×ˢ N.divisors).filter fun a => x % a.2 = r a.1 a.2 % a.2

abbrev Histogram := ℕ → ℕ → ℕ

def Dominates (N : ℕ) (X : Finset ℕ) (H : Histogram) : Prop :=
  ∀ {ι : Type} (S : Finset ι) (r : ι → ℕ → ℕ) (t : ℕ),
    excess X (fun x => (matching N S r x).card) t ≤ H S.card t

theorem dominates_one : Dominates 1 {0} (fun m t => m - t) := by
  intro ι S r t
  rw [excess, sum_singleton]
  apply Nat.sub_le_sub_right
  refine (card_le_card (filter_subset _ _)).trans ?_
  rw [card_product, Nat.divisors_one, card_singleton, mul_one]

def active (q z : ℕ) := q.divisors.filter fun d => z < q / d
def push (H : Histogram) (q v : ℕ) : Histogram := fun m t =>
  ∑ z ∈ range v, H (m * (active q z).card) t

def slice (r : ι → ℕ → ℕ) (i : ι × ℕ) (a : ℕ) := r i.1 (a * i.2)

def band (q d b : ℕ) := (range q).filter fun y => y % d = b % d

theorem band_le {d : ℕ} (hd : d ∣ q) (b : ℕ) : (band q d b).card ≤ q / d :=
  card_filter_mod_le _ _ _ hd

def bandOf (q : ℕ) (r : ι → ℕ → ℕ) (i : (ι × ℕ) × ℕ) :=
  band q i.1.2 (slice r i.1 i.2)

theorem matching_crt (co : N.Coprime q) (hn : N ≠ 0) (hq : q ≠ 0)
    (S : Finset ι) (r : ι → ℕ → ℕ) (x y : ℕ) (hy : y ∈ range q) :
    (matching (N*q) S r (crt co x y)).card ≤
      ((matching N (S ×ˢ q.divisors) (slice r) x).filter fun i => y ∈ bandOf q r i).card := by
  apply card_le_card_of_surjOn (fun i : (ι × ℕ) × ℕ => (i.1.1, i.2 * i.1.2))
  rintro ⟨i, d⟩ hi
  obtain ⟨hd, hh⟩ := mem_filter.mp hi
  obtain ⟨hiS, hd⟩ := mem_product.mp hd
  obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp hd).1
  change a * b = d at hab
  subst d
  have he : crt co x y ≡ r i (a*b) [MOD a*b] := hh
  have hp := (Nat.chineseRemainder co x y).prop
  have hx' := (hp.1.of_dvd ha).symm.trans (he.of_dvd (dvd_mul_right a b))
  have hy' := (hp.2.of_dvd hb).symm.trans (he.of_dvd (dvd_mul_left b a))
  exact ⟨((i,b),a), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_product.mpr ⟨hiS, Nat.mem_divisors.mpr ⟨hb,hq⟩⟩, Nat.mem_divisors.mpr ⟨ha,hn⟩⟩,
    hx'⟩, mem_filter.mpr ⟨hy, hy'⟩⟩, rfl⟩

theorem compress_row (co : N.Coprime q) (hn : N ≠ 0) (hq : q ≠ 0)
    (S : Finset ι) (r : ι → ℕ → ℕ) (x t : ℕ) (Z : Finset ℕ) (hz : Z ⊆ range q) :
    (∑ y ∈ Z, ((matching (N*q) S r (crt co x y)).card - t)) ≤
      ∑ z ∈ range Z.card, ((matching N (S ×ˢ active q z) (slice r) x).card - t) := by
  let A := matching N (S ×ˢ q.divisors) (slice r) x
  let cap := fun i : (ι × ℕ) × ℕ => q / i.1.2
  have h : ∀ i ∈ A, (Z ∩ bandOf q r i).card ≤ cap i := by
    intro i hi
    have hd := (mem_product.mp (mem_product.mp (mem_filter.mp hi).1).1).2
    exact (card_le_card inter_subset_right).trans (band_le (Nat.mem_divisors.mp hd).1 _)
  have he (z : ℕ) : A.filter (fun i => z < cap i) = matching N (S ×ˢ active q z) (slice r) x := by
    ext i
    simp only [A, cap, matching, active, mem_filter, mem_product]
    tauto
  have hb := fibre_compression Z A (bandOf q r) cap t h
  simp_rw [excess, he] at hb
  exact le_trans (sum_le_sum fun y hy => Nat.sub_le_sub_right
    (matching_crt co hn hq S r x y (hz hy)) t) hb

theorem Dominates.extend {H : Histogram} (dom : Dominates N X H) (co : N.Coprime q)
    (hn : N ≠ 0) (hq : q ≠ 0) (hx : X ⊆ range N) (hy : ∀ x, Y x ⊆ range q)
    (hv : ∀ x, (Y x).card = v) : Dominates (N*q) (OddSieve.extend co X Y) (push H q v) := by
  intro ι S r t
  unfold excess push
  rw [sum_extend co hx hy]
  have hb (x : ℕ) := compress_row co hn hq S r x t (Y x) (hy x)
  simp_rw [hv] at hb
  refine le_trans (sum_le_sum fun x _ => hb x) ?_
  rw [sum_comm]
  refine sum_le_sum fun z _ => ?_
  simpa only [card_product, excess] using dom (S ×ˢ active q z) (slice r) t

end OddSieve
