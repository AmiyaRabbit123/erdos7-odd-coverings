module

public import Erdos7.SieveSlots

@[expose] public section

/-! The quinary fibre has a variable top layer. Below 5^e each compressed
index is present in every row; group those equal contributions by depth. -/

namespace OddSieve
open Finset

variable {h e : ℕ} {ι : Type} {Y : ℕ → Finset ℕ}

def Branch.unitWidth (B : Branch h) : Branch h where
  rows := B.rows
  inside := B.inside
  width := 1
  L := 0
  marks := ∅
  mask := fun _ => ∅
  w := fun _ => 0
  sub := by simp
  size := by simp
  room := by simp

def Split.flat (B : Split h) : Split h := ⟨B.l.unitWidth,B.r.unitWidth,B.c,B.left,B.right⟩

def Split.rows (B : Split h) := B.l.rows ∪ B.r.rows

theorem Split.inside (B : Split h) : B.rows ⊆ range (3^h) := union_subset B.l.inside B.r.inside

theorem Split.disjoint (B : Split h) : Disjoint B.l.rows B.r.rows :=
  disjoint_left.mpr fun x hx hy => B.right x hy (B.left x hx)

def Split.rootPrice (B : Split h) (e : ℕ) : Anchored h := fun d a m t =>
  B.price d a m t + foldBands 5 e (5^e) 1 (fun j => B.flat.price d a (m*j) t)

theorem Split.flat_bound (B : Split h) {S : Finset ι} {i : ι} (hi : i ∈ S)
    (f : ι → ℕ → ℕ) (t : ℕ) (d : Bool) :
    (∑ x ∈ B.rows, ((matching (3^h) S f x).card - (t+1))) ≤
      B.flat.price d (sides h B.c (f i)) S.card t := by
  rw [rows, sum_union B.disjoint]
  simpa only [flat, Branch.mass, Branch.length, Branch.unitWidth, rowLoss, sum_empty,
    Nat.sub_zero, one_mul] using B.flat.price_bound hi f t d

theorem active_top {z : ℕ} (hz : 5^e ≤ z) (hlt : z < 5^(e+1)) :
    active (5^(e+1)) z = {1} := by
  have hc := active_pow (show Nat.Prime 5 by decide) hlt
  rw [active_empty hz,card_empty] at hc
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (one_active hlt))
    (by rw [hc,card_singleton])).symm

def rowTest (h q : ℕ) (S : Finset ι) (f : ι → ℕ → ℕ) (t x z : ℕ) :=
  (matching (3^h) (S ×ˢ active q z) (slice f) x).card - (t+1)

theorem Branch.top_sum (B : Branch h) (hy : ∀ x, Y x ⊆ range (5^(e+1)))
    (hlen : ∀ x ∈ B.rows, (Y x).card = 5^e + B.length x)
    (S : Finset ι) (f : ι → ℕ → ℕ) (t : ℕ) :
    let F := rowTest h (5^(e+1)) S f t
    (∑ x ∈ B.rows, ∑ z ∈ range (Y x).card, F x z) =
      B.mass (fun x => (matching (3^h) (S ×ˢ {1}) (slice f) x).card - (t+1)) +
        ∑ x ∈ B.rows, ∑ z ∈ range (5^e), F x z := by
  intro F
  rw [Branch.mass, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hq := card_le_card (hy x)
  rw [hlen x hx,card_range] at hq
  rw [hlen x hx, sum_range_add, add_comm]
  congr 1
  conv_rhs => rw [← card_range (B.length x)]
  refine sum_const_nat ?_
  intro z hz
  rw [mem_range] at hz
  unfold F rowTest
  rw [active_top (Nat.le_add_right _ _) (by omega)]

theorem Split.lower_sum (B : Split h) (e : ℕ) {S : Finset ι} {i : ι} (hi : i ∈ S)
    (f : ι → ℕ → ℕ) (t : ℕ) (d : Bool) :
    (∑ x ∈ B.rows, ∑ z ∈ range (5^e), rowTest h (5^(e+1)) S f t x z) ≤
      foldBands 5 e (5^e) 1 (fun j => B.flat.price d (sides h B.c (f i)) (S.card*j) t) := by
  have hp : Nat.Prime 5 := by decide
  rw [sum_comm, ← sum_bands hp le_rfl]
  refine sum_le_sum fun z hz => ?_
  have hlt : z < 5^(e+1) := (mem_range.mp hz).trans_le (Nat.pow_le_pow_right hp.pos (by omega))
  have hb := B.flat_bound (S := S ×ˢ active (5^(e+1)) z) (i := (i,1))
    (mem_product.mpr ⟨hi,one_active hlt⟩) (slice f) t d
  rw [sides_slice, card_product, active_pow hp hlt, add_comm (active (5^e) z).card 1] at hb
  exact hb

/-- Actual CRT roots satisfy the same anchored invariant as all later stages. -/
theorem Split.pointed (B : Split h) (co : (3^h).Coprime (5^(e+1)))
    (hy : ∀ x, Y x ⊆ range (5^(e+1)))
    (hl : ∀ x ∈ B.l.rows, (Y x).card = 5^e + B.l.length x)
    (hr : ∀ x ∈ B.r.rows, (Y x).card = 5^e + B.r.length x) :
    Pointed B.c (3^h * 5^(e+1)) (extend co B.rows Y) (B.rootPrice e) := by
  intro ι S i hi f t d
  unfold excess
  rw [sum_extend co B.inside hy]
  have hn : (3:ℕ)^h ≠ 0 := pow_ne_zero _ (by decide)
  have hq : (5:ℕ)^(e+1) ≠ 0 := pow_ne_zero _ (by decide)
  refine le_trans (sum_le_sum fun x _ => compress_row co hn hq S f x (t+1) (Y x) (hy x)) ?_
  have ht := B.price_bound (S := S ×ˢ {1}) (i := (i,1))
    (mem_product.mpr ⟨hi,mem_singleton_self _⟩) (slice f) t d
  rw [sides_slice, card_product, card_singleton, mul_one] at ht
  have hb := B.lower_sum e hi f t d
  rw [rows, sum_union B.disjoint] at hb ⊢
  change (∑ x ∈ B.l.rows, ∑ z ∈ range (Y x).card, rowTest h (5^(e+1)) S f t x z) +
    (∑ x ∈ B.r.rows, ∑ z ∈ range (Y x).card, rowTest h (5^(e+1)) S f t x z) ≤ _
  rw [B.l.top_sum hy hl, B.r.top_sum hy hr, add_add_add_comm]
  exact Nat.add_le_add ht hb

end OddSieve
