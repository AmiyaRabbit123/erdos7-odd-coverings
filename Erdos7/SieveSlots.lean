module

public import Erdos7.SievePointed

@[expose] public section

/-! From arbitrary indexed divisor tests to the slots of a compressed layer. -/

namespace OddSieve
open Finset

variable {h : ℕ} {ι : Type} {S : Finset ι} {i : ι}

private theorem enumerate_except (hi : i ∈ S) :
    ∃ slot : ℕ → ι, ∀ F : ι → ℕ,
      (∑ j ∈ S, F j) = F i + ∑ j ∈ range (S.card-1), F (slot j) := by
  classical
  let E := (equivFinOfCardEq (card_erase_of_mem hi)).symm
  let slot := fun j => if hj : j < S.card-1 then (E ⟨j,hj⟩).val else i
  refine ⟨slot, fun F => ?_⟩
  rw [← sum_erase_add _ _ hi, add_comm, ← sum_coe_sort, ← Fin.sum_univ_eq_sum_range]
  congr 1
  symm
  exact Fintype.sum_equiv E _ _ (fun j => by simp [slot,j.isLt])

theorem matching_ternary (h x : ℕ) (S : Finset ι) (f : ι → ℕ → ℕ) :
    (matching (3^h) S f x).card = S.card + ∑ s : Fin h, ∑ j ∈ S,
      if x % ternary s = f j (ternary s) % ternary s then 1 else 0 := by
  rw [matching, card_filter, sum_product_right,
    Nat.sum_divisors_prime_pow (show Nat.Prime 3 by decide), sum_range_succ', add_comm,
    ← Fin.sum_univ_eq_sum_range]
  simp only [pow_zero, Nat.mod_one, ite_true, sum_const, smul_eq_mul, mul_one, ternary]
  rfl

theorem Split.realize (B : Split h) (hi : i ∈ S) (f : ι → ℕ → ℕ) :
    ∃ res : Fin h → ℕ → ℕ, (∀ s, res s 0 = f i (ternary s)) ∧
      ∀ z ∈ B.l.cells ∪ B.r.cells, (matching (3^h) S f z.1).card =
        load (B.shape (S.card-1)) (B.layer res) z + 1 := by
  obtain ⟨slot, he⟩ := enumerate_except hi
  let res := fun (s : Fin h) (j : ℕ) => if j = 0 then f i (ternary s)
    else f (slot (j-1)) (ternary s)
  refine ⟨res, fun s => rfl, fun z hz => ?_⟩
  rw [matching_ternary, load, add_right_comm _ _ 1, show (B.shape (S.card-1)).free =
    S.card-1 from rfl, Nat.sub_add_cancel (card_pos.mpr ⟨i,hi⟩)]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [he, card_filter]
  simp [layer, cylinder, hz, res]

/-- Even above threshold the fixed slot has the same side in every layer. -/
def Split.price (B : Split h) : Anchored h := fun drop a m t =>
  gridBest (B.shape (m-1)) a drop t

def Branch.mass (B : Branch h) (F : ℕ → ℕ) := ∑ x ∈ B.rows, B.length x * F x

theorem Branch.mass_cells (B : Branch h) (F : ℕ → ℕ) :
    B.mass F = ∑ z ∈ B.cells, F z.1 := by
  simp [mass, cells, sum_sigma]

theorem Split.price_bound (B : Split h) (hi : i ∈ S) (f : ι → ℕ → ℕ) (t : ℕ) (d : Bool) :
    let F := fun x => (matching (3^h) S f x).card - (t+1)
    B.l.mass F + B.r.mass F ≤ B.price d (sides h B.c (f i)) S.card t := by
  intro F
  obtain ⟨res,hr,he⟩ := B.realize hi f
  have fits := B.fits (S.card-1) res
  simp_rw [hr] at fits
  have hb := loss_le_best fits d t
  rw [best_eq_grid] at hb
  refine le_trans ?_ hb
  rw [Branch.mass_cells, Branch.mass_cells]
  have hh (z : Cell) (hz : z ∈ B.l.cells ∪ B.r.cells) :
      F z.1 = load (B.shape (S.card-1)) (B.layer res) z - t := by
    unfold F
    rw [he z hz, Nat.add_sub_add_right]
  exact Nat.add_le_add (sum_le_sum fun z hz => (hh z (mem_union_left _ hz)).le)
    (sum_le_sum fun z hz => (hh z (mem_union_right _ hz)).le)

end OddSieve
