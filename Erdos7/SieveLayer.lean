module

public import Erdos7.SieveCompression
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Exact padding and the first-layer cap in the two-level comparison. -/

@[expose] public section
namespace OddSieve
open Finset

variable {α ι : Type} [DecidableEq α]

/-- Additional deleted positions need not be congruence classes. -/
theorem pad_deletions (X : Finset α) (S : Finset ι) (bad : ι → Finset α)
    (w : ι → ℕ) (h : ∀ i ∈ S, bad i ⊆ X) (hw : ∀ i ∈ S, (bad i).card ≤ w i)
    (room : ∑ i ∈ S, w i ≤ X.card) :
    ∃ Y ⊆ X, Y.card = X.card - ∑ i ∈ S, w i ∧ ∀ i ∈ S, Disjoint Y (bad i) := by
  have hu : S.biUnion bad ⊆ X := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    exact h i hi hxi
  obtain ⟨Z, hz, hzx, he⟩ := exists_subsuperset_card_eq hu
    (card_biUnion_le.trans (sum_le_sum hw)) room
  refine ⟨X \ Z, sdiff_subset, by rw [card_sdiff_of_subset hzx, he], ?_⟩
  intro i hi
  exact disjoint_left.mpr fun x hx hb =>
    (mem_sdiff.mp hx).2 (hz (mem_biUnion.mpr ⟨i, hi, hb⟩))

def rowLoss (S : Finset ι) (mask : ι → Finset α) (w : ι → ℕ) (x : α) :=
  ∑ i ∈ S, if x ∈ mask i then w i else 0

theorem sum_rowLoss (S : Finset ι) (mask : ι → Finset α) (w : ι → ℕ) (A : Finset α) :
    ∑ x ∈ A, rowLoss S mask w x = ∑ i ∈ S, (A ∩ mask i).card * w i := by
  unfold rowLoss
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, show A.filter (fun x => x ∈ mask i) = A ∩ mask i by ext; simp]
  simp

theorem row_area (S : Finset ι) (mask : ι → Finset α) (w : ι → ℕ) (A : Finset α)
    (width : ℕ) (room : ∑ i ∈ S, w i ≤ width) :
    (∑ x ∈ A, (width - rowLoss S mask w x)) +
      (∑ i ∈ S, (A ∩ mask i).card * w i) = A.card * width := by
  rw [← sum_rowLoss, ← sum_add_distrib]
  apply sum_const_nat
  intro x _
  apply Nat.sub_add_cancel
  refine le_trans (sum_le_sum ?_) room
  intro i _
  split <;> simp

/-- The actual padded masks may overlap arbitrarily. Width is after the
depth-one charge. The bound holds for every subset of at most `cap` rows. -/
theorem layer_cap (S : Finset ι) (mask : ι → Finset α) (w : ι → ℕ)
    (M A : Finset α) (L cap width : ℕ) (hA : A ⊆ M) (ha : A.card ≤ cap)
    (hm : ∀ i ∈ S, mask i ⊆ M) (hs : ∀ i ∈ S, (mask i).card = L)
    (room : ∑ i ∈ S, w i ≤ width) :
    ∑ x ∈ A, (width - rowLoss S mask w x) ≤
      min M.card cap * width - (min M.card cap + L - M.card) * ∑ i ∈ S, w i := by
  let k := min M.card cap
  obtain ⟨B, hab, hbm, hb⟩ := exists_subsuperset_card_eq hA
    (le_min (card_le_card hA) ha) (min_le_left _ _)
  have hl : (k + L - M.card) * (∑ i ∈ S, w i) ≤ ∑ i ∈ S, (B ∩ mask i).card * w i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have hu := card_le_card (union_subset hbm (hm i hi))
    have he := card_union_add_card_inter B (mask i)
    rw [hb, hs i hi] at he
    apply Nat.mul_le_mul_right
    unfold k
    omega
  refine (sum_le_sum_of_subset hab).trans ?_
  have hr := row_area S mask w B width room
  rw [hb] at hr
  unfold k at hl
  omega

theorem layer_total (S : Finset ι) (mask : ι → Finset α) (w : ι → ℕ)
    (M : Finset α) (L width : ℕ) (hm : ∀ i ∈ S, mask i ⊆ M)
    (hs : ∀ i ∈ S, (mask i).card = L) (room : ∑ i ∈ S, w i ≤ width) :
    (∑ x ∈ M, (width - rowLoss S mask w x)) + L * (∑ i ∈ S, w i) = M.card * width := by
  have h := row_area S mask w M width room
  rw [mul_sum]
  refine Eq.trans ?_ h
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [inter_eq_right.mpr (hm i hi), hs i hi]

end OddSieve
