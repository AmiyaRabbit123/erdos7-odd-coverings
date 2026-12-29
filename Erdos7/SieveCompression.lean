module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi

/-! Positive excess, selection of surviving children and reverse compression.
Indices of clauses are retained throughout; identical sets need not be deduplicated. -/

@[expose] public section
namespace OddSieve
open Finset

variable {α ι : Type}

def excess (X : Finset α) (F : α → ℕ) (t : ℕ) := ∑ x ∈ X, (F x - t)

theorem excess_witness (X : Finset α) (F : α → ℕ) (t : ℕ) :
    ∃ A ⊆ X, excess X F t + A.card * t = ∑ x ∈ A, F x := by
  let A := X.filter fun x => t < F x
  have he : excess X F t = ∑ x ∈ A, (F x - t) := by
    unfold excess A
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    split <;> omega
  refine ⟨A, filter_subset _ _, ?_⟩
  rw [he, show A.card * t = ∑ _x ∈ A, t by simp, ← sum_add_distrib]
  exact sum_congr rfl fun x hx => Nat.sub_add_cancel (mem_filter.mp hx).2.le

theorem subset_excess {A X : Finset α} (hA : A ⊆ X) (F : α → ℕ) (t : ℕ) :
    ∑ x ∈ A, F x ≤ excess X F t + A.card * t := by
  calc
    _ ≤ ∑ x ∈ A, ((F x - t) + t) := sum_le_sum fun x _ => by omega
    _ = excess A F t + A.card * t := by simp [excess, sum_add_distrib]
    _ ≤ _ := Nat.add_le_add_right (sum_le_sum_of_subset hA) _

theorem hits_sum [DecidableEq α] (A : Finset α) (S : Finset ι) (C : ι → Finset α) :
    (∑ x ∈ A, (S.filter fun i => x ∈ C i).card) = ∑ i ∈ S, (A ∩ C i).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← card_filter, show A.filter (fun x => x ∈ C i) = A ∩ C i by ext; simp]

/-- Keep a fixed number of children, even when some of them are hit. -/
theorem select_children [DecidableEq α] (X B : Finset α) (d : ℕ) (hd : d ≤ X.card) :
    ∃ Y ⊆ X, Y.card = X.card - d ∧ (Y ∩ B).card ≤ (X ∩ B).card - d := by
  have hBX : X ∩ B ⊆ X := inter_subset_left
  by_cases h : d ≤ (X ∩ B).card
  · obtain ⟨Z, hZ, hz⟩ := exists_subset_card_eq h
    refine ⟨X \ Z, sdiff_subset, by rw [card_sdiff_of_subset (hZ.trans hBX), hz], ?_⟩
    rw [show (X \ Z) ∩ B = (X ∩ B) \ Z by ext; simp; tauto,
      card_sdiff_of_subset hZ, hz]
  · obtain ⟨Z, hZ, hz, he⟩ := exists_subsuperset_card_eq hBX (le_of_not_ge h) hd
    refine ⟨X \ Z, sdiff_subset, by rw [card_sdiff_of_subset hz, he], ?_⟩
    have hn : (X \ Z) ∩ B = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hxZ, hxB⟩ := mem_inter.mp hx
      obtain ⟨hxX, hnot⟩ := mem_sdiff.mp hxZ
      exact hnot (hZ (mem_inter.mpr ⟨hxX, hxB⟩))
    simp [hn]

/-- Splitting the charge by the depth of the newly exposed prime. -/
theorem weighted_excess (S : Finset ι) (w F : ι → ℕ) (t : ℕ) :
    (∑ i ∈ S, w i * F i) - t * (∑ i ∈ S, w i) ≤ ∑ i ∈ S, w i * (F i - t) := by
  rw [Nat.sub_le_iff_le_add, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [Nat.mul_sub, mul_comm t]
  omega

/-- One fibre. No independence between the tested subsets is assumed. -/
theorem fibre_compression [DecidableEq α] (X : Finset α) (S : Finset ι)
    (C : ι → Finset α) (cap : ι → ℕ) (t : ℕ)
    (hc : ∀ i ∈ S, (X ∩ C i).card ≤ cap i) :
    excess X (fun x => (S.filter fun i => x ∈ C i).card) t ≤
      excess (range X.card) (fun z => (S.filter fun i => z < cap i).card) t := by
  obtain ⟨A, hA, hw⟩ := excess_witness X (fun x => (S.filter fun i => x ∈ C i).card) t
  have hsub : range A.card ⊆ range X.card := range_mono (card_le_card hA)
  have hb := subset_excess hsub (fun z => (S.filter fun i => z ∈ range (cap i)).card) t
  rw [hits_sum _ S (fun i => range (cap i)), card_range] at hb
  simp only [mem_range] at hb
  apply Nat.le_of_add_le_add_right (b := A.card * t)
  rw [hw, hits_sum]
  refine le_trans (sum_le_sum ?_) hb
  intro i hi
  rw [range_inter_range, card_range]
  exact le_min (card_le_card inter_subset_left)
    ((card_le_card (inter_subset_inter hA (Subset.rfl))).trans (hc i hi))

/-- A tier may choose its labels and conditions from the entire past. -/
structure Tier (ι : Type) where
  v : ℕ
  cap : ι → ℕ
  kids : List ℕ → Finset ℕ
  test : List ℕ → ι → Finset ℕ
  size : ∀ path, (kids path).card = v
  bound : ∀ path i, (kids path ∩ test path i).card ≤ cap i

def treeCost (t : ℕ) : List (Tier ι) → List ℕ → Finset ι → ℕ
  | [], _, S => S.card - t
  | q :: qs, path, S => ∑ x ∈ q.kids path,
      treeCost t qs (x :: path) (S.filter fun i => x ∈ q.test path i)

def boxCost (t : ℕ) : List (Tier ι) → Finset ι → ℕ
  | [], S => S.card - t
  | q :: qs, S => ∑ z ∈ range q.v,
      boxCost t qs (S.filter fun i => z < q.cap i)

private theorem commute_filter (S : Finset ι) (p q : ι → Prop)
    [DecidablePred p] [DecidablePred q] : (S.filter p).filter q = (S.filter q).filter p := by
  ext; simp [and_comm, and_left_comm]

/-- Slide the fibre to be compressed past an arbitrary already compressed suffix. -/
theorem compress_before_box (t : ℕ) (q : Tier ι) (path : List ℕ)
    (qs : List (Tier ι)) (S : Finset ι) :
    (∑ x ∈ q.kids path, boxCost t qs (S.filter fun i => x ∈ q.test path i)) ≤
      ∑ z ∈ range q.v, boxCost t qs (S.filter fun i => z < q.cap i) := by
  induction qs generalizing S with
  | nil =>
    have h := fibre_compression (q.kids path) S (q.test path) q.cap t
      (fun i _ => q.bound path i)
    rw [q.size] at h
    simpa only [boxCost, excess] using h
  | cons a rest ih =>
    simp only [boxCost]
    rw [sum_comm, sum_comm (s := range q.v)]
    refine sum_le_sum fun z _ => ?_
    simp_rw [commute_filter S _ (fun i => z < a.cap i)]
    exact ih _

theorem reverse_compression (t : ℕ) (qs : List (Tier ι)) (path : List ℕ) (S : Finset ι) :
    treeCost t qs path S ≤ boxCost t qs S := by
  induction qs generalizing path S with
  | nil => exact le_rfl
  | cons a qs ih =>
    simp only [treeCost, boxCost]
    exact (sum_le_sum fun x _ => ih (x :: path) _).trans (compress_before_box t a path qs S)

end OddSieve
