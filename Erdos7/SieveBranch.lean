module

public import Erdos7.SieveGrid
public import Erdos7.SieveLayer
public import Erdos7.PrimePowerGrid

@[expose] public section

/-! A branch of one compressed quinary layer. The width already excludes
the common depth-one payment. For later layers the mark set is empty. -/

namespace OddSieve
open Finset

abbrev Cell := (_ : ℕ) × ℕ

structure Branch (h : ℕ) where
  rows : Finset ℕ
  inside : rows ⊆ range (3^h)
  width : ℕ
  L : ℕ
  marks : Finset ℕ
  mask : ℕ → Finset ℕ
  w : ℕ → ℕ
  sub : ∀ i ∈ marks, mask i ⊆ rows
  size : ∀ i ∈ marks, (mask i).card = L
  room : ∑ i ∈ marks, w i ≤ width

variable {h : ℕ}

def Branch.length (B : Branch h) (x : ℕ) := B.width - rowLoss B.marks B.mask B.w x
def Branch.cells (B : Branch h) : Finset Cell := B.rows.sigma fun x => range (B.length x)

def Branch.cap (B : Branch h) (k : ℕ) :=
  let a := min B.rows.card k
  a * B.width - (a + B.L - B.rows.card) * ∑ i ∈ B.marks, B.w i

theorem Branch.area (B : Branch h) :
    B.cells.card = B.rows.card * B.width - B.L * (∑ i ∈ B.marks, B.w i) := by
  simp only [cells, card_sigma, card_range, length]
  have ht := layer_total _ _ _ _ _ _ B.sub B.size B.room
  omega

theorem Branch.all_cap (B : Branch h) : B.cells.card = B.cap (3^h) := by
  have hn := card_le_card B.inside
  rw [card_range] at hn
  simp [cap, min_eq_left hn, area]

def cylinder (X : Finset Cell) (d r : ℕ) := X.filter fun z => z.1 % d = r % d

theorem Branch.cylinder_cap (B : Branch h) (X : Finset Cell) (d r : ℕ) (hd : d ∣ 3^h) :
    (B.cells ∩ cylinder X d r).card ≤ B.cap (3^h / d) := by
  let A := B.rows.filter fun x => x % d = r % d
  have ha : A.card ≤ 3^h / d :=
    (card_le_card (filter_subset_filter _ B.inside)).trans (card_filter_mod_le _ _ _ hd)
  have hs : B.cells ∩ cylinder X d r ⊆ A.sigma (fun x => range (B.length x)) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := mem_inter.mp hz
    obtain ⟨hr, hw⟩ := mem_sigma.mp hz1
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨hr, (mem_filter.mp hz2).2⟩, hw⟩
  refine (card_le_card hs).trans ?_
  simp only [card_sigma, card_range]
  exact layer_cap _ _ _ _ _ _ _ _ (filter_subset _ _) ha B.sub B.size B.room

theorem Branch.miss (B : Branch h) (X : Finset Cell) (d r : ℕ) (hd : 3 ∣ d)
    (hn : ∀ x ∈ B.rows, x % 3 ≠ r % 3) : (B.cells ∩ cylinder X d r).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨ha, hb⟩ := mem_inter.mp hz
  exact hn _ (mem_sigma.mp ha).1 (Nat.ModEq.of_dvd hd (show z.1 ≡ r [MOD d] from
    (mem_filter.mp hb).2))

structure Split (h : ℕ) where
  l : Branch h
  r : Branch h
  c : ℕ
  left : ∀ x ∈ l.rows, x % 3 = c
  right : ∀ x ∈ r.rows, x % 3 ≠ c

def ternary (s : Fin h) : ℕ := 3 ^ (s.val + 1)

def Split.shape (B : Split h) (free : ℕ) : Shape (Fin h) where
  l := B.l.cap (3^h)
  r := B.r.cap (3^h)
  left s := B.l.cap (3^h / ternary s)
  right s := B.r.cap (3^h / ternary s)
  free := free

def Split.layer (B : Split h) (res : Fin h → ℕ → ℕ) : Layer Cell (Fin h) where
  L := B.l.cells
  R := B.r.cells
  hit s j := cylinder (B.l.cells ∪ B.r.cells) (ternary s) (res s j)

theorem Split.side (B : Split h) (free : ℕ) (res : Fin h → ℕ → ℕ) (s : Fin h) (j : ℕ) :
    fitsSide (B.shape free) (B.layer res) s j (decide (res s j % 3 = B.c)) := by
  have hd : ternary s ∣ 3^h := Nat.pow_dvd_pow 3 s.isLt
  have ht : 3 ∣ ternary s := dvd_pow_self _ (Nat.succ_ne_zero s.val)
  by_cases he : res s j % 3 = B.c
  · simp only [he, decide_true, fitsSide, ↓reduceIte]
    exact ⟨B.l.cylinder_cap _ _ _ hd, B.r.miss _ _ _ ht (fun x hx => he.symm ▸ B.right x hx)⟩
  · simp only [he, decide_false, fitsSide, Bool.false_eq_true, ↓reduceIte]
    exact ⟨B.l.miss _ _ _ ht (fun x hx heq => he (heq.symm.trans (B.left x hx))),
      B.r.cylinder_cap _ _ _ hd⟩

theorem Split.fits (B : Split h) (free : ℕ) (res : Fin h → ℕ → ℕ) :
    Fits (B.shape free) (B.layer res) (fun s => decide (res s 0 % 3 = B.c)) := by
  exact ⟨B.l.all_cap.le, B.r.all_cap.le, fun s => B.side free res s 0,
    fun s j _ => ⟨_, B.side free res s (j+1)⟩⟩

/-- Slot zero is the residue of 3^s p^d. The other residues can vary
arbitrarily with the state, including both layer and tail indices. -/
theorem branch_grid {κ δ : Type} (B : κ → Split h) (states : Finset κ) (c : ℕ)
    (hc : ∀ k ∈ states, (B k).c = c) (free freq : κ → ℕ) (depths : Finset δ)
    (w : δ → ℕ) (anchor : δ → Fin h → ℕ) (res : δ → κ → Fin h → ℕ → ℕ)
    (hs : ∀ d ∈ depths, ∀ k ∈ states, ∀ s, res d k s 0 % 3 = anchor d s % 3)
    (t : ℕ) (drop : Bool) :
    let P := fun k => (B k).shape (free k)
    (∑ d ∈ depths, w d * ∑ k ∈ states, freq k * loss (P k) ((B k).layer (res d k)) t) ≤
      (∑ d ∈ depths, w d) * ((univ : Finset (Fin h → Bool)).sup fun a => ∑ k ∈ states,
        freq k * gridBest (P k) a (drop || decide (t ≤ free k)) t) := by
  intro P
  apply shared_grid P states freq depths w (fun d k => (B k).layer (res d k)) t drop
  intro d hd
  refine ⟨fun s => decide (anchor d s % 3 = c), fun k hk => ?_⟩
  have he : (fun s => decide (res d k s 0 % 3 = (B k).c)) =
      (fun s => decide (anchor d s % 3 = c)) := by
    funext s
    simp only [hs d hd k hk s, hc k hk]
  rw [← he]
  exact (B k).fits _ _

end OddSieve
