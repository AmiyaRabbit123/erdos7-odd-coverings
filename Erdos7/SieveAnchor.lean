module

public import Erdos7.SieveCompression

/-! The subset formulation of the two-branch charge. `free` is m-1, not m.
Slot zero is the class with no quinary or tail condition. -/

@[expose] public section
namespace OddSieve
open Finset

variable {α ι κ δ : Type}

structure Shape (ι : Type) where
  l : ℕ
  r : ℕ
  left : ι → ℕ
  right : ι → ℕ
  free : ℕ

structure Layer (α ι : Type) where
  L : Finset α
  R : Finset α
  hit : ι → ℕ → Finset α

variable [DecidableEq α]

def fitsSide (p : Shape ι) (Y : Layer α ι) (i : ι) (j : ℕ) (b : Bool) : Prop :=
  if b then (Y.L ∩ Y.hit i j).card ≤ p.left i ∧ (Y.R ∩ Y.hit i j).card = 0
  else (Y.L ∩ Y.hit i j).card = 0 ∧ (Y.R ∩ Y.hit i j).card ≤ p.right i

structure Fits (p : Shape ι) (Y : Layer α ι) (anchor : ι → Bool) : Prop where
  left : Y.L.card ≤ p.l
  right : Y.R.card ≤ p.r
  fixed : ∀ i, fitsSide p Y i 0 (anchor i)
  other : ∀ i j, j < p.free → ∃ b, fitsSide p Y i (j+1) b

def pick (side : Bool) (x y : ℕ) := if side then x else y

private theorem paired_hits {p : Shape ι} {Y : Layer α ι} {A B : Finset α}
    (ha : A ⊆ Y.L) (hb : B ⊆ Y.R) {i : ι} {j : ℕ} {b : Bool} (h : fitsSide p Y i j b) :
    (A ∩ Y.hit i j).card + (B ∩ Y.hit i j).card ≤
      pick b (min A.card (p.left i)) (min B.card (p.right i)) := by
  have h1 := card_le_card (inter_subset_inter_right (u := Y.hit i j) ha)
  have h2 := card_le_card (inter_subset_inter_right (u := Y.hit i j) hb)
  have h3 : (A ∩ Y.hit i j).card ≤ A.card := card_le_card inter_subset_left
  have h4 : (B ∩ Y.hit i j).card ≤ B.card := card_le_card inter_subset_left
  cases b <;> simp only [fitsSide, pick, Bool.false_eq_true, ite_false, ite_true] at h ⊢ <;> omega

variable [Fintype ι]

def load (p : Shape ι) (Y : Layer α ι) (z : α) : ℕ :=
  p.free + ∑ i : ι, ((if z ∈ Y.hit i 0 then 1 else 0) +
    ((range p.free).filter fun j => z ∈ Y.hit i (j+1)).card)

def loss (p : Shape ι) (Y : Layer α ι) (t : ℕ) :=
  excess Y.L (load p Y) t + excess Y.R (load p Y) t

theorem subset_load (p : Shape ι) (Y : Layer α ι) (A : Finset α) :
    ∑ z ∈ A, load p Y z = A.card * p.free + ∑ i : ι,
      ((A ∩ Y.hit i 0).card + ∑ j ∈ range p.free, (A ∩ Y.hit i (j+1)).card) := by
  unfold load
  rw [sum_add_distrib, show (∑ _z ∈ A, p.free) = A.card * p.free by simp, sum_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [sum_add_distrib, ← card_filter, hits_sum A _ (fun j => Y.hit i (j+1))]
  rw [show A.filter (fun z => z ∈ Y.hit i 0) = A ∩ Y.hit i 0 by ext; simp]

/-- `relax = true` drops even the slot-zero constraint. -/
def depthScore (p : Shape ι) (anchor : ι → Bool) (relax : Bool) (x y : ℕ) (i : ι) :=
  let a := min x (p.left i)
  let b := min y (p.right i)
  (if relax then max a b else pick (anchor i) a b) + p.free * max a b

def score (p : Shape ι) (anchor : ι → Bool) (relax : Bool) (t x y : ℕ) : ℕ :=
  ((x+y)*p.free + ∑ i, depthScore p anchor relax x y i) - (x+y)*t

def best (p : Shape ι) (anchor : ι → Bool) (relax : Bool) (t : ℕ) :=
  (range (p.l+1)).sup fun x => (range (p.r+1)).sup fun y => score p anchor relax t x y

omit [Fintype ι] in
private theorem paired_depth {p : Shape ι} {Y : Layer α ι} {a : ι → Bool}
    (h : Fits p Y a) {A B : Finset α} (ha : A ⊆ Y.L) (hb : B ⊆ Y.R) (i : ι) (relax : Bool) :
    ((A ∩ Y.hit i 0).card + ∑ j ∈ range p.free, (A ∩ Y.hit i (j+1)).card) +
    ((B ∩ Y.hit i 0).card + ∑ j ∈ range p.free, (B ∩ Y.hit i (j+1)).card) ≤
      depthScore p a relax A.card B.card i := by
  rw [add_add_add_comm, ← sum_add_distrib]
  unfold depthScore
  apply Nat.add_le_add
  · refine (paired_hits ha hb (h.fixed i)).trans ?_
    cases relax <;> cases a i <;> simp [pick]
  · let m := max (min A.card (p.left i)) (min B.card (p.right i))
    change _ ≤ p.free * m
    rw [show p.free * m = ∑ _j ∈ range p.free, m by simp]
    apply sum_le_sum
    intro j hj
    obtain ⟨b, hbj⟩ := h.other i j (mem_range.mp hj)
    refine (paired_hits ha hb hbj).trans ?_
    unfold pick m
    split <;> omega

theorem loss_le_best {p : Shape ι} {Y : Layer α ι} {a : ι → Bool}
    (h : Fits p Y a) (relax : Bool) (t : ℕ) : loss p Y t ≤ best p a relax t := by
  obtain ⟨A, ha, ea⟩ := excess_witness Y.L (load p Y) t
  obtain ⟨B, hb, eb⟩ := excess_witness Y.R (load p Y) t
  have hxy : loss p Y t + (A.card+B.card)*t ≤
      (A.card+B.card)*p.free + ∑ i, depthScore p a relax A.card B.card i := by
    unfold loss
    rw [add_mul, add_add_add_comm, ea, eb, subset_load, subset_load,
      add_add_add_comm, ← add_mul, ← sum_add_distrib]
    exact Nat.add_le_add_left (sum_le_sum fun i _ => paired_depth h ha hb i relax) _
  have hsc : loss p Y t ≤ score p a relax t A.card B.card := by
    unfold score
    omega
  have hx := mem_range.mpr (Nat.lt_succ_of_le ((card_le_card ha).trans h.left))
  have hy := mem_range.mpr (Nat.lt_succ_of_le ((card_le_card hb).trans h.right))
  exact hsc.trans ((le_sup (f := score p a relax t A.card) hy).trans
    (le_sup (f := fun x => (range (p.r+1)).sup (score p a relax t x)) hx))

variable [DecidableEq ι]

def stage (P : κ → Shape ι) (states : Finset κ) (freq : κ → ℕ) (t : ℕ) (drop : Bool) :=
  (univ : Finset (ι → Bool)).sup fun a => ∑ k ∈ states,
    freq k * best (P k) a (drop || decide (t ≤ (P k).free)) t

/-- The existential choice is inside the depth quantifier but outside the
state quantifier. No common choice is required between new prime powers. -/
theorem shared_anchor (P : κ → Shape ι) (states : Finset κ) (freq : κ → ℕ)
    (depths : Finset δ) (w : δ → ℕ) (Y : δ → κ → Layer α ι) (t : ℕ) (drop : Bool)
    (h : ∀ d ∈ depths, ∃ a, ∀ k ∈ states, Fits (P k) (Y d k) a) :
    (∑ d ∈ depths, w d * ∑ k ∈ states, freq k * loss (P k) (Y d k) t) ≤
      (∑ d ∈ depths, w d) * stage P states freq t drop := by
  rw [sum_mul]
  refine sum_le_sum fun d hd => Nat.mul_le_mul_left _ ?_
  obtain ⟨a, ha⟩ := h d hd
  unfold stage
  refine le_trans ?_ (le_sup (mem_univ a))
  exact sum_le_sum fun k hk => Nat.mul_le_mul_left _ (loss_le_best (ha k hk) _ _)

end OddSieve
