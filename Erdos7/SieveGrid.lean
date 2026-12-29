module

public import Erdos7.SieveAnchor
import Mathlib.Data.Nat.Find

/-! Exact reduction from all subset sizes to the finite grid of caps.
Away from a cap the objective is discretely convex. A first maximizer
cannot be strictly between two consecutive grid points. -/

@[expose] public section
namespace OddSieve
open Finset

variable {ι : Type} [Fintype ι]

def grid (n : ℕ) (c : ι → ℕ) : Finset ℕ :=
  insert 0 (insert n ((univ.image c).filter fun x => x ≤ n))

theorem grid_sub (n : ℕ) (c : ι → ℕ) : grid n c ⊆ range (n+1) := by
  intro x hx
  simp only [grid, mem_insert, mem_filter, mem_image] at hx
  rw [mem_range]
  omega

theorem grid_attains (n : ℕ) (c : ι → ℕ) (f : ℕ → ℕ)
    (mid : ∀ x, 0 < x → x < n → (∀ i, x ≠ c i) → f x + f x ≤ f (x-1) + f (x+1)) :
    ∃ x ∈ grid n c, ∀ y ≤ n, f y ≤ f x := by
  let M := (range (n+1)).sup f
  have hmax : ∀ y ≤ n, f y ≤ M := fun y hy => le_sup (mem_range.mpr (Nat.lt_succ_of_le hy))
  have hex : ∃ y, y ≤ n ∧ f y = M := by
    obtain ⟨y, hy, he⟩ := exists_mem_eq_sup (range (n+1)) ⟨0, by simp⟩ f
    exact ⟨y, Nat.le_of_lt_succ (mem_range.mp hy), he.symm⟩
  let x := Nat.find hex
  obtain ⟨hx, he⟩ : x ≤ n ∧ f x = M := Nat.find_spec hex
  refine ⟨x, ?_, fun y hy => (hmax y hy).trans he.ge⟩
  by_contra hout
  have hx0 : 0 < x := Nat.pos_of_ne_zero (by intro h; apply hout; simp [grid, h])
  have hxn : x < n := lt_of_le_of_ne hx (by intro h; apply hout; simp [grid, h])
  have hoff : ∀ i, x ≠ c i := by
    intro i hi
    apply hout
    exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr
      ⟨mem_image.mpr ⟨i, mem_univ _, hi.symm⟩, hx⟩))
  have hm := mid x hx0 hxn hoff
  have hl := hmax (x-1) (by omega)
  have hr := hmax (x+1) hxn
  exact Nat.find_min hex (m := x-1) (show x-1 < x by omega) ⟨by omega, by omega⟩

omit [Fintype ι] in
private theorem depth_mid (p : Shape ι) (a : ι → Bool) (r : Bool) (i : ι)
    {x y u v z w : ℕ}
    (hl : min x (p.left i) + min x (p.left i) = min u (p.left i) + min z (p.left i))
    (hr : min y (p.right i) + min y (p.right i) = min v (p.right i) + min w (p.right i)) :
    depthScore p a r x y i + depthScore p a r x y i ≤
      depthScore p a r u v i + depthScore p a r z w i := by
  unfold depthScore
  dsimp only
  rw [add_add_add_comm, add_add_add_comm (a := if r then max (min u (p.left i))
    (min v (p.right i)) else pick (a i) (min u (p.left i)) (min v (p.right i))),
    ← Nat.mul_add, ← Nat.mul_add]
  apply Nat.add_le_add
  · cases r <;> cases a i <;> simp only [pick, Bool.false_eq_true, ite_false, ite_true] <;> omega
  · apply Nat.mul_le_mul_left
    omega

private theorem score_mid (p : Shape ι) (a : ι → Bool) (r : Bool) (t : ℕ)
    {x y u v z w : ℕ} (hs : x+y+(x+y) = u+v+(z+w))
    (hl : ∀ i, min x (p.left i) + min x (p.left i) = min u (p.left i) + min z (p.left i))
    (hr : ∀ i, min y (p.right i) + min y (p.right i) = min v (p.right i) + min w (p.right i)) :
    score p a r t x y + score p a r t x y ≤ score p a r t u v + score p a r t z w := by
  have h := sum_le_sum (s := univ) fun i _ => depth_mid p a r i (hl i) (hr i)
  rw [sum_add_distrib, sum_add_distrib] at h
  have he := congrArg (fun n => n * p.free) hs
  have ht := congrArg (fun n => n * t) hs
  simp only [Nat.add_mul] at he ht
  unfold score
  simp only [Nat.add_mul]
  omega

def gridBest (p : Shape ι) (a : ι → Bool) (r : Bool) (t : ℕ) :=
  (grid p.l p.left).sup fun x => (grid p.r p.right).sup (score p a r t x)

theorem best_eq_grid (p : Shape ι) (a : ι → Bool) (r : Bool) (t : ℕ) :
    best p a r t = gridBest p a r t := by
  unfold best gridBest
  apply le_antisymm
  · refine Finset.sup_le fun x hx => Finset.sup_le fun y hy => ?_
    obtain ⟨u, hu, hu'⟩ := grid_attains p.l p.left (fun k => score p a r t k y) (by
      intro k hk _ hc
      apply score_mid p a r t (by omega) _ (fun _ => rfl)
      intro i
      have := hc i
      omega)
    obtain ⟨v, hv, hv'⟩ := grid_attains p.r p.right (score p a r t u) (by
      intro k hk _ hc
      apply score_mid p a r t (by omega) (fun _ => rfl)
      intro i
      have := hc i
      omega)
    have h1 := hu' x (Nat.le_of_lt_succ (mem_range.mp hx))
    have h2 := hv' y (Nat.le_of_lt_succ (mem_range.mp hy))
    exact (h1.trans h2).trans ((le_sup (f := score p a r t u) hv).trans
      (le_sup (f := fun k => (grid p.r p.right).sup (score p a r t k)) hu))
  · refine Finset.sup_le fun x hx => Finset.sup_le fun y hy => ?_
    exact (le_sup (f := score p a r t x) (grid_sub _ _ hy)).trans
      (le_sup (f := fun k => (range (p.r+1)).sup (score p a r t k)) (grid_sub _ _ hx))

theorem shared_grid {α κ δ : Type} [DecidableEq α] [DecidableEq ι]
    (P : κ → Shape ι) (states : Finset κ) (freq : κ → ℕ)
    (depths : Finset δ) (w : δ → ℕ) (Y : δ → κ → Layer α ι) (t : ℕ) (drop : Bool)
    (h : ∀ d ∈ depths, ∃ a, ∀ k ∈ states, Fits (P k) (Y d k) a) :
    (∑ d ∈ depths, w d * ∑ k ∈ states, freq k * loss (P k) (Y d k) t) ≤
      (∑ d ∈ depths, w d) * ((univ : Finset (ι → Bool)).sup fun a => ∑ k ∈ states,
        freq k * gridBest (P k) a (drop || decide (t ≤ (P k).free)) t) := by
  simpa only [stage, best_eq_grid] using shared_anchor P states freq depths w Y t drop h

end OddSieve
