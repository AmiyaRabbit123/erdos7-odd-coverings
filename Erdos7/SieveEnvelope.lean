module

public import Erdos7.SieveTwo

@[expose] public section

/-! A linear majorant of the branch maximum. Spend the threshold in
depth order. Each remaining term is charged at the larger of the two
caps, while the paid terms are bounded by the size of the test set. -/

namespace OddSieve
open Finset

def spend (m t s : ℕ) := (t+1 - s*m) - (t+1 - (s+1)*m)

def slope (s : ℕ) : Histogram := fun m t =>
  let k := m-1+1
  k - spend k t s

def Profile.ceiling (P : Profile) (h s : ℕ) :=
  if s = 0 then P.l.cap (3^h) + P.r.cap (3^h)
  else max (P.l.cap (3^h / 3^s)) (P.r.cap (3^h / 3^s))

theorem spend_total (m t h : ℕ) :
    (∑ s ∈ range h, spend m t s) + (t+1 - h*m) = t+1 := by
  induction h with
  | zero => simp
  | succ h ih => rw [sum_range_succ,spend,Nat.succ_mul]; omega

private theorem spend_term (m t s b z c : ℕ) (hb : b ≤ z) (hc : b ≤ c) :
    b*m ≤ c * (m - spend m t s) + z * spend m t s := by
  have hs : spend m t s ≤ m := by rw [spend,Nat.succ_mul]; omega
  have he : b*m = b*(m-spend m t s)+b*spend m t s := by
    rw [← Nat.mul_add,Nat.sub_add_cancel hs]
  exact he.le.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hc) (Nat.mul_le_mul_right _ hb))

private theorem score_ceiling (P : Profile) (h m t x y : ℕ) (a : Fin h → Bool) (d : Bool)
    (hx : x ≤ (P.shape h m).l) (hy : y ≤ (P.shape h m).r) :
    score (P.shape h m) a d t x y ≤ ∑ s ∈ range (h+1), P.ceiling h s * slope s m t := by
  let k := m-1+1
  let F := fun s => P.ceiling h s * slope s m t + (x+y)*spend k t s
  have first : (x+y)*k ≤ F 0 := by
    apply spend_term _ _ _ _ _ _ le_rfl
    exact Nat.add_le_add hx hy
  have next (s : Fin h) : depthScore (P.shape h m) a d x y s ≤ F (s.val+1) := by
    let u := min x ((P.shape h m).left s)
    let v := min y ((P.shape h m).right s)
    have hz : max u v ≤ x+y := by unfold u v; omega
    have hc : max u v ≤ P.ceiling h (s.val+1) :=
      max_le_max (min_le_right _ _) (min_le_right _ _)
    refine le_trans ?_ (spend_term k t (s.val+1) (max u v) (x+y) _ hz hc)
    change (if d then max u v else pick (a s) u v) + (m-1) * max u v ≤ max u v * (m-1+1)
    rw [Nat.mul_succ,mul_comm (max u v) (m-1)]
    cases d <;> cases a s <;> simp [pick] <;> omega
  have he : (x+y)*k + (∑ s, depthScore (P.shape h m) a d x y s) ≤ ∑ s ∈ range (h+1), F s := by
    rw [sum_range_succ',add_comm (∑ _ ∈ _, _),← Fin.sum_univ_eq_sum_range]
    exact Nat.add_le_add first (sum_le_sum fun s _ => next s)
  unfold F at he
  rw [sum_add_distrib, ← mul_sum] at he
  have hs := spend_total k t (h+1)
  have hm := Nat.mul_le_mul_left (x+y) (show (∑ s ∈ range (h+1), spend k t s) ≤ t+1 by omega)
  have hau : (x+y)*k = (x+y)*(P.shape h m).free + (x+y) := Nat.mul_succ _ _
  rw [Nat.mul_succ] at hm
  unfold score
  omega

theorem Profile.price_ceiling (P : Profile) (h : ℕ) (d : Bool) (a : Fin h → Bool) (m t : ℕ) :
    P.price h d a m t ≤ ∑ s ∈ range (h+1), P.ceiling h s * slope s m t := by
  rw [Profile.price, ← best_eq_grid, best]
  exact Finset.sup_le fun x hx => Finset.sup_le fun y hy => score_ceiling _ _ _ _ _ _ _ _
    (Nat.le_of_lt_succ (mem_range.mp hx)) (Nat.le_of_lt_succ (mem_range.mp hy))

theorem bands_le (p e v u : ℕ) {f g : ℕ → ℕ} (h : ∀ i, f i ≤ g i) :
    foldBands p e v u f ≤ foldBands p e v u g := by
  induction e generalizing v u with
  | zero => exact Nat.mul_le_mul_left _ (h _)
  | succ e ih =>
    rw [foldBands,foldBands]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (h _)) (ih _ _)

theorem bands_sum (p e v u k : ℕ) (c : ℕ → ℕ) (f : ℕ → ℕ → ℕ) :
    foldBands p e v u (fun j => ∑ i ∈ range k, c i * f i j) =
      ∑ i ∈ range k, c i * foldBands p e v u (f i) := by
  induction e generalizing v u with
  | zero =>
    simp only [foldBands,mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  | succ e ih =>
    rw [foldBands,ih,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [foldBands,mul_add,mul_left_comm (c i)]

theorem bands_add (p e v u : ℕ) (f g : ℕ → ℕ) :
    foldBands p e v u (fun j => f j + g j) = foldBands p e v u f + foldBands p e v u g := by
  induction e generalizing v u with
  | zero => exact mul_add _ _ _
  | succ e ih => rw [foldBands,ih,mul_add,foldBands,foldBands,add_add_add_comm]

def columnSum (k : ℕ) (c : ℕ → ℕ) (F : ℕ → Histogram) : Histogram :=
  fun m t => ∑ s ∈ range k, c s * F s m t

def lowerSlope (e s : ℕ) : Histogram := fun m t => foldBands 5 e (5^e) 1 (fun j => slope s (m*j) t)

def Profile.majorant (P : Profile) (h e : ℕ) : Histogram :=
  columnSum (h+1) (P.ceiling h) slope + columnSum (h+1) (P.flat.ceiling h) (lowerSlope e)

theorem Profile.majorizes (P : Profile) (h e : ℕ) (d : Bool) (a : Fin h → Bool) (m t : ℕ) :
    P.rootPrice h e d a m t ≤ P.majorant h e m t := by
  refine Nat.add_le_add (P.price_ceiling h d a m t) ?_
  unfold columnSum lowerSlope
  rw [← bands_sum 5 e (5^e) 1 (h+1) (P.flat.ceiling h) (fun s j => slope s (m*j) t)]
  exact bands_le _ _ _ _ (fun j => P.flat.price_ceiling _ _ _ _ _)

end OddSieve
