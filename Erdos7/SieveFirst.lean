module

public import Erdos7.SievePending

@[expose] public section

/-! At threshold one the first ternary slot alone gives a discount.
The top and the lower layers cannot choose its side independently. -/

namespace OddSieve
open Finset

variable {h n e m : ℕ} {P : Profile}

private theorem price_witness (P : Profile) (h m : ℕ) (a : Fin h → Bool) :
    ∃ x y, x ≤ (P.shape h m).l ∧ y ≤ (P.shape h m).r ∧
      P.price h false a m 1 = score (P.shape h m) a false 1 x y := by
  rw [Profile.price, ← best_eq_grid, best]
  obtain ⟨x,hx,he⟩ := exists_mem_eq_sup (range ((P.shape h m).l+1)) ⟨0,by simp⟩
    (fun x => (range ((P.shape h m).r+1)).sup (score (P.shape h m) a false 1 x))
  obtain ⟨y,hy,he'⟩ := exists_mem_eq_sup (range ((P.shape h m).r+1)) ⟨0,by simp⟩
    (score (P.shape h m) a false 1 x)
  exact ⟨x,y,Nat.le_of_lt_succ (mem_range.mp hx),Nat.le_of_lt_succ (mem_range.mp hy),he.trans he'⟩

private theorem depth_le (P : Profile) (a : Fin h → Bool) (x y : ℕ) (s : Fin h) :
    depthScore (P.shape h m) a false x y s ≤ P.ceiling h (s.val+1) * (m-1+1) := by
  let u := min x ((P.shape h m).left s)
  let v := min y ((P.shape h m).right s)
  have hc : max u v ≤ P.ceiling h (s.val+1) :=
    max_le_max (min_le_right _ _) (min_le_right _ _)
  refine le_trans ?_ (Nat.mul_le_mul_right (m-1+1) hc)
  change pick (a s) u v + (m-1) * max u v ≤ max u v * (m-1+1)
  rw [Nat.mul_succ,mul_comm (max u v) (m-1)]
  cases a s <;> simp [pick] <;> omega

def Profile.leftCap (P : Profile) (h s : ℕ) := P.l.cap (3^h / 3^s)
def Profile.rightCap (P : Profile) (h s : ℕ) := P.r.cap (3^h / 3^s)

def Profile.topCredit (P : Profile) (h : ℕ) :=
  P.ceiling h 2 + P.ceiling h 3 - (P.leftCap h 2 + P.leftCap h 3)

def Profile.sideCredit (P : Profile) (h : ℕ) := P.ceiling h 1 - P.rightCap h 1

private theorem pair_bound {x y l r l' r' : ℕ} (h : r' ≤ l) (b c : Bool) :
    pick b (min x l) (min y r) + pick c (min x l') (min y r') ≤ l + l' + y := by
  cases b <;> cases c <;> simp only [pick,Bool.false_eq_true,ite_true,ite_false] <;> omega

private theorem unit_column (P : Profile) (k : ℕ) :
    (∑ s ∈ range (k+2), P.ceiling (k+1) s * slope s 1 1) =
      ∑ s : Fin k, P.ceiling (k+1) (s.val+2) := by
  have hs (s : ℕ) : slope (s+1+1) 1 1 = 1 := by simp [slope,spend]
  rw [sum_range_succ',sum_range_succ']
  simp only [hs,show slope 0 1 1 = 0 by rfl,show slope 1 1 1 = 0 by rfl,mul_zero,
    mul_one,add_zero,← Fin.sum_univ_eq_sum_range]

theorem Profile.top_credit (P : Profile) (a : Fin (n+3) → Bool) (ha : a 0 = true)
    (hc : P.rightCap (n+3) 3 ≤ P.leftCap (n+3) 2) :
    P.price (n+3) false a 1 1 + P.topCredit (n+3) ≤
      ∑ s ∈ range (n+3+1), P.ceiling (n+3) s * slope s 1 1 := by
  obtain ⟨x,y,_,_,he⟩ := price_witness P _ 1 a
  let D := depthScore (P.shape (n+3) 1) a false x y
  have h0 : D 0 ≤ x := by simp [D,depthScore,ha,pick,Profile.shape]
  have h12 : D (Fin.succ 0) + D (Fin.succ (Fin.succ 0)) ≤
      P.leftCap (n+3) 2 + P.leftCap (n+3) 3 + y := by
    simp only [D,depthScore,Profile.shape,Nat.sub_self,zero_mul,add_zero,Bool.false_eq_true,ite_false]
    exact pair_bound (r := P.rightCap (n+3) 2) hc _ _
  have hrest : (∑ s : Fin n, D s.succ.succ.succ) ≤
      ∑ s : Fin n, P.ceiling (n+3) (s.succ.succ.val+2) := by
    refine sum_le_sum fun s _ => ?_
    exact (depth_le (m := 1) P a x y s.succ.succ.succ).trans (Nat.mul_one _).le
  have hcap : P.leftCap (n+3) 2 + P.leftCap (n+3) 3 ≤
      P.ceiling (n+3) 2 + P.ceiling (n+3) 3 := Nat.add_le_add (le_max_left _ _) (le_max_left _ _)
  rw [he,unit_column P (n+2)]
  change ((x+y)*0 + ∑ i, D i) - (x+y)*1 + _ ≤ _
  rw [mul_zero,zero_add,mul_one,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
    Fin.sum_univ_succ,Fin.sum_univ_succ,topCredit]
  simp only [Fin.val_succ,Fin.val_zero,Nat.zero_add,show n+2+1 = n+3 by rfl,
    show (1:ℕ)+2 = 3 by rfl] at hrest ⊢
  omega

private theorem large_column (P : Profile) (h : ℕ) (hm : 2 ≤ m) :
    (∑ s ∈ range (h+1), P.ceiling h s * slope s m 1) =
      (∑ i : Fin h, P.ceiling h (i.val+1) * m) + P.ceiling h 0 * (m-2) := by
  have hs (s : ℕ) : slope (s+1) m 1 = m := by
    have h1 : 2 ≤ (s+1)*m := hm.trans (Nat.le_mul_of_pos_left m (Nat.succ_pos s))
    have h2 : 2 ≤ (s+1+1)*m := hm.trans (Nat.le_mul_of_pos_left m (Nat.succ_pos (s+1)))
    simp only [slope,spend,Nat.sub_add_cancel (show 1 ≤ m by omega)]
    omega
  have hz : slope 0 m 1 = m-2 := by
    simp only [slope,spend,Nat.sub_add_cancel (show 1 ≤ m by omega),zero_mul]; omega
  rw [sum_range_succ',← Fin.sum_univ_eq_sum_range]
  simp only [hs,hz]

theorem Profile.side_credit (P : Profile) (a : Fin (n+1) → Bool) (ha : a 0 = false)
    (hm : 2 ≤ m) :
    P.price (n+1) false a m 1 + P.sideCredit (n+1) ≤
      ∑ s ∈ range (n+1+1), P.ceiling (n+1) s * slope s m 1 := by
  obtain ⟨x,y,hx,hy,he⟩ := price_witness P _ m a
  let D := depthScore (P.shape (n+1) m) a false x y
  have h0 : D 0 + P.sideCredit (n+1) ≤ P.ceiling (n+1) 1 * m := by
    have hc : max (min x ((P.shape (n+1) m).left 0)) (min y ((P.shape (n+1) m).right 0)) ≤
        P.ceiling (n+1) 1 := max_le_max (min_le_right _ _) (min_le_right _ _)
    have hb := Nat.mul_le_mul_left (m-1) hc
    have hr : (P.shape (n+1) m).right 0 = P.rightCap (n+1) 1 := rfl
    have hle : P.rightCap (n+1) 1 ≤ P.ceiling (n+1) 1 := le_max_right _ _
    have heq : P.ceiling (n+1) 1 * m = (m-1) * P.ceiling (n+1) 1 + P.ceiling (n+1) 1 := by
      rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ m by omega),mul_comm]
    simp only [D,depthScore,ha,Bool.false_eq_true,ite_false,pick,sideCredit,
      show (P.shape (n+1) m).free = m-1 from rfl]
    omega
  have hrest : (∑ i : Fin n, D i.succ) ≤ ∑ i : Fin n, P.ceiling (n+1) (i.succ.val+1) * m := by
    refine sum_le_sum fun i _ => ?_
    have ht := depth_le (m := m) P a x y i.succ
    rw [Nat.sub_add_cancel (show 1 ≤ m by omega)] at ht
    exact ht
  have hxy : x+y ≤ P.ceiling (n+1) 0 := Nat.add_le_add hx hy
  have hb := Nat.mul_le_mul_right (m-2) hxy
  have heq : (x+y)*(m-1) = (x+y)*(m-2)+(x+y) := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,show m-2+1 = m-1 by omega]
  rw [he,large_column P (n+1) hm]
  change ((x+y)*(m-1) + ∑ i, D i) - (x+y)*1 + _ ≤ _
  rw [mul_one,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [Fin.val_zero,Nat.zero_add]
  omega

private theorem credit_bands (e v u c : ℕ) (f g : ℕ → ℕ) (hu : 1 ≤ u)
    (hb : ∀ j, 2 ≤ j → f j + c ≤ g j) :
    foldBands 5 e v u f + v*c ≤ foldBands 5 e v u g := by
  induction e generalizing v u with
  | zero => rw [foldBands,foldBands,← mul_add]; exact Nat.mul_le_mul_left _ (hb _ (by omega))
  | succ e ih =>
    have h1 := Nat.mul_le_mul_left (v-5^e) (hb (u+1) (by omega))
    have h2 := ih (min v (5^e)) (u+1) (by omega)
    have he : (v-5^e)*c + min v (5^e)*c = v*c := by rw [← add_mul]; congr 1; omega
    rw [mul_add] at h1
    rw [foldBands,foldBands]
    omega

def Profile.credit (P : Profile) (h e : ℕ) :=
  min (P.topCredit h) (5^e * P.flat.sideCredit h)

/-- The first anchor is shared, even when the lower layers have multiplicity
above threshold. Only after summing those layers do we maximize over anchors. -/
theorem Profile.peak_credit (P : Profile) (n e : ℕ)
    (hc : P.rightCap (n+3) 3 ≤ P.leftCap (n+3) 2) :
    peak (P.rootPrice (n+3) e) 1 false + P.credit (n+3) e ≤ P.majorant (n+3) e 1 1 := by
  obtain ⟨a,_,he⟩ := exists_mem_eq_sup (univ : Finset (Fin (n+3) → Bool)) univ_nonempty
    (fun a => P.rootPrice (n+3) e false a 1 1)
  rw [peak,he,rootPrice,majorant,Pi.add_apply,Pi.add_apply]
  unfold columnSum lowerSlope
  rw [← bands_sum 5 e (5^e) 1 (n+3+1) (P.flat.ceiling (n+3)) (fun s j => slope s (1*j) 1)]
  simp only [one_mul,credit]
  cases ha : a 0 with
  | true =>
    have ht := P.top_credit a ha hc
    have hl := bands_le 5 e (5^e) 1 (fun j => P.flat.price_ceiling (n+3) false a j 1)
    omega
  | false =>
    have ht := P.price_ceiling (n+3) false a 1 1
    have hl := credit_bands e (5^e) 1 (P.flat.sideCredit (n+3))
      (fun j => P.flat.price (n+3) false a j 1)
      (fun j => ∑ s ∈ range (n+3+1), P.flat.ceiling (n+3) s * slope s j 1) le_rfl
      (fun _ hj => P.flat.side_credit a ha hj)
    omega

variable {N G target : ℕ} {r : ℕ → ℕ} {H : Anchored h} {D : Histogram} {axes : List Axis}

theorem Retained.first {a : Axis} {c : ℕ} (hr : Retained r N G H)
    (hok : tailOK (a::axes) N target = true) (hb : ∀ u m t, H true u m t ≤ D m t)
    (hc : peak H a.t false + c ≤ D 1 a.t) :
    G * volume (a::axes) + geom a.p a.e * c * volume axes ≤
      (TowerGrid.missed target (divis target) r).card + tailLoss (a::axes) D := by
  simp only [tailOK,Bool.and_eq_true,decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hp,hco⟩,ht⟩,hl⟩ := hok
  have step := hr.step hco (pow_ne_zero _ hp.ne_zero) (t := a.t) (by rw [budget_pow hp]; exact ht) false
  have hv : keep (a.p^a.e) a.t = a.v := by rw [keep,budget_pow hp]; rfl
  simp_rw [push_pow hp (show keep (a.p^a.e) a.t ≤ a.p^a.e from Nat.sub_le _ _),hv,
    budget_pow hp] at step
  have sub := step.linear (D := a.shift D) hl (fun u m t => bands_le _ _ _ _ fun j => hb u (m*j) t)
  have hcost := Nat.mul_le_mul_left (geom a.p a.e) hc
  rw [mul_add] at hcost
  have add : G*a.v + geom a.p a.e*c ≤
      (G*a.v - geom a.p a.e * peak H a.t false) + geom a.p a.e * D 1 a.t := by omega
  have hm := Nat.mul_le_mul_right (volume axes) add
  rw [add_mul,add_mul] at hm
  rw [volume,← mul_assoc,tailLoss]
  omega

def firstTrial (n e : ℕ) (axes : List Axis) (N : ℕ) (T : Triple) : Bool :=
  match axes with
  | [] => false
  | a::l =>
    let P := layoutOf n e T
    let h := n+2
    let gain := geom a.p a.e * P.credit h e * volume l
    decide (0 < n) && a.t == 1 && decide (P.rightCap h 3 ≤ P.leftCap h 2) &&
      decide (N < 5000000 * (initialLive n e T * volume (a::l) + gain - linearCost (a::l) h e P))

theorem firstTrial_sound {T : Triple}
    (hr : Retained r (3^(n+2)*5^(e+1)) (initialLive n e T) (template n e T))
    (hok : tailOK axes (3^(n+2)*5^(e+1)) N = true) (ht : firstTrial n e axes N T = true) :
    N < 5000000 * (TowerGrid.missed N (divis N) r).card := by
  cases axes with
  | nil => simp [firstTrial] at ht
  | cons a l =>
    simp only [firstTrial,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,linearCost_eq] at ht
    obtain ⟨⟨⟨hn,ha⟩,hc⟩,hg⟩ := ht
    cases n with
    | zero => omega
    | succ n =>
      let P := layoutOf (n+1) e T
      have hh : peak (template (n+1) e T) a.t false + P.credit (n+3) e ≤ P.majorant (n+3) e 1 a.t := by
        rw [ha]
        exact P.peak_credit n e hc
      have hb := hr.first hok (P.majorizes (n+3) e true) hh
      exact hg.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add.mpr hb))

def firstCheck (N : ℕ) :=
  (pending N).all (firstTrial (shift3 N) (shift5 N) (earlyAxes N) N)

theorem firstCheck_sound (hn : N ∈ five) (ht : firstCheck N = true) : FullDensity N := by
  intro r
  obtain ⟨T,hf,hr⟩ := initial_split (shift3 N) (shift5 N) r
  have hok := List.all_eq_true.mp early_valid N hn
  rcases pass_or_pending (N := N) (earlyAxes N) hf with hp | hp
  · exact linearTrial_sound hr hok hp
  · exact firstTrial_sound hr hok (List.all_eq_true.mp ht T hp)

end OddSieve
