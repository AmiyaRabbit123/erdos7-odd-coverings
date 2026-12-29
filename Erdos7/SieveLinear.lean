module

public import Erdos7.SieveEnvelope

@[expose] public section

/-! Collect the losses of the entire tail before evaluating any triple.
All coefficients depend only on the axes, not on the residue assignment. -/

namespace OddSieve
open Finset

def Axis.v (a : Axis) := a.p^a.e - (a.t+1)*geom a.p a.e
def Axis.shift (a : Axis) (D : Histogram) := fastPush D a.p a.e a.v

def volume : List Axis → ℕ
  | [] => 1
  | a::l => a.v * volume l

def tailLoss : List Axis → Histogram → ℕ
  | [], _ => 0
  | a::l, D => geom a.p a.e * D 1 a.t * volume l + tailLoss l (a.shift D)

def tailOK : List Axis → ℕ → ℕ → Bool
  | [], N, target => N == target
  | a::l, N, target => decide a.p.Prime && decide (N.Coprime (a.p^a.e)) &&
      decide ((a.t+1)*geom a.p a.e ≤ a.p^a.e) && tailOK l (N*a.p^a.e) target

variable {h N G target : ℕ} {r : ℕ → ℕ} {H : Anchored h} {D : Histogram} {axes : List Axis}

theorem Retained.linear (hr : Retained r N G H) (hok : tailOK axes N target = true)
    (hb : ∀ a m t, H true a m t ≤ D m t) :
    G * volume axes ≤ (TowerGrid.missed target (divis target) r).card + tailLoss axes D := by
  induction axes generalizing N G H D with
  | nil =>
    simp only [tailOK,beq_iff_eq] at hok
    subst target
    simpa only [volume,tailLoss,mul_one,add_zero] using hr.missed
  | cons a l ih =>
    simp only [tailOK,Bool.and_eq_true,decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hp,hc⟩,ht⟩,hl⟩ := hok
    have step := hr.step hc (pow_ne_zero _ hp.ne_zero) (t := a.t) (by rw [budget_pow hp]; exact ht) true
    have hv : keep (a.p^a.e) a.t = a.v := by rw [keep,budget_pow hp]; rfl
    simp_rw [push_pow hp (show keep (a.p^a.e) a.t ≤ a.p^a.e from Nat.sub_le _ _),hv,
      budget_pow hp] at step
    have sub := ih (D := a.shift D) step hl (fun u m t => bands_le _ _ _ _ fun j => hb u (m*j) t)
    have hpeak : peak H a.t true ≤ D 1 a.t := Finset.sup_le (fun u _ => hb u 1 a.t)
    have hcost := Nat.mul_le_mul_left (geom a.p a.e) hpeak
    have add : G*a.v ≤ (G*a.v - geom a.p a.e * peak H a.t true) + geom a.p a.e * D 1 a.t := by
      omega
    have hm := Nat.mul_le_mul_right (volume l) add
    rw [add_mul] at hm
    rw [volume, ← mul_assoc, tailLoss]
    omega

theorem tailLoss_add (axes : List Axis) (D E : Histogram) :
    tailLoss axes (D+E) = tailLoss axes D + tailLoss axes E := by
  induction axes generalizing D E with
  | nil => rfl
  | cons a l ih =>
    have he : a.shift (D+E) = a.shift D + a.shift E := by
      funext m t
      exact bands_add _ _ _ _ (fun j => D (m*j) t) (fun j => E (m*j) t)
    rw [tailLoss,he,ih,tailLoss,tailLoss]
    simp only [Pi.add_apply, mul_add, add_mul]
    exact add_add_add_comm _ _ _ _

theorem tailLoss_sum (axes : List Axis) (k : ℕ) (c : ℕ → ℕ) (F : ℕ → Histogram) :
    tailLoss axes (columnSum k c F) = ∑ s ∈ range k, c s * tailLoss axes (F s) := by
  induction axes generalizing F with
  | nil => simp [tailLoss]
  | cons a l ih =>
    have he : a.shift (columnSum k c F) = columnSum k c (fun s => a.shift (F s)) := by
      funext m t
      exact bands_sum _ _ _ _ k c (fun s j => F s (m*j) t)
    rw [tailLoss,he,ih,columnSum,mul_sum,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [tailLoss,mul_add,mul_left_comm (geom a.p a.e),mul_assoc]

def dot : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℕ
  | 0, _, _ => 0
  | k+1, c, f => dot k c f + c k * f k

theorem dot_eq (k : ℕ) (c f : ℕ → ℕ) : dot k c f = ∑ s ∈ range k, c s * f s := by
  induction k with
  | zero => simp [dot]
  | succ k ih => rw [dot,ih,sum_range_succ]

def linearCost (axes : List Axis) (h e : ℕ) (P : Profile) :=
  dot (h+1) (P.ceiling h) (fun s => tailLoss axes (slope s)) +
    dot (h+1) (P.flat.ceiling h) (fun s => tailLoss axes (lowerSlope e s))

theorem linearCost_eq (axes : List Axis) (h e : ℕ) (P : Profile) :
    linearCost axes h e P = tailLoss axes (P.majorant h e) := by
  rw [linearCost,dot_eq,dot_eq,Profile.majorant,tailLoss_add,tailLoss_sum,tailLoss_sum]

def linearTrial (n e : ℕ) (axes : List Axis) (N : ℕ) (T : Triple) :=
  decide (N < 5000000 * (initialLive n e T * volume axes - linearCost axes (n+2) e (layoutOf n e T)))

def linearCheck (n e : ℕ) (axes : List Axis) (N : ℕ) :=
  tailOK axes (3^(n+2) * 5^(e+1)) N && (triples n e).all (linearTrial n e axes N)

theorem linearTrial_sound {n e : ℕ} {T : Triple}
    (hr : Retained r (3^(n+2)*5^(e+1)) (initialLive n e T) (template n e T))
    (hok : tailOK axes (3^(n+2)*5^(e+1)) N = true) (ht : linearTrial n e axes N T = true) :
    N < 5000000 * (TowerGrid.missed N (divis N) r).card := by
  have hb := hr.linear hok ((layoutOf n e T).majorizes (n+2) e true)
  rw [linearTrial,decide_eq_true_eq,linearCost_eq] at ht
  exact ht.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add.mpr hb))

theorem linearCheck_sound {n e : ℕ} (h : linearCheck n e axes N = true) (r : ℕ → ℕ) :
    N < 5000000 * (TowerGrid.missed N (divis N) r).card := by
  obtain ⟨T,hT,hr⟩ := initial_triple n e r
  obtain ⟨hok,ht⟩ := Bool.and_eq_true_iff.mp h
  exact linearTrial_sound hr hok (List.all_eq_true.mp ht T hT)

end OddSieve
