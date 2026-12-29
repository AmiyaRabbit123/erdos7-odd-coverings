module

public import Erdos7.SieveHeight

@[expose] public section

/-! Replace the retained set at any stage by exactly the certified number
of live points. The cap on its size applies simultaneously to every test. -/

namespace OddSieve
open Finset

def trimmed (H : Histogram) (G c : ℕ) : Histogram := fun m t =>
  H m (max t (m*c)) + G * (m*c - t)

theorem Certified.trim {N G : ℕ} {H : Histogram} (h : Certified N G H) (c : ℕ) :
    Certified N G (trimmed H G c) := by
  refine ⟨h.1, fun r => ?_⟩
  obtain ⟨X,hx,dom,hg⟩ := h.2 r
  obtain ⟨Y,hy,hcard⟩ := exists_subset_card_eq hg
  have hyx : Y ⊆ X := hy.trans inter_subset_left
  refine ⟨Y,hyx.trans hx,?_,?_⟩
  · intro ι S a t
    let F := fun x => (matching N S a x).card
    let u := S.card * c
    calc
      _ ≤ ∑ x ∈ Y, ((F x - max t u) + (u - t)) := by
        apply sum_le_sum
        intro x _
        change F x - t ≤ _
        omega
      _ = excess Y F (max t u) + G * (u - t) := by simp [excess,sum_add_distrib,hcard]
      _ ≤ _ := Nat.add_le_add_right ((sum_le_sum_of_subset hyx).trans (dom S a (max t u))) _
  · have hs : Y ⊆ live N Y r := fun x h => mem_inter.mpr ⟨h,(mem_inter.mp (hy h)).2⟩
    exact hcard.ge.trans (card_le_card hs)

def trimUpdate (s : State) (a : Axis × ℕ) : State :=
  let z := update s a.1
  { z with H := trimmed z.H z.G a.2 }

def trimRun (l : List (Axis × ℕ)) : State := l.foldl trimUpdate initial

theorem trim_sound (l : List (Axis × ℕ)) : (trimRun l).Sound := by
  suffices ∀ s : State, s.Sound → (l.foldl trimUpdate s).Sound from this initial (fun _ => start)
  induction l with
  | nil => exact fun _ hs => hs
  | cons a l ih => exact fun s hs => ih _ (fun h => ((hs.update a.1) h).trim a.2)

def trimCheck (l : List (Axis × ℕ)) (N G : ℕ) : Bool :=
  let s := trimRun l
  s.ok && s.N == N && s.G == G

theorem trimCheck_sound {l : List (Axis × ℕ)} {N G : ℕ} (hc : trimCheck l N G = true) :
    Certified N G (trimRun l).H := by
  simp only [trimCheck,Bool.and_eq_true,beq_iff_eq] at hc
  rw [← hc.2,← hc.1.2]
  exact trim_sound l hc.1.1

namespace Trim

def cut {b : ℕ} (i : Fin b) := [11,8,6,5,5,4,4].getD i.val 0
def firstFour : List (Axis × ℕ) :=
  [(⟨3,11,0⟩,1),(⟨5,8,0⟩,2),(⟨7,6,1⟩,2),(⟨11,5,3⟩,4)]
def six := firstFour ++ [(⟨13,5,3⟩,6),(⟨17,4,1⟩,0)]
def seven := firstFour ++ [(⟨13,5,4⟩,6),(⟨17,4,7⟩,8),(⟨19,4,5⟩,0)]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
theorem six_check : trimCheck six (period (basis 6) cut) 220007215349807899101247616379 = true := by
  decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 12000 in
theorem seven_check : trimCheck seven (period (basis 7) cut) 1063791054711368395638571668668454 = true := by
  decide +kernel

theorem six_uniform : UniformRank 6 190 := by
  have hp := basis_primes (by decide : 6 ≤ 13)
  have hi := basis_inj (by decide : 6 ≤ 13)
  intro e
  refine height_uniform hp hi cut (trimCheck_sound six_check).missed ?_ e
  rw [capacity_period hp hi]
  decide +kernel

theorem seven_uniform : UniformRank 7 5500 := by
  have hp := basis_primes (by decide : 7 ≤ 13)
  have hi := basis_inj (by decide : 7 ≤ 13)
  intro e
  refine height_uniform hp hi cut (trimCheck_sound seven_check).missed ?_ e
  rw [capacity_period hp hi]
  decide +kernel

end Trim

variable {α : Type} [Fintype α]

theorem odd_distinct_seven_fraction (n : α → ℕ) (a : α → ℤ)
    (hn : ∀ i, 1 < n i) (ho : ∀ i, Odd (n i)) (hi : Function.Injective n)
    (hk : (univ.lcm n).primeFactors.card ≤ 7) :
    (1 : ℚ) / 5500 < ((survivors (univ.lcm n) n a).card : ℚ) / univ.lcm n := by
  have hodd := odd_lcm ho
  have hg := Trim.seven_uniform.density (by decide) hodd hk n a hn hi (fun i => dvd_lcm (mem_univ i))
  have hpos : 0 < univ.lcm n := by rw [Nat.odd_iff] at hodd; omega
  rw [div_lt_div_iff₀ (by norm_num) (by exact_mod_cast hpos),one_mul,mul_comm]
  exact_mod_cast hg

theorem odd_covering_eight_primes (n : α → ℕ) (a : α → ℤ)
    (hn : ∀ i, 1 < n i) (ho : ∀ i, Odd (n i)) (hi : Function.Injective n)
    (hcov : ∀ z : ℤ, ∃ i, (n i : ℤ) ∣ z - a i) : 8 ≤ (univ.lcm n).primeFactors.card := by
  by_contra! hk
  have hg := Trim.seven_uniform.density (by decide) (odd_lcm ho)
    (by omega : (univ.lcm n).primeFactors.card ≤ 7) n a hn hi (fun i => dvd_lcm (mem_univ i))
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (survivors (univ.lcm n) n a).card by omega)
  obtain ⟨i,hit⟩ := hcov x
  exact (mem_filter.mp hx).2 i hit

theorem odd_covering_outside_six (n : α → ℕ) (a : α → ℤ)
    (hn : ∀ i, 1 < n i) (hi : Function.Injective n)
    (hcov : ∀ z : ℤ, ∃ i, (n i : ℤ) ∣ z - a i)
    (Q : ℕ) (ho : Odd Q) (hk : Q.primeFactors.card ≤ 6) :
    (1 : ℚ) / 190 < ∑ i ∈ univ.filter (fun i => ¬ n i ∣ Q), (1 : ℚ) / n i :=
  Trim.six_uniform.tail (by decide) ho hk n a hn hi hcov

end OddSieve
