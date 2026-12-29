module

public import Erdos7.SievePartition

@[expose] public section

/-! Deep mixed hits reduce only the live count. We keep all CRT roots
for reverse compression at the next prime. -/

namespace OddSieve
open Finset

variable {N q h e W : ℕ} {r : ℕ → ℕ} {M : Finset ℕ} {Y : ℕ → Finset ℕ}

def deep (N : ℕ) := ((divis N).erase 3).erase 9

def deepHits (N q : ℕ) (r : ℕ → ℕ) :=
  (deep N).biUnion fun a => (divis q).biUnion fun b => band (N*q) (a*b) (r (a*b))

theorem deep_cost (h3 : 3 ∈ divis N) (h9 : 9 ∈ divis N) :
    cost N (deep N) = budget N - N/3 - N/9 := by
  have hd : 9 ∈ (divis N).erase 3 := mem_erase.mpr ⟨by decide,h9⟩
  unfold cost deep budget
  rw [← sum_erase_add _ _ h3, ← sum_erase_add _ _ hd]
  omega

theorem deep_bound (N q : ℕ) (r : ℕ → ℕ) :
    (deepHits N q r).card ≤ cost N (deep N) * budget q := by
  unfold deepHits cost
  rw [sum_mul]
  refine card_biUnion_le.trans (sum_le_sum fun a ha => ?_)
  have ha' := (Nat.mem_divisors.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp ha).2).2).2).1
  rw [budget,mul_sum]
  refine card_biUnion_le.trans (sum_le_sum fun b hb => ?_)
  have hb' := (Nat.mem_divisors.mp (mem_erase.mp hb).2).1
  refine (band_le (Nat.mul_dvd_mul ha' hb') _).trans ?_
  rw [← Nat.div_div_eq_div_mul, mul_comm N q, Nat.mul_div_assoc _ ha',
    mul_comm q (N/a), Nat.mul_div_assoc _ hb']

theorem live_after_marks (co : N.Coprime q) (hn : N ≠ 0) (hq : q ≠ 0)
    (hx : M ⊆ range N) (hy : ∀ x, Y x ⊆ range q)
    (h1 : ∀ a ∈ divis N, Disjoint M (band N a (r a)))
    (h2 : ∀ x, ∀ b ∈ divis q, Disjoint (Y x) (band q b (r b)))
    (hp : ∀ x ∈ M, Protects q r x (Y x)) :
    (extend co M Y).card - cost N (deep N) * budget q ≤ (live (N*q) (extend co M Y) r).card := by
  refine le_trans (Nat.sub_le_sub_left (deep_bound N q r) _) ?_
  refine le_trans (le_card_sdiff _ _) (card_le_card ?_)
  intro z hz
  obtain ⟨hz,hd⟩ := mem_sdiff.mp hz
  refine mem_inter.mpr ⟨hz,mem_filter.mpr ⟨extend_subset co hn hq M Y hz,?_⟩⟩
  obtain ⟨⟨x,y⟩,hm,rfl⟩ := mem_image.mp hz
  obtain ⟨hxm,hym⟩ := mem_sigma.mp hm
  intro d hD hit
  obtain ⟨hne,hD⟩ := mem_erase.mp hD
  obtain ⟨a,b,ha,hb,hab⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp hD).1
  subst d
  have he : crt co x y ≡ r (a*b) [MOD a*b] := hit
  have hc := (Nat.chineseRemainder co x y).prop
  have hxa := (hc.1.of_dvd ha).symm.trans (he.of_dvd (dvd_mul_right a b))
  have hyb := (hc.2.of_dvd hb).symm.trans (he.of_dvd (dvd_mul_left b a))
  by_cases he1 : b = 1
  · subst b
    rw [mul_one] at hne hxa
    exact disjoint_left.mp (h1 a (mem_erase.mpr ⟨hne,Nat.mem_divisors.mpr ⟨ha,hn⟩⟩)) hxm
      (mem_filter.mpr ⟨hx hxm,hxa⟩)
  have hb' : b ∈ divis q := mem_erase.mpr ⟨he1,Nat.mem_divisors.mpr ⟨hb,hq⟩⟩
  by_cases he2 : a = 1
  · subst a
    rw [one_mul] at hyb
    exact disjoint_left.mp (h2 x b hb') hym (mem_filter.mpr ⟨hy x hym,hyb⟩)
  by_cases hsmall : a = 3 ∨ a = 9
  · exact disjoint_left.mp (hp x hxm a hsmall b hb' hxa) hym (mem_filter.mpr ⟨hy x hym,hyb⟩)
  have ha' : a ∈ deep N := mem_erase.mpr ⟨fun h => hsmall (.inr h),
    mem_erase.mpr ⟨fun h => hsmall (.inl h),mem_erase.mpr ⟨he2,Nat.mem_divisors.mpr ⟨ha,hn⟩⟩⟩⟩
  exact hd (mem_biUnion.mpr ⟨a,ha',mem_biUnion.mpr ⟨b,hb',
    mem_filter.mpr ⟨extend_subset co hn hq M Y hz,hit⟩⟩⟩)

theorem Split.root_count (B : Split h) (co : (3^h).Coprime q) (hy : ∀ x, Y x ⊆ range q)
    (hl : ∀ x ∈ B.l.rows, (Y x).card = W + B.l.length x)
    (hr : ∀ x ∈ B.r.rows, (Y x).card = W + B.r.length x) :
    (extend co B.rows Y).card = B.rows.card * W + B.l.cells.card + B.r.cells.card := by
  have he := sum_extend co B.inside hy (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one] at he
  rw [he, rows, sum_union B.disjoint, card_union_of_disjoint B.disjoint,
    sum_congr rfl hl,sum_congr rfl hr, sum_add_distrib,sum_add_distrib]
  simp only [Branch.cells, card_sigma,card_range, sum_const,smul_eq_mul,add_mul]
  omega

theorem Split.retained (B : Split h) (co : (3^h).Coprime (5^(e+1)))
    (hy : ∀ x, Y x ⊆ range (5^(e+1)))
    (hl : ∀ x ∈ B.l.rows, (Y x).card = 5^e + B.l.length x)
    (hr : ∀ x ∈ B.r.rows, (Y x).card = 5^e + B.r.length x)
    (h1 : ∀ a ∈ divis (3^h), Disjoint B.rows (band (3^h) a (r a)))
    (h2 : ∀ x, ∀ b ∈ divis (5^(e+1)), Disjoint (Y x) (band (5^(e+1)) b (r b)))
    (hp : ∀ x ∈ B.rows, Protects (5^(e+1)) r x (Y x)) :
    Retained r (3^h * 5^(e+1)) (B.rows.card * 5^e + B.l.cells.card + B.r.cells.card -
      cost (3^h) (deep (3^h)) * budget (5^(e+1))) (B.rootPrice e) := by
  have hn : (3:ℕ)^h ≠ 0 := pow_ne_zero _ (by decide)
  have hq : (5:ℕ)^(e+1) ≠ 0 := pow_ne_zero _ (by decide)
  refine ⟨mul_ne_zero hn hq,B.c,extend co B.rows Y,extend_subset co hn hq _ _,
    B.pointed co hy hl hr,?_⟩
  rw [← B.root_count co hy hl hr]
  exact live_after_marks co hn hq B.inside hy h1 h2 hp

end OddSieve
