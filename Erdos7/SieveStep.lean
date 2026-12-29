module

public import Erdos7.SievePrefix

@[expose] public section

/-! Paying for hits at one step, before choosing a method of bounding
the excess. The same step can be used with either type of initial set. -/

namespace OddSieve
open Finset

variable {N q t v : ℕ} {X : Finset ℕ} {Y : ℕ → Finset ℕ} {r : ℕ → ℕ}

def divis (N : ℕ) := N.divisors.erase 1
def budget (q : ℕ) := ∑ b ∈ divis q, q / b
def keep (q t : ℕ) := q - (t+1) * budget q
def live (N : ℕ) (X : Finset ℕ) (r : ℕ → ℕ) := X ∩ TowerGrid.missed N (divis N) r

def clash (N b : ℕ) (r : ℕ → ℕ) (x : ℕ) :=
  (divis N).filter fun a => x % a = r (a*b) % a

def bad (N q : ℕ) (r : ℕ → ℕ) (x : ℕ) :=
  (divis q).biUnion fun b => (clash N b r x).biUnion fun a => band q b (r (a*b))

def charge (N q : ℕ) (X : Finset ℕ) (r : ℕ → ℕ) (t : ℕ) :=
  ∑ b ∈ divis q, q / b * excess X (fun x => (clash N b r x).card) t

theorem bad_le (N q : ℕ) (r : ℕ → ℕ) (x : ℕ) :
    (bad N q r x).card ≤ ∑ b ∈ divis q, q / b * (clash N b r x).card := by
  refine card_biUnion_le.trans (sum_le_sum fun b hb => card_biUnion_le.trans ?_)
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun a _ => band_le (Nat.mem_divisors.mp (mem_erase.mp hb).2).1 _

theorem pure_choice (r : ℕ → ℕ) (hq : budget q ≤ q) :
    ∃ U ⊆ range q, U.card = q - budget q ∧ ∀ b ∈ divis q, Disjoint U (band q b (r b)) := by
  simpa only [card_range, budget] using pad_deletions (range q) (divis q)
    (fun b => band q b (r b)) (fun b => q / b) (fun _ _ => filter_subset _ _)
    (fun _ hb => band_le (Nat.mem_divisors.mp (mem_erase.mp hb).2).1 _)
    (by rw [card_range]; exact hq)

theorem choose_fibres (N : ℕ) (X : Finset ℕ) (r : ℕ → ℕ) (ht : (t+1)*budget q ≤ q) :
    ∃ Y : ℕ → Finset ℕ, (∀ x, Y x ⊆ range q) ∧ (∀ x, (Y x).card = keep q t) ∧
      (∀ x, ∀ b ∈ divis q, Disjoint (Y x) (band q b (r b))) ∧
      (∑ x ∈ X, (Y x ∩ bad N q r x).card) ≤ charge N q X r t := by
  rw [Nat.succ_mul] at ht
  obtain ⟨U, hu, hsize, hp⟩ := pure_choice r (show budget q ≤ q by omega)
  choose Y hy hv hb using fun x => select_children U (bad N q r x) (t * budget q) (by omega)
  refine ⟨Y, fun x => (hy x).trans hu, fun x => ?_,
    fun x b h => (hp b h).mono_left (hy x), ?_⟩
  · rw [hv x, hsize, keep, Nat.succ_mul]
    omega
  · unfold charge excess
    simp_rw [mul_sum]
    rw [sum_comm (s := divis q)]
    refine sum_le_sum fun x _ => (hb x).trans ?_
    exact le_trans (Nat.sub_le_sub_right ((card_le_card inter_subset_right).trans
      (bad_le N q r x)) _) (weighted_excess (divis q) (fun b => q / b)
        (fun b => (clash N b r x).card) t)

theorem lift_live (co : N.Coprime q) (hn : N ≠ 0) (hq : q ≠ 0)
    {x y : ℕ} (hx : x ∈ live N X r) (hy : y ∈ range q)
    (hp : ∀ b ∈ divis q, y ∉ band q b (r b)) (hb : y ∉ bad N q r x) :
    crt co x y ∈ TowerGrid.missed (N*q) (divis (N*q)) r := by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.chineseRemainder_lt_mul co x y hn hq), ?_⟩
  intro d hd hit
  obtain ⟨hd1, hd⟩ := mem_erase.mp hd
  obtain ⟨a,b,ha,hb',hab⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp hd).1
  subst d
  have he : crt co x y ≡ r (a*b) [MOD a*b] := hit
  have hm := (Nat.chineseRemainder co x y).prop
  have hxa := (hm.1.of_dvd ha).symm.trans (he.of_dvd (dvd_mul_right a b))
  have hyb := (hm.2.of_dvd hb').symm.trans (he.of_dvd (dvd_mul_left b a))
  by_cases h1 : b = 1
  · subst b
    rw [mul_one] at hd1 hxa
    exact (mem_filter.mp (mem_inter.mp hx).2).2 a
      (mem_erase.mpr ⟨hd1, Nat.mem_divisors.mpr ⟨ha,hn⟩⟩) hxa
  have hdb : b ∈ divis q := mem_erase.mpr ⟨h1, Nat.mem_divisors.mpr ⟨hb',hq⟩⟩
  by_cases h2 : a = 1
  · subst a
    rw [one_mul] at hyb
    exact hp b hdb (mem_filter.mpr ⟨hy,hyb⟩)
  exact hb (mem_biUnion.mpr ⟨b,hdb,mem_biUnion.mpr ⟨a,mem_filter.mpr
    ⟨mem_erase.mpr ⟨h2, Nat.mem_divisors.mpr ⟨ha,hn⟩⟩, hxa⟩, mem_filter.mpr ⟨hy,hyb⟩⟩⟩)

theorem count_live (co : N.Coprime q) (hn : N ≠ 0) (hq : q ≠ 0) (hx : X ⊆ range N)
    (hy : ∀ x, Y x ⊆ range q) (hv : ∀ x, (Y x).card = v)
    (hp : ∀ x, ∀ b ∈ divis q, Disjoint (Y x) (band q b (r b))) :
    (live N X r).card * v ≤ (live (N*q) (extend co X Y) r).card +
      ∑ x ∈ X, (Y x ∩ bad N q r x).card := by
  let M := TowerGrid.missed (N*q) (divis (N*q)) r
  have he : (live (N*q) (extend co X Y) r).card =
      ∑ x ∈ X, ((Y x).filter fun y => crt co x y ∈ M).card := by
    have heq : live (N*q) (extend co X Y) r = (extend co X Y).filter (fun z => z ∈ M) := by
      ext; simp [live, M]
    rw [heq, card_filter, sum_extend co hx hy]
    simp only [card_filter]
  rw [he, ← sum_add_distrib, ← smul_eq_mul, ← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset (show live N X r ⊆ X from inter_subset_left))
  refine sum_le_sum fun x hx' => ?_
  rw [← hv x, ← card_sdiff_add_card_inter (Y x) (bad N q r x)]
  apply Nat.add_le_add_right
  apply card_le_card
  intro y h
  obtain ⟨hy', hb⟩ := mem_sdiff.mp h
  exact mem_filter.mpr ⟨hy', lift_live co hn hq hx' (hy x hy')
    (fun b hdb => disjoint_left.mp (hp x b hdb) hy') hb⟩

theorem charge_le {H : Histogram} (dom : Dominates N X H) (hn : N ≠ 0)
    (q t : ℕ) (r : ℕ → ℕ) : charge N q X r t ≤ budget q * H 1 (t+1) := by
  unfold charge budget
  rw [sum_mul]
  refine sum_le_sum fun b _ => Nat.mul_le_mul_left _ ?_
  let f := fun (_ : ℕ) (a : ℕ) => r (a*b)
  have hd := dom {0} f (t+1)
  rw [card_singleton] at hd
  refine le_trans (sum_le_sum fun x _ => ?_) hd
  have hi : 1 ∉ clash N b r x := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
  have hle : (insert 1 (clash N b r x)).card ≤ (matching N {0} f x).card := by
    apply card_le_card_of_injOn (fun a => (0,a))
    · intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_singleton_self _, Nat.one_mem_divisors.mpr hn⟩,
          Nat.modEq_one⟩
      · obtain ⟨ha,he⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_singleton_self _, (mem_erase.mp ha).2⟩, he⟩
    · exact fun _ _ _ _ h => congrArg Prod.snd h
  rw [card_insert_of_notMem hi] at hle
  dsimp only
  omega

def Certified (N G : ℕ) (H : Histogram) : Prop :=
  N ≠ 0 ∧ ∀ r, ∃ X ⊆ range N, Dominates N X H ∧ G ≤ (live N X r).card

theorem start : Certified 1 1 (fun m t => m - t) := by
  refine ⟨one_ne_zero, fun r => ⟨{0}, by simp, dominates_one, ?_⟩⟩
  simp [live, TowerGrid.missed, divis]

theorem Certified.step {H : Histogram} {G : ℕ} (cert : Certified N G H)
    (co : N.Coprime q) (hq : q ≠ 0) (ht : (t+1)*budget q ≤ q) :
    Certified (N*q) (G * keep q t - budget q * H 1 (t+1)) (push H q (keep q t)) := by
  refine ⟨mul_ne_zero cert.1 hq, fun r => ?_⟩
  obtain ⟨X, hx, dom, hg⟩ := cert.2 r
  obtain ⟨Y, hy, hv, hp, hb⟩ := choose_fibres N X r ht
  refine ⟨extend co X Y, extend_subset co cert.1 hq _ _,
    dom.extend co cert.1 hq hx hy hv, ?_⟩
  rw [Nat.sub_le_iff_le_add]
  exact (Nat.mul_le_mul_right _ hg).trans ((count_live co cert.1 hq hx hy hv hp).trans
    (Nat.add_le_add_left (hb.trans (charge_le dom cert.1 q t r)) _))

theorem Certified.missed {H : Histogram} {G : ℕ} (cert : Certified N G H) (r : ℕ → ℕ) :
    G ≤ (TowerGrid.missed N (N.divisors.erase 1) r).card := by
  obtain ⟨_, _, _, hg⟩ := cert.2 r
  exact hg.trans (card_le_card inter_subset_right)

theorem Certified.integer {ι : Type} [Fintype ι] {H : Histogram} {G : ℕ}
    (cert : Certified N G H) (n : ι → ℕ) (a : ι → ℤ) (hgt : ∀ i, 1 < n i)
    (hinj : Function.Injective n) (hL : univ.lcm n ∣ N) :
    G ≤ (survivors N n a).card :=
  TowerGrid.missed_int_ge n a hgt hinj cert.1 hL cert.missed

end OddSieve
