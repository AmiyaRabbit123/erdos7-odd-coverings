module

public import Erdos7.SieveDual

@[expose] public section

/-! Extension in arbitrary prime-power heights. All estimates are integral;
in particular the loss from extra classes is charged only once. -/

namespace OddSieve
open Finset

def capacity (N : ℕ) := ∑ d ∈ N.divisors, N / d

variable {N k M : ℕ}

theorem lift_rows (N k : ℕ) (X : Finset ℕ) (hx : X ⊆ range N) :
    k * X.card ≤ ((range (N*k)).filter fun x => x % N ∈ X).card := by
  conv_lhs => rw [← card_range k, ← card_product]
  apply card_le_card_of_injOn (fun a => N * a.1 + a.2)
  · rintro ⟨i,x⟩ ha
    obtain ⟨hi,hx'⟩ := mem_product.mp ha
    have hxn := mem_range.mp (hx hx')
    refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
    · exact (Nat.add_lt_add_left hxn _).trans_le (by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (mem_range.mp hi))
    · simpa only [Nat.mul_add_mod, Nat.mod_eq_of_lt hxn] using hx'
  · rintro ⟨i,x⟩ ha ⟨j,y⟩ hb hij
    have hx' := mem_range.mp (hx (mem_product.mp ha).2)
    have hy' := mem_range.mp (hx (mem_product.mp hb).2)
    change N*i+x = N*j+y at hij
    have he := congrArg (fun z => z % N) hij
    simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt hx',Nat.mod_eq_of_lt hy'] at he
    subst y
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt hx') (Nat.add_right_cancel hij)) rfl

/-- The sum of missed density and divisor mass is nondecreasing under
divisibility, even for a fixed residue assignment and noncoprime lifts. -/
theorem height_monotone (hn : N ≠ 0) (hk : k ≠ 0) (r : ℕ → ℕ) :
    k * ((holes N r).card + capacity N) ≤ (holes (N*k) r).card + capacity (N*k) := by
  let A := (N*k).divisors \ N.divisors
  let Y := (range (N*k)).filter fun x => x % N ∈ holes N r
  let Z := A.biUnion fun d => band (N*k) d (r d)
  have hsub : Y ⊆ holes (N*k) r ∪ Z := by
    intro x hx
    obtain ⟨hxr,hxh⟩ := mem_filter.mp hx
    by_cases h : x ∈ Z
    · exact mem_union_right _ h
    refine mem_union_left _ (mem_filter.mpr ⟨hxr,?_⟩)
    intro d hd hit
    obtain ⟨hd1,hd'⟩ := mem_erase.mp hd
    by_cases hdN : d ∈ N.divisors
    · apply (mem_filter.mp hxh).2 d (mem_erase.mpr ⟨hd1,hdN⟩)
      rw [Nat.mod_mod_of_dvd _ (Nat.mem_divisors.mp hdN).1]; exact hit
    exact h (mem_biUnion.mpr ⟨d,mem_sdiff.mpr ⟨hd',hdN⟩,mem_filter.mpr ⟨hxr,hit⟩⟩)
  have hz : Z.card ≤ ∑ d ∈ A, N*k/d := card_biUnion_le.trans (sum_le_sum fun d hd =>
    band_le (Nat.mem_divisors.mp (mem_sdiff.mp hd).1).1 _)
  have hc : capacity (N*k) = (∑ d ∈ A, N*k/d) + k * capacity N := by
    unfold capacity
    rw [← sum_sdiff (Nat.divisors_subset_of_dvd (mul_ne_zero hn hk) (dvd_mul_right N k)), mul_sum]
    congr 1
    apply sum_congr rfl
    intro d hd
    rw [mul_comm N k, Nat.mul_div_assoc k (Nat.mem_divisors.mp hd).1]
  rw [mul_add,hc,← add_assoc]
  apply Nat.add_le_add_right
  exact (lift_rows N k (holes N r) (filter_subset _ _)).trans
    ((card_le_card hsub).trans (card_union_le _ _ |>.trans (Nat.add_le_add_left hz _)))

theorem capacity_mul (hn : N ≠ 0) (hm : M ≠ 0) (co : N.Coprime M) :
    capacity (N*M) = capacity N * capacity M := by
  have he (n : ℕ) : capacity n = ∑ d ∈ n.divisors, d := Nat.sum_div_divisors n id
  rw [he,he,he,TowerGrid.divisors_mul_image hn hm, sum_image, sum_product, sum_mul]
  · exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm
  · rintro ⟨x,y⟩ ha ⟨z,t⟩ hb heq
    obtain ⟨hx,hy⟩ := mem_product.mp ha
    obtain ⟨hz,ht⟩ := mem_product.mp hb
    change x*y = z*t at heq
    have hxt := (co.coprime_dvd_left (Nat.mem_divisors.mp hx).1).coprime_dvd_right
      (Nat.mem_divisors.mp ht).1
    have hzy := (co.coprime_dvd_left (Nat.mem_divisors.mp hz).1).coprime_dvd_right
      (Nat.mem_divisors.mp hy).1
    have eq : x = z := Nat.dvd_antisymm
      (hxt.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right x y : x ∣ z*t))
      (hzy.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right z t : z ∣ x*y))
    subst z
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors hx) heq)

variable {ι : Type} [Fintype ι] {p : ι → ℕ}

theorem capacity_period (hp : ∀ i, Nat.Prime (p i)) (hi : Function.Injective p) (e : ι → ℕ) :
    capacity (period p e) = ∏ i, (geom (p i) (e i) + p i ^ e i) := by
  classical
  suffices ∀ S : Finset ι, capacity (∏ i ∈ S, p i ^ e i) =
      ∏ i ∈ S, (geom (p i) (e i) + p i ^ e i) from this univ
  intro S
  induction S using Finset.cons_induction with
  | empty => simp [capacity]
  | cons i S h ih =>
    have hc : Nat.Coprime (p i ^ e i) (∏ j ∈ S, p j ^ e j) := by
      apply Nat.Coprime.prod_right
      exact fun j hj => ((Nat.coprime_primes (hp i) (hp j)).mpr
        (hi.ne (fun he => h (he ▸ hj)))).pow _ _
    have hz : ∏ j ∈ S, p j ^ e j ≠ 0 := prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hp j).ne_zero
    have hn := pow_ne_zero (e i) (hp i).ne_zero
    have he : capacity (p i ^ e i) = geom (p i) (e i) + p i ^ e i := by
      rw [capacity,budget_all hn,budget_pow (hp i)]
    rw [prod_cons,prod_cons,capacity_mul hn hz hc,he,ih]

theorem capacity_ceiling (hp : ∀ i, Nat.Prime (p i)) (hi : Function.Injective p) (e : ι → ℕ) :
    capacity (period p e) * (∏ i, (p i - 1)) ≤ period p e * (∏ i, p i) := by
  rw [capacity_period hp hi,period,← prod_mul_distrib,← prod_mul_distrib]
  apply finset_prod_le_exact
  intro i _
  have hg := geometric_identity (hp i) (e i)
  have he : p i ^ e i * p i = p i ^ e i * (p i - 1) + p i ^ e i := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (hp i).one_lt.le]
  rw [add_mul,he]
  omega

variable {A B D G : ℕ}

/-- A finite certificate buys an entire cone of multiples, defined only by
an upper bound on their abundancy. No bound on their rank is needed. -/
theorem height_certificate (hn : N ≠ 0) (hm : M ≠ 0) (hd : N ∣ M)
    (hceil : capacity M * B ≤ M * A) (hmiss : ∀ r, G ≤ (holes N r).card)
    (hgap : N * (B + D*A) < D*B * (G + capacity N)) (r : ℕ → ℕ) :
    M < D * (holes M r).card := by
  obtain ⟨k,rfl⟩ := hd
  have hk : k ≠ 0 := right_ne_zero_of_mul hm
  have hh := height_monotone hn hk r
  have h := Nat.mul_lt_mul_of_pos_left hgap (Nat.pos_of_ne_zero hk)
  have hl : N*k*B + D*(capacity (N*k)*B) < D * (holes (N*k) r).card * B +
      D*(capacity (N*k)*B) := by
    calc
      _ ≤ N*k*B + D*(N*k*A) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hceil) _
      _ = k*(N*(B+D*A)) := by ring
      _ < k*(D*B*(G+capacity N)) := h
      _ = D*B*(k*(G+capacity N)) := by ac_rfl
      _ ≤ D*B*((holes (N*k) r).card + capacity (N*k)) := Nat.mul_le_mul_left _
        ((Nat.mul_le_mul_left _ (Nat.add_le_add_right (hmiss r) _)).trans hh)
      _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_lt_add_right hl)

/-- The vector t is a finite cutoff. Every exponent vector, also those
below t in some coordinates, divides a period satisfying the bound. -/
theorem height_uniform (hp : ∀ i, Nat.Prime (p i)) (hi : Function.Injective p)
    (t : ι → ℕ) (hmiss : ∀ r, G ≤ (holes (period p t) r).card)
    (hgap : period p t * ((∏ i, (p i - 1)) + D*(∏ i, p i)) <
      D*(∏ i, (p i - 1)) * (G + capacity (period p t))) (e : ι → ℕ) :
    ∃ M, M ≠ 0 ∧ period p e ∣ M ∧ ∀ r, M < D * (holes M r).card := by
  let f := fun i => max (t i) (e i)
  have nz (a : ι → ℕ) : period p a ≠ 0 := prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hp i).ne_zero
  have hd : period p t ∣ period p f := prod_dvd_prod_of_dvd _ _ fun i _ =>
    Nat.pow_dvd_pow (p i) (le_max_left _ _)
  exact ⟨period p f, nz _, prod_dvd_prod_of_dvd _ _ (fun i _ => Nat.pow_dvd_pow (p i)
    (le_max_right _ _)), height_certificate (nz _) (nz _) hd (capacity_ceiling hp hi f) hmiss hgap⟩

def UniformRank (b D : ℕ) := ∀ e : Fin b → ℕ,
    ∃ M, M ≠ 0 ∧ period (basis b) e ∣ M ∧ ∀ r, M < D * (holes M r).card

variable {b : ℕ}

theorem basis_primes (hb : b ≤ 13) (i : Fin b) : (basis b i).Prime := by
  have h : ∀ j, (basis 13 j).Prime := by decide
  exact h ⟨i.val,i.isLt.trans_le hb⟩

theorem basis_inj (hb : b ≤ 13) : Function.Injective (basis b) := by
  have h : ∀ i j, basis 13 i = basis 13 j → i.val = j.val := by decide
  exact fun i j he => Fin.ext (h ⟨i.val,i.isLt.trans_le hb⟩ ⟨j.val,j.isLt.trans_le hb⟩ he)

theorem UniformRank.padded (uniform : UniformRank b D) (hb : b ≤ 13) (h : k ≤ b) :
    UniformRank k D := by
  intro e
  let g (i : Fin k) : Fin b := ⟨i.val, i.isLt.trans_le h⟩
  let f (i : Fin b) := if hi : i.val < k then e ⟨i.val,hi⟩ else 0
  obtain ⟨M,hm,hd,hb'⟩ := uniform f
  refine ⟨M,hm,dvd_trans ?_ hd,hb'⟩
  apply prod_dvd_of_pairwise_coprime_exact
  · intro i _
    have he : f (g i) = e i := dite_eq_left i.isLt
    have hl := dvd_prod_of_mem (fun j => basis b j ^ f j) (mem_univ (g i))
    rw [he] at hl
    exact hl
  · intro i _ j _ hij
    have hne : g i ≠ g j := fun he => hij (Fin.ext (congrArg (@Fin.val b) he))
    exact ((Nat.coprime_primes (basis_primes hb (g i)) (basis_primes hb (g j))).mpr
      ((basis_inj hb).ne hne)).pow _ _

variable {α : Type} [Fintype α] {Q : ℕ}

/-- The moduli can have any heights, and their common multiple need not be minimal. -/
theorem UniformRank.density (uniform : UniformRank b D) (hb : b ≤ 13) (ho : Odd Q)
    (hk : Q.primeFactors.card ≤ b)
    (n : α → ℕ) (a : α → ℤ) (hn : ∀ i, 1 < n i) (hi : Function.Injective n)
    (hd : ∀ i, n i ∣ Q) : Q < D * (survivors Q n a).card := by
  have hQ : Q ≠ 0 := by rw [Nat.odd_iff] at ho; omega
  obtain ⟨P,e,hs,hp,hgt,_,he⟩ := sorted_factors hQ ho rfl
  obtain ⟨M,hm,hdm,hg⟩ := uniform.padded hb hk e
  have hd0 : D ≠ 0 := by intro hz; have := hg (fun _ => 0); rw [hz,zero_mul] at this; omega
  have hD := Nat.pos_of_ne_zero hd0
  let G := M / D + 1
  have hmiss : ∀ r, G ≤ (holes M r).card := by
    intro r
    exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hD).mpr ((hg r).trans_eq (mul_comm _ _)))
  have hgap : M < D * G := by
    rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self _)
  have hp' := basis_primes (hk.trans hb)
  have hc : Pairwise fun i j => Nat.Coprime (basis Q.primeFactors.card i)
      (basis Q.primeFactors.card j) := fun i j hij =>
    (Nat.coprime_primes (hp' i) (hp' j)).mpr ((basis_inj (hk.trans hb)).ne hij)
  have hl (i) : basis Q.primeFactors.card i ≤ P i := rank_lower hs hp hgt i (by omega)
  exact density_strict (Nat.pos_of_ne_zero hQ) hgap (compressed_density e
    (fun i => (hp' i).one_lt) hl hp hc (fun i j hij => (Nat.coprime_primes (hp i) (hp j)).mpr
      (hs.injective.ne hij)) n a hQ hm hn hi hd (dvd_of_eq he) hdm hmiss)

/-- No restriction on the other moduli: only those dividing Q form the core. -/
theorem UniformRank.tail (uniform : UniformRank b D) (hb : b ≤ 13) (ho : Odd Q)
    (hk : Q.primeFactors.card ≤ b) (n : α → ℕ) (a : α → ℤ) (hn : ∀ i, 1 < n i)
    (hi : Function.Injective n) (hcov : ∀ z : ℤ, ∃ i, (n i : ℤ) ∣ z - a i) :
    (1 : ℚ) / D < ∑ i ∈ univ.filter (fun i => ¬ n i ∣ Q), (1 : ℚ) / n i := by
  classical
  let I := univ.filter (fun i => n i ∣ Q)
  let J := univ.filter (fun i => ¬ n i ∣ Q)
  let L := univ.lcm n
  let X := survivors Q (fun i : ↥I => n i) (fun i => a i)
  have hL : 0 < L := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i _ => (Nat.zero_lt_one.trans (hn i)).ne')
  have hQ : 0 < Q := by rw [Nat.odd_iff] at ho; omega
  have hg : Q < D * X.card := uniform.density hb ho hk _ _ (fun i => hn i)
    (hi.comp Subtype.val_injective) (fun i => (mem_filter.mp i.property).2)
  have hd : 0 < D := Nat.pos_of_mul_pos_right (hQ.trans hg)
  let A (i : α) := (range (Q*L)).filter fun x => x % n i = (a i % (n i : ℤ)).toNat
  have hsub : ((range (Q*L)).filter fun x => x % Q ∈ X) ⊆ J.biUnion A := by
    intro x hx
    obtain ⟨hr,hx⟩ := mem_filter.mp hx
    obtain ⟨i,hit⟩ := hcov x
    have ht : ¬ n i ∣ Q := by
      intro h
      apply (mem_filter.mp hx).2 ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
      have he : x % Q ≡ x [MOD n i] := Nat.mod_mod_of_dvd _ h
      exact (show (n i : ℤ) ∣ (↑(x % Q) : ℤ) - a i by
        simpa only [sub_add_sub_cancel] using dvd_add (Nat.modEq_iff_dvd.mp he.symm) hit)
    refine mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,ht⟩,mem_filter.mpr ⟨hr,?_⟩⟩
    have he : a i % (n i : ℤ) = (x : ℤ) % (n i : ℤ) := Int.modEq_iff_dvd.mpr hit
    simp only [he,← Int.natCast_mod,Int.toNat_natCast]
  have hle : L*X.card ≤ ∑ i ∈ J, Q*L/n i :=
    (lift_rows Q L X (filter_subset _ _)).trans ((card_le_card hsub).trans
      (card_biUnion_le.trans (sum_le_sum fun i _ => card_filter_mod_le _ _ _
        ((dvd_lcm (mem_univ i)).trans (dvd_mul_left L Q)))))
  have hl : Q*L < D * ∑ i ∈ J, Q*L/n i := by
    have h := Nat.mul_lt_mul_of_pos_right hg hL
    rw [mul_assoc,mul_comm X.card L] at h
    exact h.trans_le (Nat.mul_le_mul_left _ hle)
  have hu : (↑(Q*L) : ℚ) < D * ∑ i ∈ J, (↑(Q*L) : ℚ) / n i := by
    refine lt_of_lt_of_le (show (↑(Q*L) : ℚ) < D * ∑ i ∈ J, (↑(Q*L/n i) : ℚ) by exact_mod_cast hl) ?_
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => Nat.cast_div_le) (by positivity)
  rw [div_lt_iff₀ (by exact_mod_cast hd : (0 : ℚ) < D)]
  apply lt_of_mul_lt_mul_left _ (show (0 : ℚ) ≤ ↑(Q*L) by positivity)
  rw [mul_one,← mul_assoc, mul_sum]
  simp only [mul_one_div]
  rwa [mul_comm _ (D : ℚ)]

end OddSieve
