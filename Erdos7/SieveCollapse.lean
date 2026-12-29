module

public import Erdos7.SieveShell

@[expose] public section

/-! A cover at arbitrary heights yields a cover at bounded heights with
one new odd factor. The original period need not be squarefree. -/

namespace OddSieve.Shell
open Finset

variable {k Q M D h L : ℕ} {p : Fin k → ℕ} {r : ℕ → ℕ}

def box (p : Fin k → ℕ) (h : ℕ) := period p (fun _ => h)

theorem box_pow (p : Fin k → ℕ) (h : ℕ) : box p h = (∏ i, p i)^h := by
  rw [box,period,prod_pow]

theorem box_dvd {e : Vec k} (he : ∀ i, e i ≤ h) : period p e ∣ box p h :=
  prod_dvd_prod_of_dvd _ _ fun i _ => Nat.pow_dvd_pow _ (he i)

theorem full_iff (hQ : Q ≠ 0) : holes Q r = ∅ ↔ ∀ x, ∃ d ∈ divis Q, x ≡ r d [MOD d] := by
  constructor
  · intro hc x
    by_contra! hh
    have hm : x % Q ∈ holes Q r := by
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt x (Nat.pos_of_ne_zero hQ)),?_⟩
      intro d hd hit
      rw [Nat.mod_mod_of_dvd _ (Nat.mem_divisors.mp (mem_erase.mp hd).2).1] at hit
      exact hh d hd hit
    rw [hc] at hm
    exact notMem_empty _ hm
  · intro hc
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨d,hd,hit⟩ := hc x
    exact (mem_filter.mp hx).2 d hd hit

/-- Two points on the same M-progression hit the same divisor. The part
of that divisor not absorbed by M cannot exceed the number of divisors. -/
theorem project (hQ : Q ≠ 0) (hc : holes Q r = ∅) (M x : ℕ) :
    ∃ d ∈ divis Q, x ≡ r d [MOD d.gcd M] ∧ d / d.gcd M ≤ (divis Q).card := by
  choose f hf hit using fun j => (full_iff hQ).mp hc (x + M*j)
  obtain ⟨i,hi,j,hj,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f := f) (t := divis Q) (s := range ((divis Q).card+1)) (by simp) (fun a _ => hf a)
  have hj' := hit j
  rw [← he] at hj'
  have hm : M*i ≡ M*j [MOD f i] := Nat.ModEq.add_left_cancel' x ((hit i).trans hj'.symm)
  have hu := hm.cancel_left_div_gcd (Nat.pos_of_mem_divisors (mem_erase.mp (hf i)).2)
  refine ⟨f i,hf i,?_,?_⟩
  · have heq : x ≡ x + M*i [MOD M] := by simp
    exact (heq.of_dvd (Nat.gcd_dvd_right _ _)).trans ((hit i).of_dvd (Nat.gcd_dvd_left _ _))
  · by_contra! hh
    exact hne (hu.eq_of_lt_of_lt ((mem_range.mp hi).trans_le hh) ((mem_range.mp hj).trans_le hh))

def Projected (p : Fin k → ℕ) (h L : ℕ) (r : ℕ → ℕ) : Prop :=
  ∀ x, ∃ e : Vec k, (∀ i, e i ≤ h+L) ∧ period p e ≠ 1 ∧
    x ≡ r (period p e) [MOD (period p e).gcd (box p h)]

theorem project_box (hQ : Q ≠ 0) (hc : holes Q r = ∅) (hp : ∀ i, Nat.Prime (p i))
    (hodd : ∀ i, 2 < p i) {a : Vec k} (heq : Q = period p a)
    (hsize : (divis Q).card < 3^L) (h : ℕ) : Projected p h L r := by
  intro x
  obtain ⟨d,hd,hx,hle⟩ := project hQ hc (box p h) x
  let g := d.gcd (box p h)
  have hg : g ∣ d := Nat.gcd_dvd_left _ _
  have hdiv : d ∣ Q := (Nat.mem_divisors.mp (mem_erase.mp hd).2).1
  have hu : d/g ∣ Q := (Nat.div_dvd_of_dvd hg).trans hdiv
  obtain ⟨s,_,hs⟩ := exponent_vector hp a (hu.trans (dvd_of_eq heq))
  have hsmall : d/g ∣ box p L := by
    rw [hs]
    apply box_dvd
    intro i
    have hpos : 0 < period p s := finset_prod_pos_exact fun j _ => Nat.pow_pos (hp j).pos
    have hb := Nat.le_of_dvd hpos (dvd_prod_of_mem (fun j => p j ^ s j) (mem_univ i))
    by_contra! hgt
    have hlarge : 3^L ≤ d/g := by
      rw [hs]
      exact (Nat.pow_le_pow_left (hodd i) L).trans ((Nat.pow_le_pow_right (hp i).pos hgt.le).trans hb)
    exact (not_lt_of_ge hlarge) (hle.trans_lt hsize)
  have hb : d ∣ box p (h+L) := by
    have hm := Nat.mul_dvd_mul (show g ∣ box p h from Nat.gcd_dvd_right _ _) hsmall
    rw [Nat.mul_div_cancel' hg,box_pow,box_pow,← pow_add] at hm
    rw [box_pow]; exact hm
  obtain ⟨e,he,hd'⟩ := exponent_vector hp (fun _ => h+L) hb
  exact ⟨e,he,hd' ▸ (mem_erase.mp hd).1,by rw [← hd']; exact hx⟩

theorem realize (hk : 0 < k) (hp : ∀ i, Nat.Prime (p i)) (hodd : ∀ i, 2 < p i)
    (hinj : Function.Injective p) (hD : 1 < D) (ho : Odd D) (co : D.Coprime (box p h))
    (hl : 0 < L) (hh : h+1 = L * (k * (D * 2))) (hc : Projected p h L r) :
    AdmitsCover (D * box p h) := by
  have hd := Nat.zero_lt_one.trans hD
  have hm : Odd (box p h) := by
    unfold box period
    exact prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
      (fun i _ => ((hp i).odd_of_ne_two (hodd i).ne').pow)
  have hz : D * box p h ≠ 0 := by have := ho.mul hm; rw [Nat.odd_iff] at this; omega
  obtain ⟨f,hf,hb⟩ := assign hk hd hl hh
  let A := Outer k (h+1) L × Fin D
  let m (a : A) := D * period p (f a)
  have sub (a : A) : period p (f a) ∣ box p h := box_dvd fun i => Nat.le_of_lt_succ (hb a i).1
  have sub' (a : A) : period p (f a) ∣ period p a.1.val := prod_dvd_prod_of_dvd _ _ fun i _ =>
    Nat.pow_dvd_pow _ (hb a i).2.1
  have cp : Pairwise fun i j => Nat.Coprime (p i) (p j) :=
    fun i j hij => (Nat.coprime_primes (hp i) (hp j)).mpr (hinj.ne hij)
  have mi : Function.Injective m := fun a b he => hf (period_injective (fun i => (hp i).one_lt)
    cp (Nat.eq_of_mul_eq_mul_left hd he))
  let res (a : A) := (Nat.chineseRemainder (co.coprime_dvd_right (sub a)) a.2.val
    (r (period p a.1.val))).val
  let R := Function.extend m res r
  refine ⟨ho.mul hm,R,(full_iff hz).mpr ?_⟩
  intro x
  obtain ⟨e,he,hn,hit⟩ := hc x
  cases hx : high (h+1) univ e with
  | false =>
    have hs : period p e ∣ box p h := box_dvd fun i => Nat.le_of_not_gt fun hgt =>
      Bool.false_ne_true (hx.symm.trans (high_iff.mpr ⟨i,mem_univ i,hgt⟩))
    have hout : period p e ∉ Set.range m := by
      rintro ⟨a,ha⟩
      have ht : D ∣ box p h := (dvd_mul_right D (period p (f a))).trans ((dvd_of_eq ha).trans hs)
      exact hD.ne' (Nat.eq_one_of_dvd_one (co.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl ht : D ∣ 1))
    refine ⟨period p e,mem_erase.mpr ⟨hn,Nat.mem_divisors.mpr
      ⟨hs.trans (dvd_mul_left _ _),hz⟩⟩,?_⟩
    rw [Nat.gcd_eq_left hs] at hit
    rw [show R (period p e) = r (period p e) from Function.extend_apply' _ _ _ hout]
    exact hit
  | true =>
    let a : A := (⟨e,fun i => by have := he i; omega,hx⟩,⟨x%D,Nat.mod_lt x hd⟩)
    have hne : m a ≠ 1 := fun heq => hD.ne' (Nat.eq_one_of_dvd_one
      ((dvd_mul_right D (period p (f a))).trans (dvd_of_eq heq)))
    refine ⟨m a,mem_erase.mpr ⟨hne,Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul dvd_rfl (sub a),hz⟩⟩,?_⟩
    rw [show R (m a) = res a from mi.extend_apply _ _ _]
    have c := co.coprime_dvd_right (sub a)
    have hcrt := (Nat.chineseRemainder c a.2.val (r (period p a.1.val))).prop
    apply (Nat.modEq_and_modEq_iff_modEq_mul c).mp
    exact ⟨(show x ≡ a.2.val [MOD D] by change x % D = x % D % D; rw [Nat.mod_mod]).trans hcrt.1.symm,
      (hit.of_dvd (Nat.dvd_gcd (sub' a) (sub a))).trans hcrt.2.symm⟩

theorem collapse (hQ : Q ≠ 0) (hc : holes Q r = ∅) (hk : 0 < k)
    (hp : ∀ i, Nat.Prime (p i)) (hodd : ∀ i, 2 < p i) (hinj : Function.Injective p)
    {a : Vec k} (heq : Q = period p a) (hD : 1 < D) (ho : Odd D) (co : D.Coprime (box p h))
    (hl : 0 < L) (hh : h+1 = L * (k * (D * 2))) (hsize : (divis Q).card < 3^L) :
    AdmitsCover (D * (∏ i, p i)^h) := by
  rw [← box_pow]
  exact realize hk hp hodd hinj hD ho co hl hh (project_box hQ hc hp hodd heq hsize h)

end OddSieve.Shell
