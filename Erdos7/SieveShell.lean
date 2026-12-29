module

public import Erdos7.SieveDual

@[expose] public section

/-! Assign distinct smaller exponent vectors to D copies of every point of
an outer shell. Reading the sum of the block indices identifies one high
coordinate, the copy number, and whether the remaining coordinates need
another such step. Coordinates already below the cutoff are unchanged. -/

namespace OddSieve.Shell
open Finset

variable {k D H L : ℕ}
abbrev Vec (k : ℕ) := Fin k → ℕ
abbrev Tags (k D : ℕ) := Fin k × Fin D × Bool
def width (k D : ℕ) := Fintype.card (Tags k D)

theorem width_eq (k D : ℕ) : width k D = k * (D * 2) := by simp [width, Tags]

def high (H : ℕ) (S : Finset (Fin k)) (x : Vec k) := decide (∃ i ∈ S, H ≤ x i)

theorem high_iff {S : Finset (Fin k)} {x : Vec k} : high H S x = true ↔ ∃ i ∈ S, H ≤ x i := by
  simp [high]

noncomputable def label (a : Tags k D) : ZMod (width k D) :=
  ((Fintype.equivFin (Tags k D) a).val : ZMod (width k D))

theorem label_inj [NeZero (width k D)] : Function.Injective (@label k D) := by
  intro a b h
  have he := congrArg ZMod.val h
  unfold label at he
  rw [ZMod.val_natCast_of_lt (n := width k D) (Fintype.equivFin _ a).isLt,
    ZMod.val_natCast_of_lt (n := width k D) (Fintype.equivFin _ b).isLt] at he
  exact (Fintype.equivFin _).injective (Fin.ext he)

def tagSum (D L : ℕ) (S : Finset (Fin k)) (b : Vec k) : ZMod (width k D) :=
  ∑ j ∈ S, ((b j / L : ℕ) : ZMod (width k D))

inductive Stores (H L : ℕ) (x : Vec k) (t : Fin D) : Finset (Fin k) → Vec k → Prop
  | stop {S b} (done : high H S x = false) (same : ∀ i ∈ S, b i = x i) : Stores H L x t S b
  | step {S b c i} (hi : i ∈ S) (hx : H ≤ x i) (small : b i < H)
      (offset : b i % L = x i - H)
      (tag : tagSum D L S b = label (i,t,high H (S.erase i) x))
      (rest : ∀ j ∈ S.erase i, b j = c j) (tail : Stores H L x t (S.erase i) c) :
      Stores H L x t S b

variable {S : Finset (Fin k)} {x y b c : Vec k} {t u : Fin D}

theorem Stores.bounds (hs : Stores H L x t S b) :
    ∀ i ∈ S, b i < H ∧ b i ≤ x i ∧ (x i < H → b i = x i) := by
  induction hs with
  | stop done same =>
    intro i hi
    have h : x i < H := lt_of_not_ge fun h => Bool.false_ne_true
      (done.symm.trans (high_iff.mpr ⟨i,hi,h⟩))
    simp [same i hi,h]
  | @step S b c i hi hx small _ _ rest _ ih =>
    intro j hj
    by_cases he : j = i
    · subst j; exact ⟨small,small.le.trans hx,fun h => (not_lt_of_ge hx h).elim⟩
    have h := mem_erase.mpr ⟨he,hj⟩
    rw [rest j h]
    exact ih j h

theorem Stores.unique [NeZero (width k D)] (hs : Stores H L x t S b)
    (ht : Stores H L y u S c) (hx : high H S x = true) (hy : high H S y = true)
    (he : ∀ i ∈ S, b i = c i) : t = u ∧ ∀ i ∈ S, x i = y i := by
  induction hs generalizing c with
  | stop done _ => simp [done] at hx
  | @step S b b' i hi hxi _ off tag rest tail ih =>
    cases ht with
    | stop done _ => simp [done] at hy
    | @step _ _ c' j hj hyj _ off' tag' rest' tail' =>
      have hsum : tagSum D L S b = tagSum D L S c :=
        sum_congr rfl fun a ha => by rw [he a ha]
      have htag := label_inj (tag.symm.trans (hsum.trans tag'))
      simp only [Prod.mk.injEq] at htag
      obtain ⟨rfl,ht,hm⟩ := htag
      refine ⟨ht,fun a ha => ?_⟩
      by_cases hai : a = i
      · subst a; rw [he i hi,off'] at off; omega
      have hmem := mem_erase.mpr ⟨hai,ha⟩
      have eq : ∀ z ∈ S.erase i, b' z = c' z := fun z hz =>
        (rest z hz).symm.trans ((he z (mem_erase.mp hz).2).trans (rest' z hz))
      cases hmore : high H (S.erase i) x with
      | true => exact (ih tail' hmore (hm.symm.trans hmore) eq).2 a hmem
      | false =>
        have h1 : x a < H := lt_of_not_ge fun h => Bool.false_ne_true
          (hmore.symm.trans (high_iff.mpr ⟨a,hmem,h⟩))
        have h2 : y a < H := lt_of_not_ge fun h => Bool.false_ne_true
          (hmore.symm.trans (hm.trans (high_iff.mpr ⟨a,hmem,h⟩)))
        exact ((tail.bounds a hmem).2.2 h1).symm.trans
          ((eq a hmem).trans ((tail'.bounds a hmem).2.2 h2))

theorem store [NeZero (width k D)] (hl : 0 < L) (hh : H = L * width k D)
    (x : Vec k) (t : Fin D) (hx : ∀ i, x i < H+L) (S : Finset (Fin k)) :
    ∃ b, Stores H L x t S b := by
  refine S.strongInductionOn ?_
  intro S ih
  cases hs : high H S x with
  | false => exact ⟨x,.stop hs (fun _ _ => rfl)⟩
  | true =>
    obtain ⟨i,hi,hxi⟩ := high_iff.mp hs
    obtain ⟨c,hc⟩ := ih (S.erase i) (erase_ssubset hi)
    let z := label (i,t,high H (S.erase i) x) - tagSum D L (S.erase i) c
    let b := Function.update c i (x i - H + L*z.val)
    have he : b i = x i - H + L*z.val := Function.update_self ..
    have hr (j) (hj : j ∈ S.erase i) : b j = c j := Function.update_of_ne (mem_erase.mp hj).1 ..
    have ho : x i - H < L := by have := hx i; omega
    refine ⟨b,.step hi hxi ?_ ?_ ?_ hr hc⟩
    · rw [he,add_comm]
      have h := Nat.mul_le_mul_left L (ZMod.val_lt z)
      rw [Nat.mul_succ,← hh] at h
      omega
    · rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ho]
    · have eq : tagSum D L (S.erase i) b = tagSum D L (S.erase i) c :=
        sum_congr rfl fun j hj => by rw [hr j hj]
      unfold tagSum at eq ⊢
      rw [← sum_erase_add _ _ hi,eq,he,Nat.add_mul_div_left _ _ hl,Nat.div_eq_of_lt ho,
        zero_add,ZMod.natCast_zmod_val]
      exact add_sub_cancel _ _

def Outer (k H L : ℕ) := {x : Vec k // (∀ i, x i < H+L) ∧ high H univ x = true}

/-- No matching theorem is needed. H = 2*k*D*L slots per coordinate suffice. -/
theorem assign (hk : 0 < k) (hd : 0 < D) (hl : 0 < L) (hh : H = L * (k * (D * 2))) :
    ∃ f : Outer k H L × Fin D → Vec k, Function.Injective f ∧
      ∀ a i, f a i < H ∧ f a i ≤ a.1.val i ∧ (a.1.val i < H → f a i = a.1.val i) := by
  rw [← width_eq] at hh
  let : NeZero (width k D) := ⟨by rw [width_eq]; positivity⟩
  choose f hf using fun a : Outer k H L × Fin D => store hl hh a.1.val a.2 a.1.property.1 univ
  refine ⟨f,?_,fun a i => (hf a).bounds i (mem_univ _)⟩
  intro a b he
  obtain ⟨hu,hx⟩ := (hf a).unique (hf b) a.1.property.2 b.1.property.2 (fun j _ => congrFun he j)
  exact Prod.ext (Subtype.ext (funext fun j => hx j (mem_univ _))) hu

end OddSieve.Shell
