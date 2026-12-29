module

public import Erdos7.SieveBranch
public import Erdos7.SieveRun

@[expose] public section

/-! The distinguished copy has no restriction on any coordinate after 3.
Its branch choices survive reverse compression, so we take a maximum only
after accumulating the costs of all compressed states. -/

namespace OddSieve
open Finset

abbrev Anchored (h : ℕ) := Bool → (Fin h → Bool) → Histogram

variable {h c N q v t G : ℕ} {X : Finset ℕ} {Y : ℕ → Finset ℕ}
  {H : Anchored h} {r : ℕ → ℕ} {ι : Type}

def sides (h c : ℕ) (f : ℕ → ℕ) (s : Fin h) := decide (f (ternary s) % 3 = c)

def Pointed (c N : ℕ) (X : Finset ℕ) (H : Anchored h) : Prop :=
  ∀ {ι : Type} (S : Finset ι) (i : ι), i ∈ S → ∀ (f : ι → ℕ → ℕ) (t : ℕ) (drop : Bool),
    excess X (fun x => (matching N S f x).card) (t+1) ≤
      H drop (sides h c (f i)) S.card t

def peak (H : Anchored h) (t : ℕ) (drop : Bool) :=
  (univ : Finset (Fin h → Bool)).sup fun a => H drop a 1 t

theorem one_active {z : ℕ} (hz : z < q) : 1 ∈ active q z := by
  simp [active, (Nat.zero_le z).trans_lt hz |>.ne', hz]

theorem sides_slice (h c : ℕ) (f : ι → ℕ → ℕ) (i : ι) :
    sides h c (slice f (i,1)) = sides h c (f i) := by
  funext s
  simp [sides, slice]

theorem Pointed.extend (dom : Pointed c N X H) (co : N.Coprime q)
    (hn : N ≠ 0) (hq : q ≠ 0) (hx : X ⊆ range N) (hy : ∀ x, Y x ⊆ range q)
    (hv : ∀ x, (Y x).card = v) (hvq : v ≤ q) :
    Pointed c (N*q) (OddSieve.extend co X Y) (fun d a => push (H d a) q v) := by
  intro ι S i hi f t d
  unfold excess push
  rw [sum_extend co hx hy]
  have hb (x : ℕ) := compress_row co hn hq S f x (t+1) (Y x) (hy x)
  simp_rw [hv] at hb
  refine le_trans (sum_le_sum fun x _ => hb x) ?_
  rw [sum_comm]
  refine sum_le_sum fun z hz => ?_
  have h1 := one_active ((mem_range.mp hz).trans_le hvq)
  simpa only [card_product, excess, sides_slice] using
    dom (S ×ˢ active q z) (i,1) (mem_product.mpr ⟨hi,h1⟩) (slice f) t d

theorem Pointed.charge (dom : Pointed c N X H) (hn : N ≠ 0)
    (q t : ℕ) (drop : Bool) (r : ℕ → ℕ) :
    OddSieve.charge N q X r t ≤ budget q * peak H t drop := by
  unfold OddSieve.charge budget
  rw [sum_mul]
  refine sum_le_sum fun b _ => Nat.mul_le_mul_left _ ?_
  let f := fun (_ : ℕ) (a : ℕ) => r (a*b)
  have hd := dom {0} 0 (mem_singleton_self _) f t drop
  rw [card_singleton] at hd
  refine le_trans ?_ (hd.trans (le_sup (f := fun a => H drop a 1 t) (mem_univ _)))
  refine sum_le_sum fun x _ => ?_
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

/-- The initial split may depend on the given assignment of residues. -/
def Retained (r : ℕ → ℕ) (N G : ℕ) (H : Anchored h) : Prop :=
  N ≠ 0 ∧ ∃ c, ∃ X ⊆ range N, Pointed c N X H ∧ G ≤ (live N X r).card

theorem Retained.step (cert : Retained r N G H) (co : N.Coprime q) (hq : q ≠ 0)
    (ht : (t+1)*budget q ≤ q) (d : Bool) :
    Retained r (N*q) (G * keep q t - budget q * peak H t d)
      (fun b a => push (H b a) q (keep q t)) := by
  obtain ⟨hn,c,X,hx,dom,hg⟩ := cert
  obtain ⟨Y,hy,hv,hp,hb⟩ := choose_fibres N X r ht
  refine ⟨mul_ne_zero hn hq, c, extend co X Y, extend_subset co hn hq _ _,
    dom.extend co hn hq hx hy hv (Nat.sub_le _ _), ?_⟩
  rw [Nat.sub_le_iff_le_add]
  exact (Nat.mul_le_mul_right _ hg).trans ((count_live co hn hq hx hy hv hp).trans
    (Nat.add_le_add_left (hb.trans (dom.charge hn q t d r)) _))

theorem Retained.missed (cert : Retained r N G H) : G ≤ (TowerGrid.missed N (divis N) r).card := by
  obtain ⟨_,_,_,_,_,hg⟩ := cert
  exact hg.trans (card_le_card inter_subset_right)

end OddSieve
