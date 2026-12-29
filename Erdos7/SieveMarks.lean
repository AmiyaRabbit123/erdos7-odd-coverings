module

public import Erdos7.SieveRoots

@[expose] public section

/-! Realizing one side of the first two mixed levels. Depth-one marks
apply throughout the side. Depth-two masks have a prescribed cardinality
even when the corresponding ternary congruence meets fewer rows. -/

namespace OddSieve
open Finset

variable {h q W L : ℕ} {M U D E : Finset ℕ} {r : ℕ → ℕ}

def cost (q : ℕ) (D : Finset ℕ) := ∑ b ∈ D, q / b

theorem cost_le (hd : D ⊆ divis q) : cost q D ≤ budget q := sum_le_sum_of_subset hd

def Protects (q : ℕ) (r : ℕ → ℕ) (x : ℕ) (Y : Finset ℕ) :=
  ∀ a, a = 3 ∨ a = 9 → ∀ b ∈ divis q, x % a = r (a*b) % a →
    Disjoint Y (band q b (r (a*b)))

def Assigned (q : ℕ) (r : ℕ → ℕ) (M D : Finset ℕ) (a : ℕ) :=
  ∀ x ∈ M, ∀ b ∈ divis q, x % a = r (a*b) % a → b ∈ D

private theorem trim (U : Finset ℕ) (r : ℕ → ℕ) (a : ℕ) (hd : D ⊆ divis q)
    (room : cost q D ≤ U.card) :
    ∃ Y ⊆ U, Y.card = U.card - cost q D ∧ ∀ b ∈ D, Disjoint Y (band q b (r (a*b))) := by
  obtain ⟨Y,hy,hc,hb⟩ := pad_deletions U D (fun b => U ∩ band q b (r (a*b)))
    (fun b => q / b) (fun _ _ => inter_subset_left) (fun b h =>
      (card_le_card inter_subset_right).trans (band_le
        (Nat.mem_divisors.mp (mem_erase.mp (hd h)).2).1 _)) room
  exact ⟨Y,hy,hc,fun b h => disjoint_left.mpr fun _ hz hw =>
    disjoint_left.mp (hb b h) hz (mem_inter.mpr ⟨hy hz,hw⟩)⟩

private theorem masks (inside : M ⊆ range (3^h)) (r : ℕ → ℕ)
    (hd : 9 ∣ 3^h) (hl : 3^h / 9 = L) (hm : L ≤ M.card) :
    ∃ mask : ℕ → Finset ℕ, (∀ b, mask b ⊆ M) ∧ (∀ b, (mask b).card = L) ∧
      ∀ b, ∀ x ∈ M, x % 9 = r (9*b) % 9 → x ∈ mask b := by
  have step (b : ℕ) : ∃ A ⊆ M, A.card = L ∧ ∀ x ∈ M, x % 9 = r (9*b) % 9 → x ∈ A := by
    let P := fun x => x % 9 = r (9*b) % 9
    have hb : (M.filter P).card ≤ L := (card_le_card (filter_subset_filter P inside)).trans
      ((card_filter_mod_le _ _ _ hd).trans hl.le)
    obtain ⟨A,ha,hs,he⟩ := exists_subsuperset_card_eq (filter_subset P M) hb hm
    exact ⟨A,hs,he,fun x hx hh => ha (mem_filter.mpr ⟨hx,hh⟩)⟩
  choose mask hs he ha using step
  exact ⟨mask,hs,he,ha⟩

structure Marked (B : Branch h) (M : Finset ℕ) (W L I J : ℕ) : Prop where
  rows : B.rows = M
  width : B.width = W - I
  depth : B.L = L
  weight : ∑ i ∈ B.marks, B.w i = J

theorem mark_side (inside : M ⊆ range (3^h)) (hd : 9 ∣ 3^h) (hl : 3^h / 9 = L)
    (hm : L ≤ M.card) (room : W + 2 * budget q ≤ U.card)
    (hd1 : D ⊆ divis q) (hd2 : E ⊆ divis q)
    (ha1 : Assigned q r M D 3) (ha2 : Assigned q r M E 9) :
    ∃ B : Branch h, Marked B M (U.card-W) L (cost q D) (cost q E) ∧
      ∃ Y : ℕ → Finset ℕ, (∀ x, Y x ⊆ U) ∧ (∀ x, (Y x).card = W + B.length x) ∧
        ∀ x ∈ M, Protects q r x (Y x) := by
  obtain ⟨mask,hm1,hm2,hit⟩ := masks inside r hd hl hm
  have hdle := cost_le hd1
  have hele := cost_le hd2
  let B : Branch h := ⟨M,inside,U.card-W-cost q D,L,E,mask,fun b => q/b,
    fun b _ => hm1 b,fun b _ => hm2 b,show cost q E ≤ U.card-W-cost q D by omega⟩
  obtain ⟨V,hv,hs,hv1⟩ := trim U r 3 hd1 (by omega)
  let Z := fun x => E.filter fun b => x ∈ mask b
  have hz (x : ℕ) : Z x ⊆ divis q := (filter_subset _ E).trans hd2
  have small (x : ℕ) : cost q (Z x) ≤ V.card := by have := cost_le (hz x); omega
  choose Y hy hc hy2 using fun x => trim V r 9 (hz x) (small x)
  refine ⟨B,⟨rfl,rfl,rfl,rfl⟩,Y,fun x => (hy x).trans hv,fun x => ?_,fun x hx a ha b hb he => ?_⟩
  · have heq : B.length x = U.card-W-cost q D-cost q (Z x) := by
      simp only [B, Branch.length, rowLoss, Z, cost, sum_filter]
    have := cost_le (hz x)
    rw [hc,heq]
    omega
  · rcases ha with rfl | rfl
    · exact (hv1 b (ha1 x hx b hb he)).mono_left (hy x)
    · exact hy2 x b (mem_filter.mpr ⟨ha2 x hx b hb he, hit b x hx he⟩)

end OddSieve
