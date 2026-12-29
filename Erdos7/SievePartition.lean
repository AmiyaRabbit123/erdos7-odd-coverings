module

public import Erdos7.SieveMarks

@[expose] public section

/-! The side hit by 15 is named left. If that residue was already excluded
modulo 3, assigning it to the left is harmless. -/

namespace OddSieve
open Finset

variable {h q L W : ℕ} {M U : Finset ℕ} {r : ℕ → ℕ}

structure Triple where
  rows : ℕ
  first : ℕ
  second : ℕ

def Feasible (u R q W : ℕ) (T : Triple) :=
  u - R ≤ T.rows ∧ T.rows ≤ R ∧ W ≤ T.first ∧
  (∃ D ⊆ divis q, cost q D = T.first) ∧ (∃ E ⊆ divis q, cost q E = T.second)

structure Layout (B : Split h) (T : Triple) (u width L b : ℕ) : Prop where
  left : B.l.rows.card = T.rows
  right : B.r.rows.card = u - T.rows
  widthL : B.l.width = width - T.first
  widthR : B.r.width = width - (b - T.first)
  depthL : B.l.L = L
  depthR : B.r.L = L
  lossL : ∑ i ∈ B.l.marks, B.l.w i = T.second
  lossR : ∑ i ∈ B.r.marks, B.r.w i = b - T.second

private theorem split_rows (inside : M ⊆ range (3^h)) (hd : 3 ∣ 3^h)
    (hp : ∀ x ∈ M, x % 3 ≠ r 3 % 3) :
    ∃ c k : ℕ, k ≠ c ∧ r 15 % 3 ≠ k ∧ ∃ A D : Finset ℕ, A ∪ D = M ∧
      (∀ x ∈ A, x % 3 = c) ∧ (∀ x ∈ D, x % 3 = k) ∧
      A.card + D.card = M.card ∧ A.card ≤ 3^h / 3 ∧ D.card ≤ 3^h / 3 := by
  let c := if r 15 % 3 = r 3 % 3 then (r 3 % 3 + 1) % 3 else r 15 % 3
  let k := 3 - r 3 % 3 - c
  have hc : c < 3 ∧ c ≠ r 3 % 3 ∧ (r 15 % 3 = c ∨ r 15 % 3 = r 3 % 3) := by
    unfold c
    split <;> omega
  have hk : k < 3 ∧ k ≠ c ∧ r 15 % 3 ≠ k := by unfold k; omega
  let side := fun b => M.filter fun x => x % 3 = b
  have bound (b : ℕ) : (side b).card ≤ 3^h / 3 :=
    (card_le_card (filter_subset_filter _ inside)).trans (card_filter_mod_le _ _ b hd)
  have he : side c ∪ side k = M := by
    ext x
    simp only [side, mem_union, mem_filter]
    refine ⟨fun h => h.elim And.left And.left, fun hx => ?_⟩
    have := hp x hx
    by_cases he : x % 3 = c
    · exact Or.inl ⟨hx,he⟩
    · exact Or.inr ⟨hx,by unfold k; omega⟩
  have dis : Disjoint (side c) (side k) := disjoint_left.mpr fun _ ha hb =>
    hk.2.1 ((mem_filter.mp hb).2.symm.trans (mem_filter.mp ha).2)
  exact ⟨c,k,hk.2.1,hk.2.2,side c,side k,he,fun _ h => (mem_filter.mp h).2,
    fun _ h => (mem_filter.mp h).2,by rw [← card_union_of_disjoint dis,he],bound c,bound k⟩

private theorem allocate {A D : Finset ℕ} {c k a : ℕ} (r : ℕ → ℕ) (q : ℕ)
    (hne : k ≠ c) (ha : ∀ x ∈ A, x % 3 = c) (hd : ∀ x ∈ D, x % 3 = k) (h3 : 3 ∣ a) :
    ∃ I J : Finset ℕ, I ⊆ divis q ∧ J ⊆ divis q ∧ cost q I + cost q J = budget q ∧
      Assigned q r A I a ∧ Assigned q r D J a ∧
      (∀ b ∈ divis q, r (a*b) % 3 ≠ k → b ∈ I) := by
  let P := fun b => r (a*b) % 3 ≠ k
  refine ⟨(divis q).filter P,(divis q).filter (fun b => ¬P b),filter_subset _ _,filter_subset _ _,
    sum_filter_add_sum_filter_not _ P _,?_,?_,fun b hb he => mem_filter.mpr ⟨hb,he⟩⟩
  · intro x hx b hb he
    have hm : x % 3 = r (a*b) % 3 := Nat.ModEq.of_dvd h3 (show x ≡ r (a*b) [MOD a] from he)
    exact mem_filter.mpr ⟨hb,fun hh => hne (hh.symm.trans (hm.symm.trans (ha x hx)))⟩
  · intro x hx b hb he
    have hm : x % 3 = r (a*b) % 3 := Nat.ModEq.of_dvd h3 (show x ≡ r (a*b) [MOD a] from he)
    exact mem_filter.mpr ⟨hb,fun hh => hh (hm.symm.trans (hd x hx))⟩

theorem mark_both (inside : M ⊆ range (3^h)) (hd : 9 ∣ 3^h) (hl : 3^h / 9 = L)
    (hm : L + 3^h / 3 ≤ M.card) (hp : ∀ x ∈ M, x % 3 ≠ r 3 % 3)
    (room : W + 2 * budget q ≤ U.card) (h5 : 5 ∈ divis q) (hw : q / 5 = W) :
    ∃ T : Triple, Feasible M.card (3^h / 3) q W T ∧ ∃ B : Split h, B.rows = M ∧
      Layout B T M.card (U.card-W) L (budget q) ∧ ∃ Y : ℕ → Finset ℕ,
        (∀ x, Y x ⊆ U) ∧ (∀ x ∈ B.l.rows, (Y x).card = W + B.l.length x) ∧
        (∀ x ∈ B.r.rows, (Y x).card = W + B.r.length x) ∧ ∀ x ∈ M, Protects q r x (Y x) := by
  obtain ⟨c,k,hne,h15,A,D,hunion,ha,hk,hcard,hla,hld⟩ :=
    split_rows inside (dvd_trans (by decide : 3 ∣ 9) hd) hp
  obtain ⟨I,I',hi,hi',hii,hai,hdi,hfix⟩ := allocate r q hne ha hk (dvd_refl 3)
  obtain ⟨J,J',hj,hj',hjj,haj,hdj,_⟩ := allocate r q hne ha hk (by decide : 3 ∣ 9)
  have hfirst : W ≤ cost q I := by
    have hh := hfix 5 h5 h15
    rw [← hw,cost,← sum_erase_add _ _ hh]
    exact Nat.le_add_left _ _
  rw [← hunion] at inside
  obtain ⟨l,ml,Yl,hyl,hsl,hpl⟩ := mark_side (union_subset_iff.mp inside).1 hd hl (by omega)
    room hi hj hai haj
  obtain ⟨s,ms,Ys,hys,hss,hps⟩ := mark_side (union_subset_iff.mp inside).2 hd hl (by omega)
    room hi' hj' hdi hdj
  let B : Split h := ⟨l,s,c,by rw [ml.rows]; exact ha,by
    rw [ms.rows]; exact fun x hx => (hk x hx).symm ▸ hne⟩
  let Y := fun x => if x % 3 = c then Yl x else Ys x
  have ye (x : ℕ) (hx : x ∈ A) : Y x = Yl x := by simp [Y, ha x hx]
  have yd (x : ℕ) (hx : x ∈ D) : Y x = Ys x := by simp [Y, hk x hx, hne]
  refine ⟨⟨A.card,cost q I,cost q J⟩,⟨by dsimp; omega,hla,hfirst,⟨I,hi,rfl⟩,⟨J,hj,rfl⟩⟩,
    B,?_,?_,Y,?_,?_,?_,?_⟩
  · change l.rows ∪ s.rows = M
    rw [ml.rows,ms.rows,hunion]
  · refine ⟨congrArg card ml.rows,?_,ml.width,?_,ml.depth,ms.depth,ml.weight,?_⟩
    · change s.rows.card = M.card - A.card
      rw [ms.rows]; omega
    · rw [show budget q - cost q I = cost q I' by omega]
      exact ms.width
    · rw [show budget q - cost q J = cost q J' by omega]
      exact ms.weight
  · intro x; unfold Y; split <;> [exact hyl x; exact hys x]
  · intro x hx
    rw [ye x (ml.rows ▸ (show x ∈ l.rows from hx))]
    exact hsl x
  · intro x hx
    rw [yd x (ms.rows ▸ (show x ∈ s.rows from hx))]
    exact hss x
  · intro x hx
    rw [← hunion,mem_union] at hx
    rcases hx with hx | hx
    · rw [ye x hx]; exact hpl x hx
    · rw [yd x hx]; exact hps x hx

end OddSieve
