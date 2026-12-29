module

public import Erdos7.SieveLinear

@[expose] public section

/-! For fixed row count, the linear test has a convex deficit in the
two mark budgets. Check the four corners of the enclosing rectangle. -/

namespace OddSieve
open Finset

structure MidSide (A B C : SideData) : Prop where
  rowsL : B.rows = A.rows
  rowsR : C.rows = A.rows
  depthL : B.depth = A.depth
  depthR : C.depth = A.depth
  width : A.width + A.width = B.width + C.width
  weight : A.weight + A.weight = B.weight + C.weight

variable {A B C : SideData} {P Q R : Profile} {n e x i j u v a b : ℕ}

private theorem mul_mid {s t u : ℕ} (h : s+s = t+u) (z : ℕ) : z*s+z*s = z*t+z*u := by
  rw [← mul_add,← mul_add,h]

theorem MidSide.cap (h : MidSide A B C) (k : ℕ) :
    A.cap k + A.cap k ≤ B.cap k + C.cap k := by
  have hw := mul_mid h.width (min A.rows k)
  have he := mul_mid h.weight (min A.rows k + A.depth - A.rows)
  simp only [SideData.cap,h.rowsL,h.rowsR,h.depthL,h.depthR]
  omega

theorem MidSide.total (h : MidSide A B C) :
    A.rows*A.width + A.rows*A.width = B.rows*B.width + C.rows*C.width := by
  rw [h.rowsL,h.rowsR]
  exact mul_mid h.width _

private theorem ceiling_mid (hl : MidSide P.l Q.l R.l) (hr : MidSide P.r Q.r R.r) (h s : ℕ) :
    P.ceiling h s + P.ceiling h s ≤ Q.ceiling h s + R.ceiling h s := by
  unfold Profile.ceiling
  split
  · have := hl.cap (3^h)
    have := hr.cap (3^h)
    omega
  · have := hl.cap (3^h / 3^s)
    have := hr.cap (3^h / 3^s)
    omega

theorem cost_mid (hl : MidSide P.l Q.l R.l) (hr : MidSide P.r Q.r R.r)
    (axes : List Axis) (h e : ℕ) :
    linearCost axes h e P + linearCost axes h e P ≤ linearCost axes h e Q + linearCost axes h e R := by
  have hf : Q.flat = P.flat := by simp only [Profile.flat,SideData.flat,hl.rowsL,hr.rowsL]
  have hg : R.flat = P.flat := by simp only [Profile.flat,SideData.flat,hl.rowsR,hr.rowsR]
  unfold linearCost
  rw [hf,hg,add_add_add_comm,add_add_add_comm (dot _ (Q.ceiling h) _)]
  apply Nat.add_le_add_right
  simp only [dot_eq,← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  rw [← add_mul,← add_mul]
  exact Nat.mul_le_mul_right _ (ceiling_mid hl hr h s)

def available (n e : ℕ) (P : Profile) :=
  rowCount n * 5^e + P.l.rows * P.l.width + P.r.rows * P.r.width

def reserved (n e : ℕ) := (3^n + geom 3 n) * geom 5 (e+1)

def deficit (n e : ℕ) (axes : List Axis) (N : ℕ) (P : Profile) :=
  N+1 + 5000000 * (reserved n e * volume axes + linearCost axes (n+2) e P) -
    5000000 * (available n e P * volume axes)

theorem deficit_mid (hl : MidSide P.l Q.l R.l) (hr : MidSide P.r Q.r R.r)
    (n e : ℕ) (axes : List Axis) (N : ℕ) :
    deficit n e axes N P + deficit n e axes N P ≤ deficit n e axes N Q + deficit n e axes N R := by
  have ht : available n e P + available n e P = available n e Q + available n e R := by
    have := hl.total
    have := hr.total
    unfold available
    omega
  have he := congrArg (fun z => z * volume axes) ht
  rw [add_mul,add_mul] at he
  have hc := cost_mid hl hr axes (n+2) e
  unfold deficit
  omega

def markProfile (n e x i j : ℕ) := layoutOf n e ⟨x,5^e+i,j⟩

theorem marks_mid (n e x : ℕ) (hi : i+i = u+a) (hj : j+j = v+b)
    (hu : u ≤ geom 5 e) (ha : a ≤ geom 5 e) (hv : v ≤ geom 5 (e+1)) (hb : b ≤ geom 5 (e+1)) :
    MidSide (markProfile n e x i j).l (markProfile n e x u v).l (markProfile n e x a b).l ∧
    MidSide (markProfile n e x i j).r (markProfile n e x u v).r (markProfile n e x a b).r := by
  have hw : 5^e + geom 5 e ≤ topWidth e := by
    have := geom_five e
    rw [topWidth,geom,pow_succ]; omega
  rw [geom] at hv hb
  have right (z : ℕ) (hz : z ≤ geom 5 e) : topWidth e - (geom 5 e - z) =
      topWidth e - geom 5 e + z := by
    have hle : geom 5 e ≤ topWidth e := (Nat.le_add_left _ _).trans hw
    have hh := Nat.sub_add_cancel ((Nat.sub_le (geom 5 e) z).trans hle)
    have he : (topWidth e - geom 5 e + z) + (geom 5 e - z) = topWidth e := by
      rw [add_assoc,Nat.add_sub_of_le hz,Nat.sub_add_cancel hle]
    exact Nat.add_right_cancel (hh.trans he.symm)
  refine ⟨⟨rfl,rfl,rfl,rfl,?_,hj⟩,⟨rfl,rfl,rfl,rfl,?_,?_⟩⟩ <;>
    simp only [markProfile,layoutOf,Triple.profile,geom,Nat.add_sub_add_left]
  · omega
  · rw [right i (by omega),right u hu,right a ha]; omega
  · omega

private theorem zero_interval (f : ℕ → ℕ) (k : ℕ) (hl : f 0 = 0) (hr : f k = 0)
    (mid : ∀ z, 0 < z → z < k → f z + f z ≤ f (z-1) + f (z+1)) : ∀ z ≤ k, f z = 0 := by
  obtain ⟨m,hm,hmax⟩ := grid_attains k (fun _ : Fin 0 => 0) f (fun z h1 h2 _ => mid z h1 h2)
  have hem : m = 0 ∨ m = k := by simpa [grid] using hm
  have hm0 : f m = 0 := hem.elim (fun he => he.symm ▸ hl) (fun he => he.symm ▸ hr)
  intro z hz
  exact Nat.eq_zero_of_le_zero ((hmax z hz).trans hm0.le)

def corners (n e : ℕ) (axes : List Axis) (N x : ℕ) : Bool :=
  [0,geom 5 e].all fun i => [0,geom 5 (e+1)].all fun j =>
    deficit n e axes N (markProfile n e x i j) == 0

theorem corners_sound {axes : List Axis} {N : ℕ} (hc : corners n e axes N x = true)
    (hi : i ≤ geom 5 e) (hj : j ≤ geom 5 (e+1)) :
    deficit n e axes N (markProfile n e x i j) = 0 := by
  let f := fun i j => deficit n e axes N (markProfile n e x i j)
  have edge (a : ℕ) (ha : a ∈ [0,geom 5 e]) : f a j = 0 := by
    have ht := List.all_eq_true.mp hc a ha
    have hz : a ≤ geom 5 e := by simp at ha; omega
    refine zero_interval (f a) (geom 5 (e+1)) (beq_iff_eq.mp (List.all_eq_true.mp ht _ (by simp)))
      (beq_iff_eq.mp (List.all_eq_true.mp ht _ (by simp))) ?_ j hj
    intro z h1 h2
    have hm := marks_mid (i := a) (j := z) (v := z-1) (b := z+1) n e x rfl (by omega)
      hz hz (by omega) h2
    exact deficit_mid hm.1 hm.2 n e axes N
  refine zero_interval (fun z => f z j) (geom 5 e) (edge _ (by simp)) (edge _ (by simp)) ?_ i hi
  intro z h1 h2
  have hm := marks_mid (i := z) (j := j) (u := z-1) (a := z+1) n e x (by omega) rfl
    (by omega) h2 hj hj
  exact deficit_mid hm.1 hm.2 n e axes N

theorem initial_available (n e : ℕ) (T : Triple) (hj : T.second ≤ geom 5 (e+1)) :
    available n e (layoutOf n e T) ≤ initialLive n e T + reserved n e := by
  have he : 3^n * (geom 5 (e+1) - T.second) + 3^n * T.second = 3^n * geom 5 (e+1) := by
    rw [← mul_add,Nat.sub_add_cancel hj]
  simp only [available,initialLive,reserved,layoutOf,Triple.profile,SideData.area,add_mul]
  omega

def cornerCheck (n e : ℕ) (axes : List Axis) (N : ℕ) : Bool :=
  let R := 3^(n+1)
  tailOK axes (3^(n+2) * 5^(e+1)) N &&
    ((List.range (R+1)).filter fun x => decide (rowCount n - R ≤ x)).all (corners n e axes N)

theorem linearTrial_of_corners {axes : List Axis} {N : ℕ} {T : Triple}
    (hf : Feasible (rowCount n) (3^(n+1)) (5^(e+1)) (5^e) T)
    (hs : corners n e axes N T.rows = true) : linearTrial n e axes N T = true := by
  obtain ⟨_,_,hw,⟨D,hd,he⟩,⟨E,hE,hj⟩⟩ := hf
  have hi := cost_le hd
  have hj' := cost_le hE
  rw [he,budget_pow (by decide : Nat.Prime 5),geom] at hi
  rw [hj,budget_pow (by decide : Nat.Prime 5)] at hj'
  have hz := corners_sound hs (i := T.first-5^e) (by omega) hj'
  rw [markProfile,Nat.add_sub_of_le hw,show (Triple.mk T.rows T.first T.second) = T from rfl] at hz
  have hv := Nat.mul_le_mul_right (volume axes) (initial_available n e T hj')
  rw [add_mul] at hv
  rw [deficit] at hz
  rw [linearTrial,decide_eq_true_eq]
  omega

theorem cornerCheck_sound {axes : List Axis} {N : ℕ} (hc : cornerCheck n e axes N = true)
    (r : ℕ → ℕ) : N < 5000000 * (TowerGrid.missed N (divis N) r).card := by
  obtain ⟨T,hf,hr⟩ := initial_split n e r
  obtain ⟨hok,ht⟩ := Bool.and_eq_true_iff.mp hc
  have hs := List.all_eq_true.mp ht T.rows (List.mem_filter.mpr
    ⟨List.mem_range.mpr (Nat.lt_succ_of_le hf.2.1),decide_eq_true hf.1⟩)
  exact linearTrial_sound hr hok (linearTrial_of_corners hf hs)

end OddSieve
