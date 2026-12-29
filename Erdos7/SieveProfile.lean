module

public import Erdos7.SieveDeep

@[expose] public section

/-! Forget the identities of rows and masks. Only a triple of numbers
is needed to initialize the quantitative two-level test. -/

namespace OddSieve
open Finset

structure SideData where
  rows : ℕ
  width : ℕ
  depth : ℕ
  weight : ℕ
  deriving DecidableEq

def SideData.area (A : SideData) := A.rows * A.width - A.depth * A.weight
def SideData.cap (A : SideData) (k : ℕ) :=
  let x := min A.rows k
  x * A.width - (x + A.depth - A.rows) * A.weight

def SideData.flat (A : SideData) : SideData := ⟨A.rows,1,0,0⟩

structure Profile where
  l : SideData
  r : SideData

def Profile.flat (P : Profile) : Profile := ⟨P.l.flat,P.r.flat⟩

def Profile.shape (P : Profile) (h m : ℕ) : Shape (Fin h) where
  l := P.l.cap (3^h)
  r := P.r.cap (3^h)
  left s := P.l.cap (3^h / ternary s)
  right s := P.r.cap (3^h / ternary s)
  free := m-1

def Profile.price (P : Profile) (h : ℕ) : Anchored h := fun d a m t =>
  gridBest (P.shape h m) a d t

def Profile.rootPrice (P : Profile) (h e : ℕ) : Anchored h := fun d a m t =>
  P.price h d a m t + foldBands 5 e (5^e) 1 (fun j => P.flat.price h d a (m*j) t)

variable {h : ℕ}

def Branch.data (B : Branch h) : SideData :=
  ⟨B.rows.card,B.width,B.L,∑ i ∈ B.marks, B.w i⟩

def Split.profile (B : Split h) : Profile := ⟨B.l.data,B.r.data⟩

theorem Split.price_profile (B : Split h) (e : ℕ) :
    B.rootPrice e = B.profile.rootPrice h e := by
  have he : B.flat.profile = B.profile.flat := by
    simp [flat,profile,Branch.data,Branch.unitWidth,Profile.flat,SideData.flat]
  have hp (C : Split h) : C.price = C.profile.price h := rfl
  unfold Split.rootPrice Profile.rootPrice
  rw [hp,hp,he]

def Triple.profile (T : Triple) (u width L b : ℕ) : Profile :=
  ⟨⟨T.rows,width-T.first,L,T.second⟩,⟨u-T.rows,width-(b-T.first),L,b-T.second⟩⟩

theorem Layout.profile {B : Split h} {T : Triple} {u width L b : ℕ} (hl : Layout B T u width L b) :
    B.profile = T.profile u width L b := by
  simp only [Split.profile, Branch.data, Triple.profile, hl.left, hl.right, hl.widthL,
    hl.widthR, hl.depthL, hl.depthR, hl.lossL, hl.lossR]

theorem geom_three (n : ℕ) : 2 * geom 3 n + 1 = 3^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [geom,pow_succ]; omega

theorem geom_five (n : ℕ) : 4 * geom 5 n + 1 = 5^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [geom,pow_succ]; omega

/-- We use exponents n+2 and e+1 so that the two required ternary depths
and the first quinary depth are always present. -/
def rowCount (n : ℕ) := 3^(n+2) - geom 3 (n+2)
def topWidth (e : ℕ) := 5^(e+1) - geom 5 (e+1) - 5^e
def layoutOf (n e : ℕ) (T : Triple) := T.profile (rowCount n) (topWidth e) (3^n) (geom 5 (e+1))
def initialLive (n e : ℕ) (T : Triple) :=
  let P := layoutOf n e T
  rowCount n * 5^e + P.l.area + P.r.area - geom 3 n * geom 5 (e+1)

def template (n e : ℕ) (T : Triple) := (layoutOf n e T).rootPrice (n+2) e

theorem initial_split (n e : ℕ) (r : ℕ → ℕ) :
    ∃ T, Feasible (rowCount n) (3^(n+1)) (5^(e+1)) (5^e) T ∧
      Retained r (3^(n+2) * 5^(e+1)) (initialLive n e T) (template n e T) := by
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have hn : (3:ℕ)^(n+2) ≠ 0 := pow_ne_zero _ h3.ne_zero
  have hq : (5:ℕ)^(e+1) ≠ 0 := pow_ne_zero _ h5.ne_zero
  have hc := (show Nat.Coprime 3 5 by decide).pow (n+2) (e+1)
  have hd3 : 3 ∈ divis (3^(n+2)) := mem_erase.mpr ⟨by decide,Nat.mem_divisors.mpr
    ⟨dvd_pow_self _ (by omega),hn⟩⟩
  have hd9 : 9 ∣ 3^(n+2) := Nat.pow_dvd_pow 3 (show 2 ≤ n+2 by omega)
  have hd9' : 9 ∈ divis (3^(n+2)) := mem_erase.mpr ⟨by decide,Nat.mem_divisors.mpr ⟨hd9,hn⟩⟩
  have hd5 : 5 ∈ divis (5^(e+1)) := mem_erase.mpr ⟨by decide,Nat.mem_divisors.mpr
    ⟨dvd_pow_self _ (by omega),hq⟩⟩
  have div3 : 3^(n+2) / 3 = 3^(n+1) := by rw [pow_succ', Nat.mul_div_cancel_left _ h3.pos]
  have div9 : 3^(n+2) / 9 = 3^n := by
    rw [pow_add, mul_comm, show (3:ℕ)^2 = 9 by decide, Nat.mul_div_cancel_left _ (by decide)]
  have div5 : 5^(e+1) / 5 = 5^e := by rw [pow_succ', Nat.mul_div_cancel_left _ h5.pos]
  have g3 := geom_three (n+2)
  have g5 := geom_five (e+1)
  obtain ⟨M,hm,ms,mp⟩ := pure_choice r (show budget (3^(n+2)) ≤ 3^(n+2) by
    rw [budget_pow h3]; omega)
  obtain ⟨U,hu,us,up⟩ := pure_choice r (show budget (5^(e+1)) ≤ 5^(e+1) by
    rw [budget_pow h5]; omega)
  have hrow : 3^n + 3^(n+2) / 3 ≤ M.card := by
    rw [div3,ms,budget_pow h3]
    rw [pow_succ,pow_succ] at g3
    rw [pow_succ,pow_succ]
    omega
  have room : 5^e + 2 * budget (5^(e+1)) ≤ U.card := by
    rw [us,budget_pow h5]
    rw [pow_succ] at g5 ⊢
    omega
  have miss (x : ℕ) (hx : x ∈ M) : x % 3 ≠ r 3 % 3 := fun he =>
    disjoint_left.mp (mp 3 hd3) hx (mem_filter.mpr ⟨hm hx,he⟩)
  obtain ⟨T,ht,B,hB,lay,Y,hy,hl,hr,hp⟩ := mark_both hm hd9 div9 hrow miss room hd5 div5
  have cert := B.retained hc (fun x => (hy x).trans hu) hl hr (by rw [hB]; exact mp)
    (fun x b hb => (up b hb).mono_left (hy x)) (by rw [hB]; exact hp)
  rw [budget_pow h3] at ms
  rw [budget_pow h5] at us
  rw [ms,div3] at ht
  rw [ms,us,budget_pow h5] at lay
  have he : B.profile = layoutOf n e T := lay.profile
  have deep3 : cost (3^(n+2)) (deep (3^(n+2))) = geom 3 n := by
    rw [deep_cost hd3 hd9',div3,div9,budget_pow h3,geom,geom]
    omega
  rw [hB, ms, deep3, budget_pow h5, B.price_profile, Branch.area, Branch.area] at cert
  refine ⟨T,ht,?_⟩
  unfold template initialLive
  rw [← he]
  exact cert

end OddSieve
