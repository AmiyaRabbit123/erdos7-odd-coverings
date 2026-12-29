module

public import Erdos7.SieveSpread

@[expose] public section

/-! A fixed-assignment version of the trimmed sieve. A common first
anchor saves mass at threshold two, including for multiple copies. -/

namespace OddSieve.Fused
open Finset

variable {N G B h c : ℕ} {r : ℕ → ℕ} {X : Finset ℕ} {H : Anchored h}

def localCert (r : ℕ → ℕ) (s : State) : Prop :=
  s.ok = true → s.N ≠ 0 ∧ ∃ X ⊆ range s.N, Dominates s.N X s.H ∧ s.G ≤ (live s.N X r).card

theorem local_step {s : State} (hc : localCert r s) (a : Axis × ℕ) :
    localCert r (trimUpdate s a) := by
  intro hok
  simp only [trimUpdate,update,Bool.and_eq_true,decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hs,hp⟩,co⟩,ht⟩ := hok
  obtain ⟨hn,X,hx,dom,hg⟩ := hc hs
  let q := a.1.p ^ a.1.e
  have hq := pow_ne_zero a.1.e hp.ne_zero
  rw [← budget_pow hp] at ht
  obtain ⟨Y,hy,hv,hpure,hbad⟩ := choose_fibres s.N X r ht
  let Z := extend co X Y
  have sub : Z ⊆ range (s.N*q) := extend_subset co hn hq _ _
  have d : Dominates (s.N*q) Z (push s.H q (keep q a.1.t)) := dom.extend co hn hq hx hy hv
  have hg' : s.G * keep q a.1.t - budget q * s.H 1 (a.1.t+1) ≤ (live (s.N*q) Z r).card := by
    rw [Nat.sub_le_iff_le_add]
    exact (Nat.mul_le_mul_right _ hg).trans ((count_live co hn hq hx hy hv hpure).trans
      (Nat.add_le_add_left (hbad.trans (charge_le dom hn q a.1.t r)) _))
  rw [push_pow hp (v := keep q a.1.t) (show keep q a.1.t ≤ q from Nat.sub_le _ _)] at d
  simp only [keep,q,budget_pow hp] at hg' d
  obtain ⟨V,hV,he⟩ := exists_subset_card_eq hg'
  have hvz : V ⊆ Z := hV.trans inter_subset_left
  refine ⟨mul_ne_zero hn hq,V,hvz.trans sub,?_,?_⟩
  · intro ι S f t
    let F := fun x => (matching (s.N*q) S f x).card
    let u := S.card * a.2
    calc
      _ ≤ ∑ x ∈ V, ((F x - max t u) + (u - t)) := by
        apply sum_le_sum
        intro x _
        change F x - t ≤ _
        omega
      _ = excess V F (max t u) + V.card * (u-t) := by simp [excess,sum_add_distrib]
      _ ≤ _ := by
        rw [he]
        exact Nat.add_le_add_right ((sum_le_sum_of_subset hvz).trans (d S f (max t u))) _
  · have hv' : V ⊆ live (s.N*q) V r := fun x hvx => mem_inter.mpr ⟨hvx,(mem_inter.mp (hV hvx)).2⟩
    exact he.ge.trans (card_le_card hv')

theorem local_run {s : State} (hc : localCert r s) (l : List (Axis × ℕ)) :
    localCert r (l.foldl trimUpdate s) := by
  induction l generalizing s with
  | nil => exact hc
  | cons a l ih => exact ih (local_step hc a)

theorem copied (dom : Pointed c N X H) (hb : peak H 1 false ≤ B)
    {ι : Type} (S : Finset ι) (f : ι → ℕ → ℕ) :
    excess X (fun x => (matching N S f x).card) (S.card*2) ≤ S.card * B := by
  classical
  let F (i : ι) (x : ℕ) := (matching N {i} f x).card
  have hF (x : ℕ) : (matching N S f x).card = ∑ i ∈ S, F i x := by
    simp only [matching,card_filter,sum_product,F,sum_singleton]
  have hsingle (i : ι) : excess X (F i) 2 ≤ B := by
    have ht := dom {i} i (mem_singleton_self _) f 1 false
    rw [card_singleton] at ht
    exact ht.trans ((le_sup (f := fun a => H false a 1 1) (mem_univ _)).trans hb)
  calc
    _ ≤ ∑ x ∈ X, ∑ i ∈ S, (F i x - 2) := by
      apply sum_le_sum
      intro x _
      dsimp only
      rw [hF,Nat.sub_le_iff_le_add,← smul_eq_mul,← sum_const,← sum_add_distrib]
      exact sum_le_sum fun i _ => by omega
    _ ≤ _ := by
      rw [sum_comm,← smul_eq_mul,← sum_const]
      exact sum_le_sum fun i _ => hsingle i

def capped (G B : ℕ) (D : Histogram) : Histogram := fun m t =>
  if t ≤ m*2 then m*B + G*(m*2-t) else D m (t-1)

theorem start {g : ℕ} {D : Histogram} (hr : Retained r N g H) (hg : G ≤ g)
    (hb : peak H 1 false ≤ B) (hd : ∀ a m t, H true a m t ≤ D m t) :
    localCert r ⟨N,G,capped G B D,true⟩ := by
  intro _
  obtain ⟨hn,c,X,hx,dom,hl⟩ := hr
  obtain ⟨Y,hy,he⟩ := exists_subset_card_eq (hg.trans hl)
  have hYX : Y ⊆ X := hy.trans inter_subset_left
  refine ⟨hn,Y,hYX.trans hx,?_,?_⟩
  · intro ι S f t
    change excess Y (fun x => (matching N S f x).card) t ≤ capped G B D S.card t
    unfold capped
    split
    · let F := fun x => (matching N S f x).card
      calc
        _ ≤ ∑ x ∈ Y, ((F x - S.card*2) + (S.card*2-t)) := by
          apply sum_le_sum
          intro x _
          change F x - t ≤ _
          omega
        _ = excess Y F (S.card*2) + G*(S.card*2-t) := by simp [excess,sum_add_distrib,he]
        _ ≤ _ := Nat.add_le_add_right ((sum_le_sum_of_subset hYX).trans (copied dom hb S f)) _
    · by_cases hs : S.Nonempty
      · obtain ⟨i,hi⟩ := hs
        have ht := dom S i hi f (t-1) true
        rw [Nat.sub_add_cancel (show 1 ≤ t by omega)] at ht
        exact (sum_le_sum_of_subset hYX).trans (ht.trans (hd _ _ _))
      · simp [not_nonempty_iff_eq_empty.mp hs,excess,matching]
  · have hsub : Y ⊆ live N Y r := fun x h => mem_inter.mpr ⟨h,(mem_inter.mp (hy h)).2⟩
    exact he.ge.trans (card_le_card hsub)

def top (s : ℕ) := (531441 / 3^s) * 214844
def bot (s : ℕ) := if s = 0 then 265721 else 531441 / 3^s
def major : Histogram := fun m t => dot 13 top (fun s => slope s m t) +
  dot 13 bot (fun s => lowerSlope 7 s m t)

def good (T : Triple) := 88574 ≤ T.rows ∧ T.rows ≤ 177147 ∧
  78125 ≤ T.first ∧ T.first ≤ 97656 ∧ T.second ≤ 97656

variable {T : Triple}

theorem shape_ok (hf : Feasible (rowCount 10) (3^11) (5^8) (5^7) T) : good T := by
  obtain ⟨hl,hu,hi,⟨D,hd,he⟩,⟨E,hE,hj⟩⟩ := hf
  have hb : budget (5^8) = 97656 := (budget_pow (show Nat.Prime 5 by decide) 8).trans (by decide)
  have h1 := (cost_le hd).trans_eq hb
  have h2 := (cost_le hE).trans_eq hb
  rw [he] at h1
  rw [hj] at h2
  exact ⟨hl,hu,hi,h1,h2⟩

theorem limits (ht : good T) (s : ℕ) :
    (layoutOf 10 7 T).ceiling 12 s ≤ top s ∧ (layoutOf 10 7 T).flat.ceiling 12 s ≤ bot s := by
  obtain ⟨hx,hx',hi,hi',hj⟩ := ht
  change (T.profile 265721 214844 59049 97656).ceiling 12 s ≤ top s ∧
    (T.profile 265721 214844 59049 97656).flat.ceiling 12 s ≤ bot s
  have left (k : ℕ) : min T.rows k * (214844-T.first) ≤ min T.rows k * 214844 :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have right (k : ℕ) : min (265721-T.rows) k * (214844-(97656-T.first)) ≤
      min (265721-T.rows) k * 214844 := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  by_cases hs : s = 0
  · subst s
    specialize left 531441
    specialize right 531441
    norm_num [Profile.ceiling,Triple.profile,Profile.flat,SideData.flat,SideData.cap,top,bot] at *
    omega
  · specialize left (531441/3^s)
    specialize right (531441/3^s)
    norm_num [Profile.ceiling,hs,Triple.profile,Profile.flat,SideData.flat,SideData.cap,top,bot] at *
    omega

theorem majorizes (ht : good T) (a : Fin 12 → Bool) (m t : ℕ) :
    template 10 7 T true a m t ≤ major m t := by
  refine ((layoutOf 10 7 T).majorizes 12 7 true a m t).trans ?_
  rw [major,dot_eq,dot_eq]
  exact Nat.add_le_add (sum_le_sum fun s _ => Nat.mul_le_mul_right _ (limits ht s).1)
    (sum_le_sum fun s _ => Nat.mul_le_mul_right _ (limits ht s).2)

def flatRest (s : ℕ) := if s = 1 then 0 else bot s
def topRest (s : ℕ) := if s = 2 ∨ s = 3 then 0 else top s
def rest := dot 13 topRest (fun s => slope s 1 1) + dot 13 flatRest (fun s => lowerSlope 7 s 1 1)

theorem fine_major (ht : good T) :
    let P := layoutOf 10 7 T
    P.majorant 12 7 1 1 ≤ rest + (P.ceiling 12 2 + P.ceiling 12 3) + P.flat.ceiling 12 1 * 175781 := by
  intro P
  have htop : columnSum 13 (P.ceiling 12) slope 1 1 ≤
      dot 13 topRest (fun s => slope s 1 1) + (P.ceiling 12 2 + P.ceiling 12 3) := by
    have he : (∑ s ∈ range 13, if s = 2 then P.ceiling 12 2 else 0) +
        (∑ s ∈ range 13, if s = 3 then P.ceiling 12 3 else 0) = P.ceiling 12 2 + P.ceiling 12 3 := by simp
    rw [← he,dot_eq,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro s _
    by_cases hs : s = 2 ∨ s = 3
    · rcases hs with rfl | rfl <;> norm_num [topRest,slope,spend]
    · simp only [topRest,ite_eq_right hs]
      exact (Nat.mul_le_mul_right _ (limits ht s).1).trans (Nat.le_add_right _ _)
  have hbot : columnSum 13 (P.flat.ceiling 12) (lowerSlope 7) 1 1 ≤
      dot 13 flatRest (fun s => lowerSlope 7 s 1 1) + P.flat.ceiling 12 1 * 175781 := by
    have he : (∑ s ∈ range 13, if s = 1 then P.flat.ceiling 12 1 * 175781 else 0) =
        P.flat.ceiling 12 1 * 175781 := by simp
    rw [← he,dot_eq,← sum_add_distrib]
    apply sum_le_sum
    intro s _
    by_cases hs : s = 1
    · subst s
      rw [show lowerSlope 7 1 1 1 = 175781 by decide]
      simp [flatRest]
    · simp only [flatRest,ite_eq_right hs,add_zero]
      exact Nat.mul_le_mul_right _ (limits ht s).2
  change columnSum 13 (P.ceiling 12) slope 1 1 + columnSum 13 (P.flat.ceiling 12) (lowerSlope 7) 1 1 ≤ _
  unfold rest
  omega

theorem rest_value : rest = 22873527168 := by decide +kernel

def heavy (T : Triple) := 265721-T.rows ≤ T.rows
instance (T : Triple) : Decidable (heavy T) := inferInstanceAs (Decidable (265721-T.rows ≤ T.rows))

theorem live_bound (ht : good T) :
    (if heavy T then 51898535156 else 56050417968) ≤ initialLive 10 7 T := by
  obtain ⟨hx,hx',hi,hi',hj⟩ := ht
  let y := 265721-T.rows
  let b := 97656-T.first
  have hsum : T.rows+y = 265721 := by unfold y; omega
  have hsum' : T.first+b = 97656 := by unfold b; omega
  have hy : y ≤ 177147 := by omega
  have hcost : T.rows*T.first + y*b ≤ (if heavy T then 177147*97656 else 265721*97656/2) := by
    split
    · have h := Nat.mul_le_mul_right T.first hx'
      have h' := Nat.mul_le_mul_right b hy
      have he := congrArg (177147 * ·) hsum'
      rw [mul_add] at he
      omega
    · rename_i hl
      have hxy : T.rows ≤ y := le_of_not_ge hl
      have h := Nat.mul_le_mul_right (T.first-b) hxy
      have h1 := Nat.mul_add T.rows T.first b
      have h2 := Nat.mul_add y T.first b
      rw [hsum'] at h1 h2
      rw [Nat.mul_sub T.rows T.first b,Nat.mul_sub y T.first b] at h
      have hb : b ≤ T.first := by omega
      have h3 := Nat.mul_le_mul_left T.rows hb
      have h4 := Nat.mul_le_mul_left y hb
      omega
  change _ ≤ 265721*78125 + (T.rows * (214844-T.first) - 59049*T.second) +
    (y * (214844-b) - 59049*(97656-T.second)) - 29524*97656
  rw [Nat.mul_sub T.rows, Nat.mul_sub y, Nat.mul_sub 59049]
  split at hcost <;> split <;> omega

theorem charge_bound (ht : good T) :
    peak (template 10 7 T) 1 false ≤ (if heavy T then 64873168946 else 70997196094) := by
  let P := layoutOf 10 7 T
  have hm : P.majorant 12 7 1 1 ≤ 22873527168 + (P.ceiling 12 2 + P.ceiling 12 3) +
      P.flat.ceiling 12 1 * 175781 := by rw [← rest_value]; exact fine_major ht
  have h2 : P.ceiling 12 2 ≤ 59049*214844 := (limits ht 2).1
  have h3 : P.ceiling 12 3 ≤ 19683*214844 := (limits ht 3).1
  have h1 : P.flat.ceiling 12 1 ≤ 177147 := (limits ht 1).2
  change peak (P.rootPrice 12 7) 1 false ≤ _
  split
  · rename_i hh
    unfold heavy at hh
    obtain ⟨hx,hx',hi,hi',hj⟩ := ht
    have hc : P.rightCap 12 3 ≤ P.leftCap 12 2 ∧
        P.leftCap 12 2 + P.leftCap 12 3 ≤ (59049+19683)*(214844-78125) ∧
        P.flat.ceiling 12 1 = T.rows ∧ P.flat.rightCap 12 1 = 265721-T.rows := by
      change let A := T.profile 265721 214844 59049 97656
             A.rightCap 12 3 ≤ A.leftCap 12 2 ∧
               A.leftCap 12 2 + A.leftCap 12 3 ≤ _ ∧ A.flat.ceiling 12 1 = _ ∧ A.flat.rightCap 12 1 = _
      norm_num [Profile.leftCap,Profile.rightCap,Profile.flat,Profile.ceiling,Triple.profile,
        SideData.flat,SideData.cap]
      simp only [min_eq_right (show 19683 ≤ 265721 - T.rows by omega),
        min_eq_right (show 59049 ≤ T.rows by omega),min_eq_right (show 19683 ≤ T.rows by omega),
        Nat.sub_eq_zero_of_le (show 59049 + 59049 ≤ T.rows by omega),
        Nat.sub_eq_zero_of_le (show 19683 + 59049 ≤ T.rows by omega),zero_mul]
      omega
    have h := P.peak_credit 9 7 hc.1
    rw [Profile.credit, Profile.topCredit,Profile.sideCredit] at h
    change peak (P.rootPrice 12 7) 1 false + min
      (P.ceiling 12 2 + P.ceiling 12 3 - (P.leftCap 12 2 + P.leftCap 12 3))
      (78125*(P.flat.ceiling 12 1 - P.flat.rightCap 12 1)) ≤ P.majorant 12 7 1 1 at h
    omega
  · have h : peak (P.rootPrice 12 7) 1 false ≤ P.majorant 12 7 1 1 :=
      Finset.sup_le fun a _ => P.majorizes 12 7 false a 1 1
    omega

def first : State := ⟨207594140625,51898535156,capped 51898535156 64873168946 major,true⟩
def second : State := ⟨207594140625,56050417968,capped 56050417968 70997196094 major,true⟩

theorem dichotomy (r : ℕ → ℕ) : localCert r first ∨ localCert r second := by
  obtain ⟨T,hf,hr⟩ := initial_split 10 7 r
  have ht := shape_ok hf
  have hs := start hr (live_bound ht) (charge_bound ht) (majorizes ht)
  by_cases h : heavy T
  · simp only [h,ite_true] at hs; exact Or.inl hs
  · simp only [h,ite_false] at hs; exact Or.inr hs

def tail : List (Axis × ℕ) := [(⟨7,7,1⟩,2),(⟨11,5,3⟩,4),(⟨13,5,3⟩,4),
  (⟨17,1,7⟩,8),(⟨19,1,7⟩,12),(⟨23,1,0⟩,0)]

def cut (i : Fin 8) := [12,8,7,5,5,1,1,1].getD i.val 0
def target := period (basis 8) cut
def lower := 1764856661765421443162627622

def check (s : State) (n : ℕ) : Bool :=
  let z := tail.foldl trimUpdate s
  z.ok && z.N == target && z.G == n

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 20000 in
theorem first_check : check first lower = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 20000 in
theorem second_check : check second 8811250321278913577589644446 = true := by decide +kernel

theorem checked {s : State} {n : ℕ} (hc : localCert r s) (hs : check s n = true) :
    n ≤ (holes target r).card := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at hs
  obtain ⟨_,X,_,_,hg⟩ := local_run hc tail hs.1.1
  rw [← hs.1.2,← hs.2]
  exact hg.trans (card_le_card inter_subset_right)

theorem target_bound (r : ℕ → ℕ) : lower ≤ (holes target r).card := by
  rcases dichotomy r with ha | hb
  · exact checked ha first_check
  · exact le_trans (by decide : lower ≤ 8811250321278913577589644446) (checked hb second_check)

end OddSieve.Fused
