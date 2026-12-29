module

public import Erdos7.SieveComplete

@[expose] public section

/-! The exceptional periods are the *conclusion* of this reduction.
No assertion about their covering behaviour is used in the computation. -/

namespace OddSieve
open Finset Twelve

def exceptions : List ℕ :=
  [1281275336966625, 1582751886841125, 1130537062029375, 678322237217625,
   1826252177124375, 1095751306274625, 1849442680960875, 1390903173284625,
   1176918069702375, 993502266631875, 840655764073125, 1714937758709175,
   1311422991954075, 779517163049625, 1604888276866875, 1788304079937375,
   1513180375331625, 962932966120125, 687809261514375, 1231942810623525,
   1042413147450675, 1990061463314925, 1421472473796375, 852883484277825]

theorem exceptions_count : exceptions.length = 24 ∧ exceptions.Nodup := by decide

def Exceptional (U : ℕ) := ∃ j : ℕ, U * 3^j ∈ exceptions

def partialScan : Plan → ℕ → State → Bool
  | [], R, s => decide (3 ≤ R) || (s.ok && decide (s.N < 5000000 * s.G)) ||
      decide (s.N ∈ exceptions)
  | (p,t) :: l, R, s => allPowers p 34 R fun j r => partialScan l r (update s ⟨p,j+1,t⟩)

def partialRank (k : ℕ) := partialScan (plan k) (2000000000000000 / radical (plan k)) initial

theorem reduce_leaf {l : Plan} {s : State} {w R : ℕ} (hs : s.Sound) (h : Supports l w)
    (hw : 0 < w) (hl : w ≤ R) (hu : R < 3*w) (ok : partialScan l R s = true) :
    Verified (s.N * radical l * w) ∨ s.N * radical l * w ∈ exceptions := by
  induction l generalizing s w R with
  | nil =>
    rw [Supports] at h
    subst w
    simp only [partialScan, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    simp only [radical, mul_one]
    rcases ok with hok | hskip
    · obtain ⟨hok, hgap⟩ := hok.resolve_left (by omega)
      exact Or.inl ⟨_, _, _, hs hok, dvd_rfl, hgap⟩
    · exact Or.inr hskip
  | cons a l ih =>
    rcases a with ⟨p,t⟩
    rw [Supports] at h
    obtain ⟨j,u,rfl,hsup⟩ := h
    rw [partialScan] at ok
    obtain ⟨r, hr, hlt, he⟩ := powers_sound ok hw hl hu
    have heq : s.N * radical ((p,t)::l) * (p^j*u) =
        (update s ⟨p,j+1,t⟩).N * radical l * u := by
      simp only [radical, update, pow_succ]
      ac_rfl
    rw [heq]
    exact ih (hs.update ⟨p,j+1,t⟩) hsup (Nat.pos_of_mul_pos_left hw) hr hlt he

theorem reduce_full {l : Plan} {t w R : ℕ} (h : Supports ((3,t)::l) w) (hw : 0 < w)
    (hl : w ≤ R) (ok : partialScan ((3,t)::l) R initial = true) :
    Verified (radical ((3,t)::l) * w) ∨ Exceptional (radical ((3,t)::l) * w) := by
  let M := radical ((3,t)::l)
  suffices ∀ d : ℕ, ∀ u, Supports ((3,t)::l) u → 0 < u → u ≤ R → R-u ≤ d →
      Verified (M*u) ∨ Exceptional (M*u) from this R w h hw hl (Nat.sub_le _ _)
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro u hs hp hu hd
    by_cases hlt : R < 3*u
    · have hh := reduce_leaf (s := initial) (fun _ => start) hs hp hu hlt ok
      simp only [initial, one_mul] at hh
      exact hh.imp_right fun hmem => ⟨0, by simpa only [pow_zero, mul_one] using hmem⟩
    have hm : Supports ((3,t)::l) (3*u) := by
      rw [Supports] at hs ⊢
      obtain ⟨j,r,rfl,hr⟩ := hs
      exact ⟨j+1,r,by rw [pow_succ', mul_assoc],hr⟩
    rcases ih (R-3*u) (by omega) (3*u) hm (by omega) (by omega) le_rfl with hgood | ⟨j,hbad⟩
    · exact Or.inl (hgood.of_dvd (Nat.mul_dvd_mul_left _ (dvd_mul_left _ _)))
    · refine Or.inr ⟨j+1, ?_⟩
      rw [show M*u*3^(j+1) = M*(3*u)*3^j by rw [pow_succ]; ac_rfl]
      exact hbad

theorem reduce_rank {k : ℕ} (hk : 0 < k) (ok : partialRank k = true) (e : Fin k → ℕ)
    (he : ∀ i, 1 ≤ e i) (hp : ∀ i, 1 < basis k i) (hb : period (basis k) e ≤ 2000000000000000) :
    Verified (period (basis k) e) ∨ Exceptional (period (basis k) e) := by
  obtain ⟨w,hw,heq⟩ := split_powers (basis k) (fun i => thresholds i.val) e he
  change Supports (plan k) w at hw
  change period (basis k) e = radical (plan k) * w at heq
  have hpos : 0 < period (basis k) e := finset_prod_pos_exact fun i _ =>
    Nat.pow_pos (lt_trans Nat.zero_lt_one (hp i))
  rw [heq] at hb hpos ⊢
  have hl := (Nat.le_div_iff_mul_le (Nat.pos_of_mul_pos_right hpos)).mpr
    (le_trans (mul_comm _ _).le hb)
  have hh : ∃ l, plan k = (3,0)::l := by
    cases k with
    | zero => omega
    | succ k => rw [plan, List.ofFn_succ]; exact ⟨_,rfl⟩
  obtain ⟨l,hl'⟩ := hh
  unfold partialRank at ok
  rw [hl'] at ok hw hl ⊢
  exact reduce_full hw (Nat.pos_of_mul_pos_left hpos) hl ok

end OddSieve
