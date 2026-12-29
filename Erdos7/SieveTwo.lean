module

public import Erdos7.SieveTriples

@[expose] public section

/-! Composing the two-level start, tail histogram, and missed-set bound.
The choice to relax the anchors may be made separately for every triple. -/

namespace OddSieve

structure TwoState (h : ℕ) where
  N : ℕ
  G : ℕ
  H : Anchored h
  ok : Bool

variable {h n e N : ℕ} {r : ℕ → ℕ} {T : Triple} {axes : List Axis}

def seed (n e : ℕ) (T : Triple) : TwoState (n+2) :=
  ⟨3^(n+2) * 5^(e+1),initialLive n e T,template n e T,true⟩

def advance (drop : Bool) (s : TwoState h) (a : Axis) : TwoState h :=
  let q := a.p ^ a.e
  let b := geom a.p a.e
  let v := q - (a.t+1) * b
  ⟨s.N*q,s.G*v-b*peak s.H a.t drop,fun d u => fastPush (s.H d u) a.p a.e v,
    s.ok && decide a.p.Prime && decide (s.N.Coprime q) && decide ((a.t+1)*b ≤ q)⟩

def TwoState.Sound (s : TwoState h) (r : ℕ → ℕ) : Prop :=
  s.ok = true → Retained r s.N s.G s.H

theorem TwoState.Sound.advance {s : TwoState h} (hs : s.Sound r) (drop : Bool) (a : Axis) :
    (OddSieve.advance drop s a).Sound r := by
  intro h
  simp only [OddSieve.advance,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hok,hp⟩,hc⟩,ht⟩ := h
  rw [← budget_pow hp] at ht
  have hb := (hs hok).step hc (pow_ne_zero _ hp.ne_zero) ht drop
  have hv : keep (a.p^a.e) a.t ≤ a.p^a.e := Nat.sub_le _ _
  simp_rw [push_pow hp hv] at hb
  unfold keep at hb
  rw [budget_pow hp] at hb
  exact hb

theorem TwoState.Sound.tail {s : TwoState h} (hs : s.Sound r) (drop : Bool) (axes : List Axis) :
    (axes.foldl (OddSieve.advance drop) s).Sound r := by
  induction axes generalizing s with
  | nil => exact hs
  | cons a l ih => exact ih (hs.advance drop a)

def trial (n e : ℕ) (axes : List Axis) (N : ℕ) (T : Triple) (drop : Bool) : Bool :=
  let s := axes.foldl (advance drop) (seed n e T)
  s.ok && s.N == N && decide (N < 5000000 * s.G)

theorem trial_sound {d : Bool} (hs : (seed n e T).Sound r) (ht : trial n e axes N T d = true) :
    N < 5000000 * (TowerGrid.missed N (divis N) r).card := by
  simp only [trial,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ht
  have hb := ((hs.tail d axes) ht.1.1).missed
  rw [ht.1.2] at hb
  exact ht.2.trans_le (Nat.mul_le_mul_left _ hb)

def twoCheck (n e : ℕ) (axes : List Axis) (N : ℕ) : Bool :=
  (triples n e).all fun T => trial n e axes N T true || trial n e axes N T false

theorem two_density (ht : ∀ T ∈ triples n e, ∃ d, trial n e axes N T d = true) (r : ℕ → ℕ) :
    N < 5000000 * (TowerGrid.missed N (divis N) r).card := by
  obtain ⟨T,hT,cert⟩ := initial_triple n e r
  obtain ⟨d,hd⟩ := ht T hT
  exact trial_sound (fun _ => cert) hd

theorem twoCheck_sound (h : twoCheck n e axes N = true) (r : ℕ → ℕ) :
    N < 5000000 * (TowerGrid.missed N (divis N) r).card := by
  refine two_density (n := n) (e := e) (axes := axes) ?_ r
  intro T ht
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h T ht) with hl | hr
  · exact ⟨true,hl⟩
  · exact ⟨false,hr⟩

end OddSieve
