module

public import Erdos7.SieveRank
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Enumerate only powers above the mandatory first copy of each prime.
The recursion budget is fail-closed: an unexamined nonempty interval
returns false. A nonmaximal period is handled by increasing its 3-part. -/

namespace OddSieve
open Finset Twelve

abbrev Plan := List (ℕ × ℕ)

def radical : Plan → ℕ
  | [] => 1
  | (p,_) :: l => p * radical l

def Supports : Plan → ℕ → Prop
  | [], w => w = 1
  | (p,_) :: l, w => ∃ j u, w = p^j * u ∧ Supports l u

def allPowers (p : ℕ) : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool
  | 0, R, _ => R == 0
  | n+1, R, f => R == 0 || (f 0 R && allPowers p n (R / p) (fun j => f (j+1)))

def scan : Plan → ℕ → State → Bool
  | [], R, s => decide (3 ≤ R) || (s.ok && decide (s.N < 5000000 * s.G))
  | (p,t) :: l, R, s => allPowers p 34 R fun j r => scan l r (update s ⟨p,j+1,t⟩)

def thresholds (i : ℕ) := [0,0,1,3,5,7,7,11,15,15,19,23].getD i 0
def plan (k : ℕ) : Plan := List.ofFn fun i : Fin k => (small i.val, thresholds i.val)
def runRank (k : ℕ) := scan (plan k) (2000000000000000 / radical (plan k)) initial

def Verified (U : ℕ) : Prop :=
  ∃ N G H, Certified N G H ∧ U ∣ N ∧ N < 5000000 * G

theorem Verified.of_dvd {U V : ℕ} (h : Verified V) (hd : U ∣ V) : Verified U := by
  obtain ⟨N,G,H,hc,hv,hg⟩ := h
  exact ⟨N,G,H,hc,hd.trans hv,hg⟩

theorem powers_sound {p n R j u : ℕ} {f : ℕ → ℕ → Bool} (ok : allPowers p n R f = true)
    (hp : 0 < p^j * u) (hl : p^j * u ≤ R) (hu : R < 3 * (p^j * u)) :
    ∃ r, u ≤ r ∧ r < 3*u ∧ f j r = true := by
  induction n generalizing R j f with
  | zero => simp [allPowers, (hp.trans_le hl).ne'] at ok
  | succ n ih =>
    simp only [allPowers, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true] at ok
    obtain ⟨h0,h1⟩ := ok.resolve_left (hp.trans_le hl).ne'
    cases j with
    | zero => simp only [pow_zero, one_mul] at hl hu; exact ⟨R, hl, hu, h0⟩
    | succ j =>
      rw [pow_succ, mul_right_comm] at hp hl hu
      have hpos := Nat.pos_of_mul_pos_left hp
      rw [← mul_assoc] at hu
      exact ih (j := j) (R := R / p) (f := fun d => f (d+1)) h1
        (Nat.pos_of_mul_pos_right hp) ((Nat.le_div_iff_mul_le hpos).mpr hl)
        ((Nat.div_lt_iff_lt_mul hpos).mpr hu)

theorem scan_sound {l : Plan} {s : State} {w R : ℕ} (hs : s.Sound) (h : Supports l w)
    (hw : 0 < w) (hl : w ≤ R) (hu : R < 3*w) (ok : scan l R s = true) :
    Verified (s.N * radical l * w) := by
  induction l generalizing s w R with
  | nil =>
    rw [Supports] at h
    subst w
    simp only [scan, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨hok, hgap⟩ := ok.resolve_left (by omega)
    exact ⟨_, _, _, hs hok, by simp [radical], hgap⟩
  | cons a l ih =>
    rcases a with ⟨p,t⟩
    rw [Supports] at h
    obtain ⟨j,u,rfl,hsup⟩ := h
    rw [scan] at ok
    obtain ⟨r, hr, hlt, he⟩ := powers_sound ok hw hl hu
    have H := ih (hs.update ⟨p,j+1,t⟩) hsup (Nat.pos_of_mul_pos_left hw) hr hlt he
    apply H.of_dvd
    apply dvd_of_eq
    simp only [radical, update, pow_succ]
    ac_rfl

theorem scan_full {l : Plan} {t w R : ℕ} (h : Supports ((3,t)::l) w) (hw : 0 < w)
    (hl : w ≤ R) (ok : scan ((3,t)::l) R initial = true) :
    Verified (radical ((3,t)::l) * w) := by
  suffices ∀ d : ℕ, ∀ u, Supports ((3,t)::l) u → 0 < u → u ≤ R → R-u ≤ d →
      Verified (radical ((3,t)::l) * u) from this R w h hw hl (Nat.sub_le _ _)
  intro d
  induction d with
  | zero =>
    intro u hs hp hu hd
    simpa only [initial, one_mul] using scan_sound (s := initial) (fun _ => start) hs hp hu
      (show R < 3*u by omega) ok
  | succ d ih =>
    intro u hs hp hu hd
    by_cases hlt : R < 3*u
    · simpa only [initial, one_mul] using scan_sound (s := initial) (fun _ => start) hs hp hu hlt ok
    have hm : Supports ((3,t)::l) (3*u) := by
      rw [Supports] at hs ⊢
      obtain ⟨j,r,rfl,hr⟩ := hs
      exact ⟨j+1,r,by rw [pow_succ', mul_assoc],hr⟩
    exact (ih (3*u) hm (by omega) (by omega) (by omega)).of_dvd
      (Nat.mul_dvd_mul_left _ (dvd_mul_left _ _))

end OddSieve
