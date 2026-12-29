module

public import Erdos7.SieveHistogram

@[expose] public section

namespace OddSieve
open Finset

structure Axis where
  p : ℕ
  e : ℕ
  t : ℕ

structure State where
  N : ℕ
  G : ℕ
  H : Histogram
  ok : Bool

def initial : State := ⟨1, 1, fun m t => m - t, true⟩

def update (s : State) (a : Axis) : State :=
  let q := a.p ^ a.e
  let b := geom a.p a.e
  let v := q - (a.t+1) * b
  ⟨s.N*q, s.G*v - b*s.H 1 (a.t+1), fastPush s.H a.p a.e v,
    s.ok && decide a.p.Prime && decide (s.N.Coprime q) && decide ((a.t+1)*b ≤ q)⟩

def State.Sound (s : State) : Prop := s.ok = true → Certified s.N s.G s.H

theorem State.Sound.update {s : State} (hs : s.Sound) (a : Axis) :
    (OddSieve.update s a).Sound := by
  intro h
  simp only [OddSieve.update, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hok, hp⟩, hc⟩, ht⟩ := h
  rw [← budget_pow hp] at ht
  have hb := (hs hok).step hc (pow_ne_zero _ hp.ne_zero) ht
  rw [push_pow hp (show keep (a.p^a.e) a.t ≤ a.p^a.e from Nat.sub_le _ _)] at hb
  unfold keep at hb
  rw [budget_pow hp] at hb
  exact hb

def run (axes : List Axis) := axes.foldl update initial

theorem run_sound (axes : List Axis) : (run axes).Sound := by
  suffices ∀ s : State, s.Sound → (axes.foldl update s).Sound from this initial (fun _ => start)
  induction axes with
  | nil => exact fun _ hs => hs
  | cons a axes ih => exact fun _ hs => ih _ (hs.update a)

def check (axes : List Axis) (N G : ℕ) : Bool :=
  let s := run axes
  s.ok && s.N == N && s.G == G

theorem check_sound {axes : List Axis} {N G : ℕ} (h : check axes N G = true) :
    Certified N G (run axes).H := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  rw [← h.2, ← h.1.2]
  exact run_sound axes h.1.1

/-- The arithmetic test, CRT lifting and transfer to arbitrary distinct
moduli are a single implication. The original period may be nonminimal. -/
theorem checked_density {ι κ : Type} [Fintype ι] [Fintype κ] {p P : κ → ℕ}
    (e : κ → ℕ) (hp : ∀ i, 1 < p i) (hle : ∀ i, p i ≤ P i) (hP : ∀ i, Nat.Prime (P i))
    (hc : Pairwise fun i j => Nat.Coprime (p i) (p j))
    (hC : Pairwise fun i j => Nat.Coprime (P i) (P j))
    {Q N G D : ℕ} (n : ι → ℕ) (a : ι → ℤ) (hQ : Q ≠ 0)
    (hn : ∀ i, 1 < n i) (hinj : Function.Injective n)
    (hd : ∀ i, n i ∣ Q) (hlarge : Q ∣ period P e) (hsmall : period p e ∣ N)
    {axes : List Axis} (hcheck : check axes N G = true) (hgap : N < D*G) :
    Q < D * (survivors Q n a).card := by
  have cert := check_sound hcheck
  exact density_strict (Nat.pos_of_ne_zero hQ) hgap (compressed_density e hp hle hP hc hC
    n a hQ cert.1 hn hinj hd hlarge hsmall cert.missed)

end OddSieve
