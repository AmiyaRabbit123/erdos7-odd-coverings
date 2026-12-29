module

public import Erdos7.SieveFiveFloor

@[expose] public section

/-! Skip a whole row when all four corners pass. For a row that does not
pass, enumerate the actual digit budgets and retain only failing triples.
No negative conclusion about coverage follows from a failed test. -/

namespace OddSieve

def pendingFor (n e : ℕ) (axes : List Axis) (N : ℕ) : List Triple :=
  let R := 3^(n+1)
  let rows := (List.range (R+1)).filter fun x => decide (rowCount n - R ≤ x)
  let all := amounts (e+1)
  let left := all.filter fun x => decide (5^e ≤ x)
  rows.flatMap fun x => if corners n e axes N x then [] else
    (left.flatMap fun i => all.map fun j => Triple.mk x i j).filter fun T =>
      !linearTrial n e axes N T

theorem pass_or_pending {n e N : ℕ} {T : Triple} (axes : List Axis)
    (hf : Feasible (rowCount n) (3^(n+1)) (5^(e+1)) (5^e) T) :
    linearTrial n e axes N T = true ∨ T ∈ pendingFor n e axes N := by
  by_cases ht : linearTrial n e axes N T = true
  · exact .inl ht
  have hc : ¬ corners n e axes N T.rows = true := fun h => ht (linearTrial_of_corners hf h)
  have hmem := feasible_mem hf
  obtain ⟨x,hx,hs⟩ := List.mem_flatMap.mp hmem
  have he : T.rows = x := by
    obtain ⟨i,_,hh⟩ := List.mem_flatMap.mp hs
    obtain ⟨j,_,hij⟩ := List.mem_map.mp hh
    rw [← hij]
  right
  refine List.mem_flatMap.mpr ⟨x,hx,?_⟩
  rw [he] at hc
  simp only [hc]
  exact List.mem_filter.mpr ⟨hs,by simp [ht]⟩

def shift3 (N : ℕ) := divisorDepth 3 8 N - 2
def shift5 (N : ℕ) := divisorDepth 5 8 N - 1

def earlyAxes (N : ℕ) :=
  (((propose N).drop 2).filter fun a => a.e != 0).map fun a =>
    if N = 1788304079937375 ∧ a.p = 13 then { a with t := 3 } else a

def pending (N : ℕ) := pendingFor (shift3 N) (shift5 N) (earlyAxes N) N

theorem early_valid : (five.all fun N =>
    tailOK (earlyAxes N) (3^(shift3 N+2)*5^(shift5 N+1)) N) = true := by decide +kernel

theorem pending_sound {N : ℕ} (hn : N ∈ five)
    (ht : ∀ T ∈ pending N, ∃ axes d, trial (shift3 N) (shift5 N) axes N T d = true) :
    FullDensity N := by
  intro r
  obtain ⟨T,hf,hr⟩ := initial_split (shift3 N) (shift5 N) r
  rcases pass_or_pending (N := N) (earlyAxes N) hf with hp | hp
  · exact linearTrial_sound hr (List.all_eq_true.mp early_valid N hn) hp
  · obtain ⟨axes,d,hd⟩ := ht T hp
    exact trial_sound (fun _ => hr) hd

theorem bounded_density_of_pending
    (ht : ∀ N ∈ five, ∀ T ∈ pending N, ∃ axes d, trial (shift3 N) (shift5 N) axes N T d = true) :
    ∀ Q : ℕ, Odd Q → Q ≤ 2000000000000000 → DensityAt Q :=
  bounded_density_iff_five.mpr fun N hn => pending_sound hn (ht N hn)

section
set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 8192

theorem pending_1176 : (pending 1176918069702375).length = 2 := by decide +kernel
theorem pending_1421 : (pending 1421472473796375).length = 28 := by decide +kernel
theorem pending_1513 : (pending 1513180375331625).length = 55 := by decide +kernel
theorem pending_1582 : (pending 1582751886841125).length = 2 := by decide +kernel
theorem pending_1788 : (pending 1788304079937375).length = 6 := by decide +kernel

theorem pending_sizes : (five.map fun N => (pending N).length) = [2,28,55,2,6] := by
  simp only [five,List.map_cons,List.map_nil,pending_1176,pending_1421,pending_1513,
    pending_1582,pending_1788]

theorem pending_count : (five.map fun N => (pending N).length).sum = 93 := by
  rw [pending_sizes]
  rfl

end
end OddSieve
