module

public import Erdos7.SieveProfile

@[expose] public section

/-! Finite numerical parameters of the initial split. The two budgets
are independent subset sums of the powers of five. -/

namespace OddSieve
open Finset

def amounts : ℕ → List ℕ
  | 0 => [0]
  | e+1 => amounts e ++ (amounts e).map fun x => x + 5^e

private theorem amounts_aux (e : ℕ) (f : ℕ → Bool) :
    (∑ j ∈ range e, if f j then 5^e / 5^(j+1) else 0) ∈ amounts e := by
  induction e generalizing f with
  | zero => simp [amounts]
  | succ e ih =>
    have div (j : ℕ) : 5^(e+1) / 5^(j+1) = 5^e / 5^j := by
      rw [pow_succ', pow_succ' 5 j, Nat.mul_div_mul_left _ _ (by decide)]
    rw [sum_range_succ', amounts, List.mem_append]
    simp only [div,pow_zero,Nat.div_one]
    specialize ih (fun j => f (j+1))
    split
    · exact Or.inr (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · rw [add_zero]; exact Or.inl ih

theorem cost_mem_amounts {e : ℕ} {D : Finset ℕ} (hd : D ⊆ divis (5^e)) :
    cost (5^e) D ∈ amounts e := by
  have h1 : 1 ∉ D := fun hh => (mem_erase.mp (hd hh)).1 rfl
  have he : ((5^e : ℕ).divisors.filter fun d => d ∈ D) = D := by
    ext d
    exact mem_filter.trans ⟨And.right,fun h => ⟨(mem_erase.mp (hd h)).2,h⟩⟩
  unfold cost
  rw [← he, sum_filter, Nat.sum_divisors_prime_pow (show Nat.Prime 5 by decide),sum_range_succ']
  simp only [pow_zero,h1,ite_false,add_zero]
  simpa only [decide_eq_true_eq] using amounts_aux e (fun j => decide (5^(j+1) ∈ D))

def triples (n e : ℕ) : List Triple :=
  let R := 3^(n+1)
  let rows := (List.range (R+1)).filter fun x => decide (rowCount n - R ≤ x)
  let all := amounts (e+1)
  let left := all.filter fun x => decide (5^e ≤ x)
  rows.flatMap fun x => left.flatMap fun i => all.map fun j => ⟨x,i,j⟩

theorem feasible_mem {n e : ℕ} {T : Triple}
    (ht : Feasible (rowCount n) (3^(n+1)) (5^(e+1)) (5^e) T) : T ∈ triples n e := by
  obtain ⟨hlo,hhi,hw,⟨D,hd,he⟩,⟨E,hE,hj⟩⟩ := ht
  unfold triples
  refine List.mem_flatMap.mpr ⟨T.rows,List.mem_filter.mpr
    ⟨List.mem_range.mpr (Nat.lt_succ_of_le hhi),decide_eq_true hlo⟩,?_⟩
  exact List.mem_flatMap.mpr ⟨T.first,List.mem_filter.mpr
    ⟨he ▸ cost_mem_amounts hd,decide_eq_true hw⟩,List.mem_map.mpr ⟨T.second,hj ▸ cost_mem_amounts hE,rfl⟩⟩

theorem initial_triple (n e : ℕ) (r : ℕ → ℕ) :
    ∃ T ∈ triples n e, Retained r (3^(n+2) * 5^(e+1)) (initialLive n e T) (template n e T) := by
  obtain ⟨T,ht,hr⟩ := initial_split n e r
  exact ⟨T,feasible_mem ht,hr⟩

end OddSieve
