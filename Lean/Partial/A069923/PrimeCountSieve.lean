import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Tactic

namespace PrimeCountSieve

/-- Fixed trial divisors. Survival gives only an upper bound on the prime set. -/
def divisors : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

theorem divisors_two_le : ∀ q ∈ divisors, 2 ≤ q := by decide

def survives (n : ℕ) : Bool :=
  decide (2 ≤ n) && divisors.all (fun q => decide (n = q ∨ n % q ≠ 0))

theorem prime_survives {n : ℕ} (hp : n.Prime) : survives n = true := by
  simp only [survives, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hp.two_le, ?_⟩
  intro q hq
  by_cases h : n = q
  · exact Or.inl h
  · refine Or.inr ?_
    intro hmod
    rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2
    · have htwo := divisors_two_le q hq
      omega
    · exact h h2.symm

def count : ℕ → ℕ
  | 0 => 0
  | k + 1 => count k + if survives k then 1 else 0

theorem prime_count_le : ∀ k : ℕ, Nat.count Nat.Prime k ≤ count k := by
  intro k
  induction k with
  | zero => simp [count]
  | succ k ih =>
    rw [Nat.count_succ, count]
    by_cases hp : k.Prime
    · rw [if_pos hp, if_pos (prime_survives hp)]
      omega
    · rw [if_neg hp]
      split_ifs <;> omega

#print axioms prime_survives
#print axioms prime_count_le

end PrimeCountSieve
